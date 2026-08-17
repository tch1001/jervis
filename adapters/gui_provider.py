#!/usr/bin/env python3
"""Publish bounded desktop observation and short-lived GUI input sessions.

The provider uses supported local tools without accepting commands or scripts from the
caller.  Screenshots stay in memory after capture, input sessions expire quickly, and
macOS still requires local Screen Recording and Accessibility grants.
"""

from __future__ import annotations

import argparse
import base64
import ctypes
import hashlib
import json
import os
import platform
import secrets
import shutil
import subprocess
import tempfile
import time
from dataclasses import dataclass
from pathlib import Path

try:
    from .provider_bus import CallError, ProviderServer, socket_path
except ImportError:  # Direct execution keeps the provider dependency-free.
    from provider_bus import CallError, ProviderServer, socket_path

METHODS = (
    "gui.displays",
    "gui.windows",
    "gui.screenshot",
    "gui.input.begin",
    "gui.input.end",
    "gui.click",
    "gui.type",
    "gui.key",
)
MUTATIONS = frozenset(
    {"gui.input.begin", "gui.input.end", "gui.click", "gui.type", "gui.key"}
)
MAX_SCREENSHOT_BYTES = 5_500_000
MAX_INPUT_SECONDS = 120
MAX_TEXT_CHARS = 4096


@dataclass(frozen=True)
class InputSession:
    """A memory-only authorization window for one display and stated purpose."""

    token: str
    display: str | None
    purpose: str
    expires_at: float


class GuiProvider:
    """Separate observation from expiring input operations for one OS backend."""

    def __init__(self, backend: "GuiBackend") -> None:
        self.backend = backend
        self.input_sessions: dict[str, InputSession] = {}

    def dispatch(self, method: str, params: object, idempotency_key: str | None) -> object:
        """Validate one GUI operation before invoking the selected local backend."""

        if not isinstance(params, dict):
            raise ValueError("params must be an object")
        self._expire_sessions()
        if method in MUTATIONS and not idempotency_key:
            raise ValueError("mutating GUI calls require an idempotency key")
        if method == "gui.displays":
            return {"backend": self.backend.name, "displays": self.backend.displays()}
        if method == "gui.windows":
            display = _optional_string(params, "display")
            return {"backend": self.backend.name, "windows": self.backend.windows(display)}
        if method == "gui.screenshot":
            return self._screenshot(params)
        if method == "gui.input.begin":
            return self._begin(params)
        if method == "gui.input.end":
            session = self._input_session(params)
            del self.input_sessions[session.token]
            return {"ended": True, "input_session": session.token}
        if method == "gui.click":
            session = self._input_session(params)
            x = _bounded_number(params, "x", -32768, 32768)
            y = _bounded_number(params, "y", -32768, 32768)
            button = params.get("button", "left")
            if button not in {"left", "middle", "right"}:
                raise ValueError("button must be left, middle, or right")
            self.backend.click(x, y, button, session.display)
            return {"clicked": True, "input_session": session.token}
        if method == "gui.type":
            session = self._input_session(params)
            text = params.get("text")
            if not isinstance(text, str) or not text:
                raise ValueError("text must be a non-empty string")
            if len(text) > MAX_TEXT_CHARS:
                raise ValueError(f"text exceeds {MAX_TEXT_CHARS} characters")
            self.backend.type_text(text, session.display)
            return {
                "typed": True,
                "characters": len(text),
                "input_session": session.token,
            }
        if method == "gui.key":
            session = self._input_session(params)
            key = _required_string(params, "key")
            modifiers = params.get("modifiers", [])
            if not isinstance(modifiers, list) or not all(
                isinstance(modifier, str) for modifier in modifiers
            ):
                raise ValueError("modifiers must be a string array")
            self.backend.key(key, modifiers, session.display)
            return {"pressed": True, "input_session": session.token}
        raise ValueError(f"unsupported method: {method}")

    def _screenshot(self, params: dict) -> dict[str, object]:
        display = _optional_string(params, "display")
        window = _optional_string(params, "window")
        if display and window:
            raise ValueError("choose either display or window, not both")
        maximum = _bounded_integer(params, "max_width", default=1440, minimum=320, maximum=2560)
        image = self.backend.screenshot(display=display, window=window, max_width=maximum)
        if len(image) > MAX_SCREENSHOT_BYTES:
            raise CallError(
                "result_too_large",
                "screenshot is too large for a bounded Jervis frame; request a smaller max_width",
            )
        return {
            "backend": self.backend.name,
            "display": display,
            "window": window,
            "mime_type": "image/png",
            "size_bytes": len(image),
            "sha256": hashlib.sha256(image).hexdigest(),
            "data_base64": base64.b64encode(image).decode("ascii"),
        }

    def _begin(self, params: dict) -> dict[str, object]:
        purpose = _required_string(params, "purpose")
        if len(purpose) > 200:
            raise ValueError("purpose exceeds 200 characters")
        display = _optional_string(params, "display")
        ttl = _bounded_integer(
            params, "ttl_seconds", default=60, minimum=5, maximum=MAX_INPUT_SECONDS
        )
        known = {str(item["id"]) for item in self.backend.displays() if "id" in item}
        if display is not None and display not in known:
            raise ValueError(f"unknown display: {display}")
        token = secrets.token_urlsafe(24)
        session = InputSession(
            token=token,
            display=display,
            purpose=purpose,
            expires_at=time.time() + ttl,
        )
        self.input_sessions[token] = session
        return {
            "input_session": token,
            "display": display,
            "purpose": purpose,
            "expires_at_ms": int(session.expires_at * 1000),
        }

    def _input_session(self, params: dict) -> InputSession:
        token = _required_string(params, "input_session")
        try:
            session = self.input_sessions[token]
        except KeyError as error:
            raise CallError("forbidden", "GUI input session is unknown or expired") from error
        if session.expires_at <= time.time():
            del self.input_sessions[token]
            raise CallError("forbidden", "GUI input session is unknown or expired")
        return session

    def _expire_sessions(self) -> None:
        now = time.time()
        self.input_sessions = {
            token: session
            for token, session in self.input_sessions.items()
            if session.expires_at > now
        }


class GuiBackend:
    """Platform contract implemented without exposing caller-supplied commands."""

    name = "unsupported"

    def displays(self) -> list[dict[str, object]]:
        raise NotImplementedError

    def windows(self, display: str | None) -> list[dict[str, object]]:
        raise NotImplementedError

    def screenshot(self, *, display: str | None, window: str | None, max_width: int) -> bytes:
        raise NotImplementedError

    def click(self, x: int, y: int, button: str, display: str | None) -> None:
        raise NotImplementedError

    def type_text(self, text: str, display: str | None) -> None:
        raise NotImplementedError

    def key(self, key: str, modifiers: list[str], display: str | None) -> None:
        raise NotImplementedError


class MacBackend(GuiBackend):
    """Use CoreGraphics discovery plus macOS screenshot and accessibility tools."""

    name = "macos"
    SCREENSHOT = Path("/usr/sbin/screencapture")
    SIPS = Path("/usr/bin/sips")
    OSASCRIPT = Path("/usr/bin/osascript")
    KEY_CODES = {
        "return": 36,
        "tab": 48,
        "space": 49,
        "delete": 51,
        "escape": 53,
        "left": 123,
        "right": 124,
        "down": 125,
        "up": 126,
        "home": 115,
        "end": 119,
        "page_up": 116,
        "page_down": 121,
    }
    MODIFIERS = {"command": "command down", "option": "option down", "control": "control down", "shift": "shift down"}

    def displays(self) -> list[dict[str, object]]:
        try:
            core_graphics = ctypes.CDLL(
                "/System/Library/Frameworks/CoreGraphics.framework/CoreGraphics"
            )
        except OSError:
            return []
        identifiers = (ctypes.c_uint32 * 32)()
        count = ctypes.c_uint32()
        status = core_graphics.CGGetActiveDisplayList(32, identifiers, ctypes.byref(count))
        if status != 0:
            raise CallError("operation_failed", f"CGGetActiveDisplayList failed with {status}")
        core_graphics.CGMainDisplayID.restype = ctypes.c_uint32
        main = core_graphics.CGMainDisplayID()
        core_graphics.CGDisplayPixelsWide.argtypes = [ctypes.c_uint32]
        core_graphics.CGDisplayPixelsWide.restype = ctypes.c_size_t
        core_graphics.CGDisplayPixelsHigh.argtypes = [ctypes.c_uint32]
        core_graphics.CGDisplayPixelsHigh.restype = ctypes.c_size_t
        return [
            {
                "id": str(identifier),
                "ordinal": index + 1,
                "width": int(core_graphics.CGDisplayPixelsWide(identifier)),
                "height": int(core_graphics.CGDisplayPixelsHigh(identifier)),
                "primary": identifier == main,
            }
            for index, identifier in enumerate(identifiers[: count.value])
        ]

    def windows(self, display: str | None) -> list[dict[str, object]]:
        del display
        script = """
tell application "System Events"
  set output to ""
  repeat with processItem in (application processes whose background only is false)
    set processName to name of processItem
    set processId to unix id of processItem
    repeat with windowItem in windows of processItem
      set output to output & processId & tab & processName & tab & (name of windowItem) & linefeed
    end repeat
  end repeat
  return output
end tell
"""
        result = self._permission_run(
            [str(self.OSASCRIPT), "-e", script], "Accessibility", timeout=10
        )
        windows: list[dict[str, object]] = []
        for index, line in enumerate(result.stdout.splitlines()[:200]):
            fields = line.split("\t", 2)
            if len(fields) == 3:
                windows.append(
                    {"id": f"{fields[0]}:{index}", "pid": int(fields[0]), "owner": fields[1], "title": fields[2]}
                )
        return windows

    def screenshot(self, *, display: str | None, window: str | None, max_width: int) -> bytes:
        if window is not None:
            raise ValueError("macOS window capture requires a native window id and is not enabled")
        command = [str(self.SCREENSHOT), "-x"]
        if display is not None:
            selected = next(
                (item for item in self.displays() if item.get("id") == display), None
            )
            if selected is None:
                raise ValueError(f"unknown display: {display}")
            command.extend(["-D", str(selected["ordinal"])])
        with tempfile.TemporaryDirectory(prefix="jervis-gui-") as temporary:
            image = Path(temporary) / "screen.png"
            self._permission_run(
                [*command, str(image)], "Screen Recording", timeout=15
            )
            if not image.is_file():
                raise CallError(
                    "permission_denied",
                    "macOS did not return a screenshot; grant Screen Recording to the provider runtime",
                )
            _run([str(self.SIPS), "-Z", str(max_width), str(image)], timeout=15)
            return image.read_bytes()

    def click(self, x: int, y: int, button: str, display: str | None) -> None:
        del display
        if button != "left":
            raise ValueError("the macOS backend currently supports left click only")
        script = "on run argv\ntell application \"System Events\" to click at {(item 1 of argv) as integer, (item 2 of argv) as integer}\nend run"
        self._permission_run(
            [str(self.OSASCRIPT), "-e", script, str(x), str(y)],
            "Accessibility",
            timeout=10,
        )

    def type_text(self, text: str, display: str | None) -> None:
        del display
        script = "on run argv\ntell application \"System Events\" to keystroke (item 1 of argv)\nend run"
        self._permission_run(
            [str(self.OSASCRIPT), "-e", script, text], "Accessibility", timeout=10
        )

    def key(self, key: str, modifiers: list[str], display: str | None) -> None:
        del display
        if key not in self.KEY_CODES:
            raise ValueError(f"unsupported macOS key: {key}")
        if any(modifier not in self.MODIFIERS for modifier in modifiers):
            raise ValueError("unsupported macOS modifier")
        using = ""
        if modifiers:
            using = " using {" + ", ".join(self.MODIFIERS[item] for item in modifiers) + "}"
        script = f'tell application "System Events" to key code {self.KEY_CODES[key]}{using}'
        self._permission_run(
            [str(self.OSASCRIPT), "-e", script], "Accessibility", timeout=10
        )

    @staticmethod
    def _permission_run(
        command: list[str], permission: str, *, timeout: int
    ) -> subprocess.CompletedProcess[str]:
        try:
            return _run(command, timeout=timeout)
        except CallError as error:
            message = str(error).lower()
            permission_markers = (
                "could not create image from display",
                "not allowed assistive access",
                "not authorized to send apple events",
                "not permitted",
                "(-1743)",
            )
            if any(marker in message for marker in permission_markers):
                raise CallError(
                    "permission_denied",
                    f"macOS blocked {permission}; grant it locally to the Python runtime used by com.jervis.gui",
                ) from error
            raise


class X11Backend(GuiBackend):
    """Use xdotool for discovery/input and ffmpeg x11grab for bounded capture."""

    name = "x11"
    KEYS = {
        "return": "Return",
        "tab": "Tab",
        "space": "space",
        "delete": "BackSpace",
        "escape": "Escape",
        "left": "Left",
        "right": "Right",
        "down": "Down",
        "up": "Up",
        "home": "Home",
        "end": "End",
        "page_up": "Page_Up",
        "page_down": "Page_Down",
    }
    MODIFIERS = {"control": "ctrl", "alt": "alt", "shift": "shift", "super": "super"}

    def __init__(self, display: str, xauthority: Path | None = None) -> None:
        self.display = display
        self.environment = os.environ.copy()
        self.environment["DISPLAY"] = display
        if xauthority is not None:
            self.environment["XAUTHORITY"] = str(xauthority)
        for command in ("xdotool", "ffmpeg"):
            if shutil.which(command, path=self.environment.get("PATH")) is None:
                raise ValueError(f"the X11 GUI backend requires `{command}`")

    def displays(self) -> list[dict[str, object]]:
        result = _run(["xdotool", "getdisplaygeometry"], env=self.environment)
        fields = result.stdout.split()
        if len(fields) != 2:
            raise CallError("operation_failed", "xdotool returned invalid display geometry")
        return [
            {
                "id": self.display,
                "ordinal": 1,
                "width": int(fields[0]),
                "height": int(fields[1]),
                "primary": True,
            }
        ]

    def windows(self, display: str | None) -> list[dict[str, object]]:
        self._select_display(display)
        found = _run(
            ["xdotool", "search", "--onlyvisible", "--name", "."],
            env=self.environment,
            check=False,
        )
        windows: list[dict[str, object]] = []
        for identifier in found.stdout.splitlines()[:200]:
            if not identifier.isdigit():
                continue
            title = _run(
                ["xdotool", "getwindowname", identifier], env=self.environment, check=False
            ).stdout.strip()
            geometry = _run(
                ["xdotool", "getwindowgeometry", "--shell", identifier],
                env=self.environment,
                check=False,
            ).stdout
            values = dict(
                line.split("=", 1) for line in geometry.splitlines() if "=" in line
            )
            windows.append(
                {
                    "id": identifier,
                    "title": title,
                    "x": int(values.get("X", 0)),
                    "y": int(values.get("Y", 0)),
                    "width": int(values.get("WIDTH", 0)),
                    "height": int(values.get("HEIGHT", 0)),
                }
            )
        return windows

    def screenshot(self, *, display: str | None, window: str | None, max_width: int) -> bytes:
        self._select_display(display)
        geometry = self.displays()[0]
        source = self.display
        width = int(geometry["width"])
        height = int(geometry["height"])
        if window is not None:
            if not window.isdigit():
                raise ValueError("window must be an xdotool numeric window id")
            raw = _run(
                ["xdotool", "getwindowgeometry", "--shell", window], env=self.environment
            ).stdout
            values = dict(line.split("=", 1) for line in raw.splitlines() if "=" in line)
            width = int(values["WIDTH"])
            height = int(values["HEIGHT"])
            source = f"{self.display}+{values['X']},{values['Y']}"
        with tempfile.TemporaryDirectory(prefix="jervis-gui-") as temporary:
            image = Path(temporary) / "screen.png"
            _run(
                [
                    "ffmpeg",
                    "-nostdin",
                    "-loglevel",
                    "error",
                    "-y",
                    "-f",
                    "x11grab",
                    "-video_size",
                    f"{width}x{height}",
                    "-i",
                    source,
                    "-frames:v",
                    "1",
                    "-vf",
                    f"scale='min({max_width},iw)':-2",
                    str(image),
                ],
                env=self.environment,
                timeout=15,
            )
            return image.read_bytes()

    def click(self, x: int, y: int, button: str, display: str | None) -> None:
        self._select_display(display)
        number = {"left": "1", "middle": "2", "right": "3"}[button]
        _run(
            ["xdotool", "mousemove", "--sync", str(x), str(y), "click", number],
            env=self.environment,
        )

    def type_text(self, text: str, display: str | None) -> None:
        self._select_display(display)
        _run(["xdotool", "type", "--delay", "1", "--", text], env=self.environment)

    def key(self, key: str, modifiers: list[str], display: str | None) -> None:
        self._select_display(display)
        if key not in self.KEYS:
            raise ValueError(f"unsupported X11 key: {key}")
        if any(modifier not in self.MODIFIERS for modifier in modifiers):
            raise ValueError("unsupported X11 modifier")
        chord = "+".join([*(self.MODIFIERS[item] for item in modifiers), self.KEYS[key]])
        _run(["xdotool", "key", "--clearmodifiers", chord], env=self.environment)

    def _select_display(self, display: str | None) -> None:
        if display is not None and display != self.display:
            raise ValueError(f"unknown display: {display}")


def backend_for(name: str, display: str | None, xauthority: Path | None) -> GuiBackend:
    """Select only an explicitly supported local desktop backend."""

    selected = name
    if selected == "auto":
        system = platform.system()
        selected = "macos" if system == "Darwin" else "x11" if system == "Linux" else ""
    if selected == "macos":
        if platform.system() != "Darwin":
            raise ValueError("the macOS backend is available only on Darwin")
        return MacBackend()
    if selected == "x11":
        selected_display = display or os.environ.get("DISPLAY")
        if not selected_display:
            raise ValueError("the X11 backend requires --display or DISPLAY")
        return X11Backend(selected_display, xauthority)
    raise ValueError(f"unsupported GUI backend: {name}")


def _run(
    command: list[str],
    *,
    env: dict[str, str] | None = None,
    timeout: int = 10,
    check: bool = True,
) -> subprocess.CompletedProcess[str]:
    result = subprocess.run(
        command,
        env=env,
        stdin=subprocess.DEVNULL,
        capture_output=True,
        text=True,
        timeout=timeout,
        check=False,
    )
    if check and result.returncode != 0:
        detail = result.stderr.strip() or result.stdout.strip() or f"exit {result.returncode}"
        raise CallError("operation_failed", detail[:1000])
    return result


def _required_string(params: dict, key: str) -> str:
    value = params.get(key)
    if not isinstance(value, str) or not value.strip():
        raise ValueError(f"{key} must be a non-empty string")
    return value


def _optional_string(params: dict, key: str) -> str | None:
    value = params.get(key)
    if value is None:
        return None
    if not isinstance(value, str) or not value.strip():
        raise ValueError(f"{key} must be a non-empty string")
    return value


def _bounded_integer(
    params: dict, key: str, *, default: int, minimum: int, maximum: int
) -> int:
    value = params.get(key, default)
    if isinstance(value, bool) or not isinstance(value, int) or not minimum <= value <= maximum:
        raise ValueError(f"{key} must be an integer from {minimum} through {maximum}")
    return value


def _bounded_number(params: dict, key: str, minimum: int, maximum: int) -> int:
    value = params.get(key)
    if isinstance(value, bool) or not isinstance(value, (int, float)):
        raise ValueError(f"{key} must be a number")
    rounded = int(value)
    if not minimum <= rounded <= maximum:
        raise ValueError(f"{key} must be between {minimum} and {maximum}")
    return rounded


def parser() -> argparse.ArgumentParser:
    """Build local backend arguments; none can be supplied by a remote caller."""

    result = argparse.ArgumentParser(description=__doc__)
    result.add_argument("--socket", type=Path, default=socket_path())
    result.add_argument("--backend", choices=("auto", "macos", "x11"), default="auto")
    result.add_argument("--display")
    result.add_argument("--xauthority", type=Path)
    result.add_argument("--once", action="store_true", help="exit instead of reconnecting")
    return result


def main(argv: list[str] | None = None) -> int:
    """Run the GUI provider until interrupted by its local supervisor."""

    args = parser().parse_args(argv)
    provider = GuiProvider(backend_for(args.backend, args.display, args.xauthority))
    server = ProviderServer(
        name="jervis-gui",
        capability="gui",
        methods=METHODS,
        dispatch=provider.dispatch,
    )
    try:
        return server.serve(args.socket, reconnect=not args.once)
    except KeyboardInterrupt:
        return 130


if __name__ == "__main__":
    raise SystemExit(main())
