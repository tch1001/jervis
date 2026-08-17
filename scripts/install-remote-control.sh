#!/bin/sh
# Install explicitly requested shell and GUI providers under the current user's supervisor.

set -eu

usage() {
    printf '%s\n' 'usage: ./scripts/install-remote-control.sh [--prefix PATH] [--shell-program PATH --shell-workspace PATH] [--enable-gui] [--gui-backend auto|macos|x11] [--display DISPLAY] [--xauthority PATH]'
}

prefix=${JERVIS_PREFIX:-"${HOME}/.local"}
shell_program=
shell_workspace=
enable_gui=0
gui_backend=auto
display=
xauthority=

while [ "$#" -gt 0 ]; do
    case "$1" in
        --prefix)
            [ "$#" -ge 2 ] || { usage >&2; exit 2; }
            prefix=$2
            shift 2
            ;;
        --shell-program)
            [ "$#" -ge 2 ] || { usage >&2; exit 2; }
            shell_program=$2
            shift 2
            ;;
        --shell-workspace)
            [ "$#" -ge 2 ] || { usage >&2; exit 2; }
            shell_workspace=$2
            shift 2
            ;;
        --enable-gui)
            enable_gui=1
            shift
            ;;
        --gui-backend)
            [ "$#" -ge 2 ] || { usage >&2; exit 2; }
            gui_backend=$2
            shift 2
            ;;
        --display)
            [ "$#" -ge 2 ] || { usage >&2; exit 2; }
            display=$2
            shift 2
            ;;
        --xauthority)
            [ "$#" -ge 2 ] || { usage >&2; exit 2; }
            xauthority=$2
            shift 2
            ;;
        -h|--help)
            usage
            exit 0
            ;;
        *)
            usage >&2
            exit 2
            ;;
    esac
done

if { [ -n "$shell_program" ] && [ -z "$shell_workspace" ]; } ||
   { [ -z "$shell_program" ] && [ -n "$shell_workspace" ]; }; then
    printf '%s\n' 'error: --shell-program and --shell-workspace must be supplied together' >&2
    exit 2
fi
[ -n "$shell_program" ] || [ "$enable_gui" -eq 1 ] || {
    printf '%s\n' 'error: request at least one optional provider' >&2
    exit 2
}
case "$gui_backend" in
    auto|macos|x11) ;;
    *) printf '%s\n' 'error: unsupported GUI backend' >&2; exit 2 ;;
esac
[ -z "$shell_program" ] || { [ -x "$shell_program" ] && [ "${shell_program#/}" != "$shell_program" ]; } || {
    printf '%s\n' 'error: shell program must be an absolute executable path' >&2
    exit 2
}
[ -z "$shell_workspace" ] || { [ -d "$shell_workspace" ] && [ "${shell_workspace#/}" != "$shell_workspace" ]; } || {
    printf '%s\n' 'error: shell workspace must be an absolute directory' >&2
    exit 2
}
[ -z "$xauthority" ] || [ -r "$xauthority" ] || {
    printf '%s\n' 'error: Xauthority path is not readable' >&2
    exit 2
}

repository=$(CDPATH= cd -- "$(dirname -- "$0")/.." && pwd)
share_dir="$prefix/share/jervis"
adapter_dir="$share_dir/adapters"
install -d -m 755 "$adapter_dir"
install -m 644 "$repository/adapters/provider_bus.py" "$adapter_dir/provider_bus.py"
install -m 755 "$repository/adapters/shell_provider.py" "$adapter_dir/shell_provider.py"
install -m 755 "$repository/adapters/gui_provider.py" "$adapter_dir/gui_provider.py"
python_path=$(command -v python3)
mkdir -p "${HOME}/.jervis/logs"
chmod 700 "${HOME}/.jervis" "${HOME}/.jervis/logs"

write_systemd_shell() {
    unit_dir=${XDG_CONFIG_HOME:-"${HOME}/.config"}/systemd/user
    install -d -m 755 "$unit_dir"
    temporary=$(mktemp "${TMPDIR:-/tmp}/jervis-shell.service.XXXXXX")
    trap 'rm -f "$temporary"' EXIT HUP INT TERM
    {
        printf '%s\n' '[Unit]'
        printf '%s\n' 'Description=Jervis explicitly enabled PTY shell provider'
        printf '%s\n' 'After=jervisd.service'
        printf '%s\n' 'Requires=jervisd.service'
        printf '%s\n' ''
        printf '%s\n' '[Service]'
        printf 'ExecStart=%s %s --program %s --workspace %s\n' \
            "$(systemd_quote "$python_path")" \
            "$(systemd_quote "$adapter_dir/shell_provider.py")" \
            "$(systemd_quote "$shell_program")" \
            "$(systemd_quote "$shell_workspace")"
        printf '%s\n' 'Restart=on-failure'
        printf '%s\n' 'RestartSec=2'
        printf '%s\n' 'NoNewPrivileges=true'
        printf '%s\n' 'PrivateTmp=true'
        printf '%s\n' 'UMask=0077'
        printf '%s\n' ''
        printf '%s\n' '[Install]'
        printf '%s\n' 'WantedBy=default.target'
    } >"$temporary"
    install -m 644 "$temporary" "$unit_dir/jervis-shell.service"
    rm -f "$temporary"
    trap - EXIT HUP INT TERM
}

write_systemd_gui() {
    unit_dir=${XDG_CONFIG_HOME:-"${HOME}/.config"}/systemd/user
    install -d -m 755 "$unit_dir"
    temporary=$(mktemp "${TMPDIR:-/tmp}/jervis-gui.service.XXXXXX")
    trap 'rm -f "$temporary"' EXIT HUP INT TERM
    {
        printf '%s\n' '[Unit]'
        printf '%s\n' 'Description=Jervis explicitly enabled GUI provider'
        printf '%s\n' 'After=jervisd.service'
        printf '%s\n' 'Requires=jervisd.service'
        printf '%s\n' ''
        printf '%s\n' '[Service]'
        printf 'ExecStart=%s %s --backend %s' \
            "$(systemd_quote "$python_path")" \
            "$(systemd_quote "$adapter_dir/gui_provider.py")" \
            "$(systemd_quote "$gui_backend")"
        [ -z "$display" ] || printf ' --display %s' "$(systemd_quote "$display")"
        [ -z "$xauthority" ] || printf ' --xauthority %s' "$(systemd_quote "$xauthority")"
        printf '\n'
        printf '%s\n' 'Restart=on-failure'
        printf '%s\n' 'RestartSec=2'
        printf '%s\n' 'NoNewPrivileges=true'
        printf '%s\n' 'PrivateTmp=true'
        printf '%s\n' 'UMask=0077'
        printf '%s\n' ''
        printf '%s\n' '[Install]'
        printf '%s\n' 'WantedBy=default.target'
    } >"$temporary"
    install -m 644 "$temporary" "$unit_dir/jervis-gui.service"
    rm -f "$temporary"
    trap - EXIT HUP INT TERM
}

systemd_quote() {
    escaped=$(printf '%s' "$1" | sed 's/\\/\\\\/g; s/"/\\"/g; s/%/%%/g')
    printf '"%s"' "$escaped"
}

xml_escape() {
    printf '%s' "$1" | sed 's/&/\&amp;/g; s/</\&lt;/g; s/>/\&gt;/g; s/"/\&quot;/g'
}

write_launchd_provider() {
    label=$1
    script=$2
    shift 2
    launch_dir="${HOME}/Library/LaunchAgents"
    install -d -m 755 "$launch_dir"
    temporary=$(mktemp "${TMPDIR:-/tmp}/${label}.plist.XXXXXX")
    trap 'rm -f "$temporary"' EXIT HUP INT TERM
    {
        printf '%s\n' '<?xml version="1.0" encoding="UTF-8"?>'
        printf '%s\n' '<!DOCTYPE plist PUBLIC "-//Apple//DTD PLIST 1.0//EN" "http://www.apple.com/DTDs/PropertyList-1.0.dtd">'
        printf '%s\n' '<plist version="1.0"><dict>'
        printf '<key>Label</key><string>%s</string>\n' "$(xml_escape "$label")"
        printf '%s\n' '<key>ProgramArguments</key><array>'
        printf '<string>%s</string>\n' "$(xml_escape "$python_path")"
        printf '<string>%s</string>\n' "$(xml_escape "$script")"
        for argument in "$@"; do
            printf '<string>%s</string>\n' "$(xml_escape "$argument")"
        done
        printf '%s\n' '</array>'
        printf '%s\n' '<key>RunAtLoad</key><true/>'
        printf '%s\n' '<key>KeepAlive</key><true/>'
        printf '%s\n' '<key>ProcessType</key><string>Interactive</string>'
        printf '%s\n' '<key>LimitLoadToSessionType</key><string>Aqua</string>'
        printf '%s\n' '<key>Umask</key><integer>63</integer>'
        printf '<key>StandardOutPath</key><string>%s</string>\n' "$(xml_escape "${HOME}/.jervis/logs/${label}.stdout.log")"
        printf '<key>StandardErrorPath</key><string>%s</string>\n' "$(xml_escape "${HOME}/.jervis/logs/${label}.stderr.log")"
        printf '%s\n' '</dict></plist>'
    } >"$temporary"
    plutil -lint "$temporary" >/dev/null
    install -m 600 "$temporary" "$launch_dir/${label}.plist"
    rm -f "$temporary"
    trap - EXIT HUP INT TERM
    domain="gui/$(id -u)"
    launchctl bootout "$domain/$label" >/dev/null 2>&1 || true
    launchctl bootstrap "$domain" "$launch_dir/${label}.plist"
    launchctl enable "$domain/$label"
    launchctl kickstart -k "$domain/$label"
}

case "$(uname -s)" in
    Darwin)
        if [ -n "$shell_program" ]; then
            write_launchd_provider com.jervis.shell "$adapter_dir/shell_provider.py" \
                --program "$shell_program" --workspace "$shell_workspace"
        fi
        if [ "$enable_gui" -eq 1 ]; then
            set -- --backend "$gui_backend"
            if [ -n "$display" ]; then set -- "$@" --display "$display"; fi
            if [ -n "$xauthority" ]; then set -- "$@" --xauthority "$xauthority"; fi
            write_launchd_provider com.jervis.gui "$adapter_dir/gui_provider.py" "$@"
        fi
        ;;
    Linux)
        command -v systemctl >/dev/null 2>&1 || {
            printf '%s\n' 'error: systemctl is required to supervise remote-control providers' >&2
            exit 1
        }
        services=
        if [ -n "$shell_program" ]; then
            write_systemd_shell
            services="$services jervis-shell.service"
        fi
        if [ "$enable_gui" -eq 1 ]; then
            write_systemd_gui
            services="$services jervis-gui.service"
        fi
        systemctl --user daemon-reload
        # shellcheck disable=SC2086 -- service names are generated constants above.
        systemctl --user enable --now $services
        ;;
    *)
        printf '%s\n' 'error: automatic provider supervision supports macOS and systemd Linux' >&2
        exit 1
        ;;
esac

printf '%s\n' 'Remote-control providers installed. Grant only the exact peer scopes you intend.'
