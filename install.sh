#!/bin/sh
# Build Jervis for the current user and optionally install a user service.

set -eu

usage() {
    printf '%s\n' "usage: ./install.sh [--no-service] [--prefix PATH]"
}

install_service=1
prefix=${JERVIS_PREFIX:-"${HOME}/.local"}
while [ "$#" -gt 0 ]; do
    case "$1" in
        --no-service)
            install_service=0
            shift
            ;;
        --prefix)
            [ "$#" -ge 2 ] || { usage >&2; exit 2; }
            prefix=$2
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

command -v cargo >/dev/null 2>&1 || {
    printf '%s\n' "error: Rust 1.91+ and cargo are required (https://rustup.rs)" >&2
    exit 1
}
command -v install >/dev/null 2>&1 || {
    printf '%s\n' "error: the POSIX install utility is required" >&2
    exit 1
}

repo_dir=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
cd "$repo_dir"

printf '%s\n' "Building release binaries..."
cargo build --release --workspace

install -d -m 755 "$prefix/bin"
install -m 755 target/release/jervis "$prefix/bin/jervis"
install -m 755 target/release/jervisd "$prefix/bin/jervisd"

share_dir="$prefix/share/jervis"
install -d -m 755 "$share_dir/adapters/jervis_history"
install -m 755 adapters/history.py "$share_dir/adapters/history.py"
install -m 755 adapters/history_provider.py "$share_dir/adapters/history_provider.py"
install -m 644 adapters/provider_bus.py "$share_dir/adapters/provider_bus.py"
install -m 755 adapters/shell_provider.py "$share_dir/adapters/shell_provider.py"
install -m 755 adapters/gui_provider.py "$share_dir/adapters/gui_provider.py"
for source in adapters/jervis_history/*.py; do
    install -m 644 "$source" "$share_dir/adapters/jervis_history/$(basename "$source")"
done
install -m 644 JERVIS.md "$share_dir/JERVIS.md"

case ":${PATH}:" in
    *":$prefix/bin:"*) ;;
    *) printf '%s\n' "Add $prefix/bin to PATH to invoke jervis from new shells." ;;
esac

if [ "$install_service" -eq 1 ] && command -v systemctl >/dev/null 2>&1; then
    user_unit_dir=${XDG_CONFIG_HOME:-"${HOME}/.config"}/systemd/user
    install -d -m 755 "$user_unit_dir"
    temporary_unit=$(mktemp "${TMPDIR:-/tmp}/jervisd.service.XXXXXX")
    trap 'rm -f "$temporary_unit"' EXIT HUP INT TERM
    {
        printf '%s\n' '[Unit]'
        printf '%s\n' 'Description=Jervis device and agent coordination daemon'
        printf '%s\n' 'After=network-online.target'
        printf '%s\n' 'Wants=network-online.target'
        printf '%s\n' ''
        printf '%s\n' '[Service]'
        printf '%s\n' "ExecStart=$prefix/bin/jervisd"
        printf '%s\n' 'Restart=on-failure'
        printf '%s\n' 'RestartSec=2'
        printf '%s\n' 'NoNewPrivileges=true'
        printf '%s\n' 'PrivateTmp=true'
        printf '%s\n' 'UMask=0077'
        printf '%s\n' ''
        printf '%s\n' '[Install]'
        printf '%s\n' 'WantedBy=default.target'
    } >"$temporary_unit"
    install -m 644 "$temporary_unit" "$user_unit_dir/jervisd.service"
    rm -f "$temporary_unit"
    trap - EXIT HUP INT TERM

    history_service=
    if command -v python3 >/dev/null 2>&1; then
        python_path=$(command -v python3)
        temporary_history=$(mktemp "${TMPDIR:-/tmp}/jervis-history.service.XXXXXX")
        trap 'rm -f "$temporary_history"' EXIT HUP INT TERM
        {
            printf '%s\n' '[Unit]'
            printf '%s\n' 'Description=Jervis Claude and Codex history adapter'
            printf '%s\n' 'After=jervisd.service'
            printf '%s\n' 'Requires=jervisd.service'
            printf '%s\n' ''
            printf '%s\n' '[Service]'
            printf '%s\n' "ExecStart=$python_path $share_dir/adapters/history_provider.py"
            printf '%s\n' 'Restart=on-failure'
            printf '%s\n' 'RestartSec=2'
            printf '%s\n' 'NoNewPrivileges=true'
            printf '%s\n' 'PrivateTmp=true'
            printf '%s\n' 'UMask=0077'
            printf '%s\n' ''
            printf '%s\n' '[Install]'
            printf '%s\n' 'WantedBy=default.target'
        } >"$temporary_history"
        install -m 644 "$temporary_history" "$user_unit_dir/jervis-history.service"
        rm -f "$temporary_history"
        trap - EXIT HUP INT TERM
        history_service=jervis-history.service
    fi
    if systemctl --user daemon-reload >/dev/null 2>&1 &&
       systemctl --user enable --now jervisd.service $history_service >/dev/null 2>&1; then
        printf '%s\n' "Installed and started jervisd.service${history_service:+ and $history_service}."
    else
        printf '%s\n' "Installed the user unit, but this session has no usable systemd user bus."
        printf '%s\n' "Start it manually with: $prefix/bin/jervisd"
    fi
else
    printf '%s\n' "Start the daemon with: $prefix/bin/jervisd"
fi

printf '%s\n' "Run: $prefix/bin/jervis status"
printf '%s\n' "Optional remote control remains disabled; see scripts/install-remote-control.sh."
