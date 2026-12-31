"""Guest-only defaults for the live desktop. No host configuration is read."""
import json


LAYOUT = '''
output "winit" { background-color "#000000"; }
layout {
    gaps 0
    background-color "#000000"
    center-focused-column "never"
    default-column-width { proportion 0.5; }
    preset-column-widths {
        proportion 0.33333
        proportion 0.5
        proportion 0.66667
    }
    focus-ring {
        width 0.5
        active-color "#89dceb"
        inactive-color "#00000000"
    }
    border { off; }
}
binds {
    Alt+1 { focus-workspace "one"; }
    Alt+2 { focus-workspace "two"; }
    Alt+Shift+1 { move-window-to-workspace "one"; }
    Alt+Shift+2 { move-window-to-workspace "two"; }
    Alt+Left { focus-column-left; }
    Alt+Right { focus-column-right; }
    Alt+Shift+Left { move-column-left; }
    Alt+Shift+Right { move-column-right; }
    Alt+R { switch-preset-column-width; }
    Alt+F { maximize-column; }
    Alt+Shift+F { fullscreen-window; }
    Alt+Space { toggle-overview; }
    Alt+Return { spawn "/open-foot" "/usr/bin/bash" "/terminal"; }
    Alt+J { spawn "/open-foot" "jcode"; }
    Alt+B { spawn "form-help"; }
    Alt+W { spawn "/usr/bin/form-browser"; }
    Alt+Q { close-window; }
}
'''

# Foot has a fixed black background. Avoid a timed OSC 11 exchange on
# startup: a late reply can reach Jcode as input before its first card.
FOOT = '''#!/usr/bin/bash
export JCODE_THEME=dark
if [[ ${1-} == jcode ]]; then
    cd "$HOME" || exit 1
    export JCODE_NO_TELEMETRY=1 JCODE_NO_UPDATE=1 LANG=C.UTF-8
    set -- --title=Jcode --app-id=jcode /usr/bin/jcode --no-update --no-selfdev
fi
LC_ALL=C.UTF-8 XCOMPOSEFILE=/empty TMPDIR=/tmp exec foot -c /foot.ini "$@"
'''

FOOT_INI = '''[main]
font=Liberation Mono:size=11
title=Foot
workers=1
pad=0x0
resize-by-cells=no

[csd]
preferred=none

[tweak]
max-shm-pool-size-mb=0

[colors-dark]
background=000000
foreground=cdd6f4
bright2=a6e3a1
bright3=f9e2af
bright6=89dceb
'''

STYLE = '''
* {
    font-family: "Liberation Mono", monospace;
    font-size: 13px;
    min-height: 0;
    margin: 0;
    padding: 0;
    border: none;
    border-radius: 0;
    box-shadow: none;
}
window#waybar { background: #000000; color: #888888; }
#clock, #custom-workspaces, #custom-storage, #custom-terminal, #custom-jcode, #custom-help { padding: 0 9px; }
#taskbar button { background: transparent; color: #888888; padding: 0 14px; }
#taskbar button.active { color: #89dceb; box-shadow: inset 0 -1px #89dceb; }
#custom-storage { color: #f9e2af; }
#custom-terminal, #custom-jcode, #custom-help { color: #a6e3a1; }
#taskbar button:hover, #custom-workspaces:hover, #custom-terminal:hover, #custom-jcode:hover, #custom-help:hover {
    color: #cdd6f4;
    background: #24242e;
}
'''


def stage(root, persistent):
    # Niri advertises zwlr_foreign_toplevel_manager_v1. Let Waybar bind
    # directly to it rather than polling or parsing untrusted window titles.
    config = {
        'layer': 'top', 'position': 'top', 'height': 20, 'fixed-center': True,
        'modules-left': ['clock', 'custom/workspaces'],
        'modules-center': ['wlr/taskbar'],
        'modules-right': ['custom/storage', 'custom/terminal', 'custom/jcode', 'custom/help'],
        'clock': {'format': '{:%a %d %b  %H:%M} UTC', 'tooltip': False},
        'custom/workspaces': {
            'exec': '/feed', 'return-type': 'json', 'format': '{}',
            'on-click': 'niri msg action toggle-overview',
            'on-scroll-up': 'niri msg action focus-workspace-up',
            'on-scroll-down': 'niri msg action focus-workspace-down',
        },
        'wlr/taskbar': {
            'format': '{title}', 'icon-size': 13, 'markup': False, 'truncate': True,
            'on-click': 'activate', 'on-click-right': 'maximize',
        },
        'custom/storage': {'format': 'offline  /persist' if persistent else 'offline  temporary'},
        'custom/terminal': {'format': '+ Foot', 'on-click': '/open-foot /usr/bin/bash /terminal'},
        'custom/jcode': {'format': 'Jcode', 'on-click': '/open-foot jcode'},
        'custom/help': {'format': 'Help', 'on-click': 'form-help'},
    }
    (root / 'bar.json').write_text(json.dumps(config))
    (root / 'bar.css').write_text(STYLE)
    (root / 'open-foot').write_text(FOOT)
    (root / 'open-foot').chmod(0o755)
    (root / 'foot.ini').write_text(FOOT_INI)
