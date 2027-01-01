# Form Browser and the Form Help reference viewer

Press **Alt+W** for [Form Browser](../browser/README.md), the independent
engine written in Form. Its start page links to a field guide and a
scripted notebook. Use `./browser/run` in the checkout to launch it on
Linux. The guest has no public network grant. The native browser and its
tests do not use Qt to parse, lay out, script or render a document.

## Form Help (Alt+B)

In the [live Niri desktop](NIRI-DESKTOP.md), press **Alt+B**
to open **Desktop shortcuts**. Select **Tools & limits** by clicking it or
pressing **Tab**, then **Enter**. `Ctrl+[` goes back, `Ctrl+]` goes
forward and **Alt+Q** closes the focused guest window. The second page shows
how to edit a file in Nano, run `form --check --kind rows /double.form` and distinguish
an optional `/persist` volume from the temporary home directory.

The [staging helper](../scripts/kernel/browser_guest.py) adds `/usr/bin/form-help`
and two linked files under `/usr/share/form-help` to the guest image. The
[client](../scripts/kernel/browser_guest_wayland.cpp) runs on the guest's
Wayland socket, not the host display. It uses the installed Qt 6
`QTextBrowser` widget for HTML parsing, CSS layout, link activation and
history. The viewer has no address bar, URL argument or external link launcher.
It is for these packaged pages, **not an online browser**. Qt's rich-text
HTML subset is not a web DOM, does not run page JavaScript and is not a
sandbox for arbitrary content. Do not use personal data or secrets.

For HTML that you write inside the VM, run `form-browser page.html` in Foot
or use `lynx page.html` for a text-only view. The
[interactive terminal exercise](NIRI-DESKTOP.md) uses packaged Lynx with
guest-only configuration and a local start page. It follows a fresh
relative link and checks that the destination, then the original page
after **Left**, rendered on the guest PTY.
This is separate from the Qt viewer and the isolated HTTP loopback test.

## Reproduce the rendering check

Use the [normal Form application kernel](RESIDENT.md#linux-applications) with
KVM. The automated check needs no host graphical session. On the tested
x86-64 Arch system it uses the installed C++ compiler, `pkg-config`, Qt 6
Widgets and Test, the Qt xcb plugin, Liberation fonts, Xvfb, `xkbcomp`,
`cpio` and `bwrap` with unprivileged namespaces. The live client uses the
Qt Wayland and xdg-shell plugins instead of xcb.

```sh
python3 -B -Werror scripts/kernel/test_browser_jobs.py -v BrowserJobs.test_graphical_browser
```

To save the two **guest** captures, append `--screenshots DIR` with a new
directory name. It writes `desktop.png` and `tools.png` only after all checks
pass. The same test runs in the existing `test_browser_jobs` workload.

* The [test](../scripts/kernel/test_browser_jobs.py) stages a private tree and
  archives it for a 1 GiB `form-kernel --kvm --initramfs` guest. The Linux
  reference runs the same files in `bwrap --unshare-all` with a read-only
  tree and empty temporary directories. Each run starts its own Xvfb with
  the image's random test cookie, TCP listeners off and no XTEST extension. No
  host home, browser profile, display, session bus or network is shared.
* The [X11 client](../scripts/kernel/browser_guest.cpp) uses the [same viewer
  setup](../scripts/kernel/browser_guest.h) and HTML as the live client. It
  focuses the anchor with Tab, clicks the laid-out text with Qt Test and checks
  the resolved relative URL, title, decoded `&amp;` and history state. It reads
  the mapped window from Xvfb, requires more than 10,000 pixels of the
  expected header color on each page, and checks that Back and Forward
  restore the exact respective pixels.
  Tab and Enter then follow the return link. Both complete 600 × 580 PNGs
  must match Linux byte for byte and differ from each other.
* A changed `href` leads to identical article text at the wrong URL. It must
  return 41. A stale header color leaves the text and relative link intact
  and must return 43. Both controls must produce no frames on either kernel.

These are observed compatibility checks, not proofs. With Qt 6.12.1 the two
captures and both controls matched on Linux and Form. A separate Niri run
also showed `app_id` `form-help` and title `Form Help: Desktop` with matching
1280 × 800 `grim` captures. The [live test](../scripts/kernel/test_niri_desktop.py)
exercises the input path through the desktop rather than injecting Qt events.

## What remains open

In separate private trials, stock Firefox 161 and WebKitGTK 2.54 rendered a
scripted local page on isolated Linux. Neither completed that test in the Form
guest. Firefox reported `Sandbox: opendir /proc/self/task: ENOENT` before the
run timed out. WebKitGTK's `bwrap` stopped at `/proc/sys/kernel/overflowuid`.
These diagnostics do not establish that supplying those files would suffice:
Form [rejects user namespace requests](../scripts/kernel/Clone.form) and has
[limited per-thread filtering](LINUX-SYSCALLS.md#per-thread-syscall-filters).
No browser sandbox was disabled, and the separate JavaScriptCore shell test
is not evidence of scripts executing inside this viewer.
