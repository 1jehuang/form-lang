"""A single-file HTTP preview inside the offline Arch RAM guest. No boot service."""
if __package__:
    from . import arch_userspace
else:
    import arch_userspace


# Guest script only. Select a basename once, never from a request. Reopen it
# on each GET so even a rename-on-save edit is visible in a second terminal.
PREVIEW = br'''#!/usr/bin/tclsh
set name note.txt
if {$argc == 1} {set name [lindex $argv 0]}
proc regular {} {
    global name
    expr {![catch {file type ./$name} kind] && $kind eq "file"}
}
if {$argc > 1 || ![regexp {^[A-Za-z0-9][A-Za-z0-9_-]{0,47}\.(txt|form)$} $name] || ![regular]} {
    puts stderr "usage: preview ?name.txt or name.form? (existing file, default note.txt)"
    exit 2
}

proc reply {ch status body} {
    puts -nonewline $ch "HTTP/1.0 $status\r\nContent-Type: text/plain\r\nContent-Length: [string length $body]\r\nConnection: close\r\n\r\n"
    puts -nonewline $ch $body
}

proc contents {} {
    global name
    # Tcl 8.6 open has no NOFOLLOW option. Let stock dd check at open time
    # too, even if an edit replaces the file between file type and open.
    set f [open [list | /usr/bin/dd if=./$name iflag=nofollow,nonblock,fullblock \
                 bs=65537 count=1 status=none] r]
    try {
        fconfigure $f -translation binary
        return [read $f 65537]
    } finally {close $f}
}

proc serve {ch request} {
    global name
    set first [string range $request 0 [expr {[string first "\r\n" $request] - 1}]]
    if {($first ne "GET /$name HTTP/1.1" && $first ne "GET /$name HTTP/1.0") ||
            ![regular] || [catch {contents} body]} {
        reply $ch "404 Not Found" "not found\n"
    } elseif {[string length $body] > 65536} {
        reply $ch "413 Payload Too Large" "file exceeds 64 KiB\n"
    } else {
        reply $ch "200 OK" $body
    }
}

proc finish {ch} {
    global request timer
    after cancel $timer($ch)
    unset timer($ch) request($ch)
    catch {close $ch}
}

proc receive {ch} {
    global request
    set room [expr {4096 - [string length $request($ch)]}]
    if {![catch {append request($ch) [read $ch $room]}]} {
        if {[string first "\r\n\r\n" $request($ch)] >= 0} {
            catch {serve $ch $request($ch)}
        } elseif {![eof $ch] && [string length $request($ch)] < 4096} {
            return
        }
    }
    finish $ch
}

proc accept {ch addr port} {
    global request timer
    if {$addr ne "127.0.0.1" || [array size request] >= 4} {close $ch; return}
    fconfigure $ch -blocking 0 -translation binary
    set request($ch) ""
    set timer($ch) [after 3000 [list finish $ch]]
    fileevent $ch readable [list receive $ch]
}

socket -server accept -myaddr 127.0.0.1 8080
puts "Serving http://127.0.0.1:8080/$name (Ctrl+C stops)"
vwait done
'''


def files() -> dict[str, bytes]:
    """Use unmodified public ELFs and Tcl builtins only, not host startup files."""
    result = arch_userspace._files(('/usr/bin/tclsh', '/usr/bin/curl', '/usr/bin/dd'))
    if '/usr/lib/libtcl8.6.so' not in result:
        raise ValueError('expected Tcl 8.6 for the offline preview')
    result['/usr/lib/tcl8.6/init.tcl'] = b'# Builtin commands only. No package search.\n'
    result['/usr/bin/preview'] = PREVIEW
    return result
