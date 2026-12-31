# HTTPS from a Form KVM application

[https_guest.py](../scripts/xps/https_guest.py) runs the system's unmodified
`/usr/bin/curl` **inside Form Kernel**. Curl does the TLS handshake, certificate
and hostname checks, and HTTP GET. The host resolves one name and supplies
outbound TCP through the [existing KVM grant](RESIDENT.md#job-limits-and-grants).
The host still owns the network interface, radio, association and routing.
This does not give the guest a Wi-Fi driver or enable networking on the desktop.
The [optional Niri import](NIRI-DESKTOP.md#optional-page-import-and-audio)
uses this same job outside the interactive VM. Only an explicit host
shortcut starts it. The desktop receives the body over its input pipe,
not a socket or TCP grant.

## Manual live check

From a trusted Linux x86-64 checkout with `/dev/kvm`, use the checked
[form-kernel build](RESIDENT.md#linux-applications) and its matching sibling
`form-kernel.elf`. The host needs Python 3, glibc `getent`, iproute2 `ip`,
recent curl with HTTPS, its runtime libraries, an accurate clock and a public
CA bundle at `/etc/ssl/certs/ca-certificates.crt`. The following command
**contacts the public site** using the current host connection:

```sh
python3 -IS scripts/xps/https_guest.py https://example.com/
```

Expect `HTTP 200, TLS verified` on stderr and `Example Domain` in the body
on stdout. The body is a text preview, not a file download. Bytes other than
printable ASCII and LF appear as `\xHH`. No partial body is printed on failure.
The summary adds `host route wlan0 before and after` only when both TCP/443
route queries for the pinned destination selected that interface. Other
off-link routes can also work. These are route snapshots, not packet tracing
or an interface lock. No network settings are changed.

## What one invocation permits

* Supply only a public root URL of the form `https://example.com/` (final
  slash optional). Use lowercase ASCII DNS labels, not an address, IDN,
  single-label or local name. No userinfo, port, path, query, fragment,
  additional arguments or secrets. The host looks up the absolute name once
  with a six-second timeout. It refuses empty answers and any answer set
  containing a non-public IPv4 address. It also rejects local and directly
  connected routes, requiring a unicast route with a gateway.
* The first returned IPv4 address is the only `--allow-tcp` endpoint, on port
  443. Curl's `--resolve` pins that same address while leaving the original
  name for TLS and HTTP. No guest DNS, proxy, redirects, retries, authentication,
  cookies or custom headers. Curl starts with `-q` and uses normal certificate
  verification with TLS 1.2 or newer. Only a complete 2xx response with a
  successful curl exit, zero verification errors, zero redirects, matching
  peer and byte count is displayed.
* A fresh one-vCPU, one-task, 256 MiB job gets only curl's implicit ELF closure
  and the CA bundle. No inherited environment, profiles, stdin, volume or
  writable host binding. The body limit is 64 KiB, the guest output limit is
  64 KiB plus 128 bytes for the report, and the curl, job and launcher timeouts
  are 12, 16 and 20 seconds respectively. No host-client fallback.

This is a development launcher for trusted programs and public inputs, not
a security boundary or a Form proof. Trust the host resolver, network and
runtime files. The monitor enforces a numeric endpoint, not a URL or a
single-request limit. As with ordinary HTTPS, the resolver sees the name
and the site sees the connection. Do not put private data in the name.

## Offline checks

```sh
python3 -B scripts/xps/test_https_guest.py -v
```

[The tests](../scripts/xps/test_https_guest.py) simulate all public lookups,
routes and destinations. With KVM and the checked launcher available, they
also use `openssl` to generate a short-lived local certificate and run three
guest jobs against a loopback-only test server. The matching trusted name
must receive a GET. A wrong name and an untrusted certificate must each
return curl status 60 **before** any HTTP request. Only the fixture changes
the endpoint and trust anchor. The private key stays on the host. Without
KVM or the build, this integration test is skipped, not evidence of HTTPS.
