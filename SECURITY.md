# Reporting a security issue

Please [report a vulnerability privately on GitHub](https://github.com/1jehuang/form-lang/security/advisories/new) rather than opening a public issue or pull request. If the form is unavailable, open an issue asking for a private contact **without describing the vulnerability**.

Include the Form version or Git commit, host and target, the command you ran, and a minimal example with expected and actual results. For a suspected proof-checker issue, include the exact claim and its assumptions. Remove credentials, private data and unrelated logs.

## Scope

Form is experimental. A checked theorem covers its stated assumptions. The [translation checks](docs/FORM-HOST.md#checking-emitted-code) do not establish correctness of the whole compiler, external tools or hardware.

[Form Kernel](docs/RESIDENT.md#linux-applications) is for development with trusted programs and public inputs. Do not rely on it to isolate untrusted code or protect secrets.
