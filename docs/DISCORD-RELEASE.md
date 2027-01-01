# Form and Form Kernel updates

Publish the notes once, in a public [GitHub release](https://github.com/1jehuang/form-lang/releases). The Discord announcement and [Form updates](https://jcode.sh/form-lang/updates) use the same tag and opening block. The site also shows recent source changes. **A commit or tag push alone never sends a Discord message.**

| Published stable tag | What to publish |
| --- | --- |
| `vX.Y.Z` | Form language, tools, proofs and any related kernel work. Upload the nonempty `form-X.Y.Z-linux-x86_64.tar.gz` **before** publishing. Describe kernel changes as source-only, not part of that kit. |
| `kernel-vX.Y.Z` | An independent Form Kernel source release. No compiler archive is expected. Leave **Set as the latest release** off so this does not replace the kit download. |

Only publish a separate kernel release when there is a separate update. Do not announce one change twice. Drafts and prereleases do not qualify. For a combined update start the release notes like this:

```markdown
### Highlights

- Form: inspect the instructions behind a proof with `--model`.
- Form Kernel (source): compare the work report with the linked code.

### Installation
```

Use one to four short, single-line `- ` bullets, then a blank line before setup. Alternatively start with a short plain paragraph. The sender uses its first two sentences. Keep links, mentions, file paths and installation commands out of this opening. Each bullet or the combined prose opening must fit in 340 characters. Form 0.7.0 has a one-time introduction, example and source-only kernel note.

Preview the current public description from the repository root:

```sh
python3 scripts/post_discord_release.py --tag v0.7.0 --dry-run
```

Preview is the default. It uses one anonymous GitHub API GET, needs no webhook or token, ignores delivery state and never writes. Check the wording before dispatch.

## Verify delivery

After the announcement run finishes, check the exact published tag:

```sh
python3 scripts/post_discord_release.py --tag "$tag" --check-receipt
```

This read-only check prints the Discord message ID recorded on the public GitHub release. It needs no credentials and never posts. A missing, pending or conflicting receipt exits nonzero. That does **not** prove the message was never delivered. Follow [recovery](#recovery) before dispatching again.

## Operator contract

Only the public, nonfork `1jehuang/form-lang` repository with `master` as default branch is supported. Protect master and restrict workflow edits and publishing to trusted maintainers. The workflow checks out master, not code from the release tag. It tests before exposing the webhook to the sender. The only external secret is `DISCORD_RELEASE_WEBHOOK`, a dedicated HTTPS discord.com webhook URL without query or fragment. Never put it in a command, release, issue or log. The message overrides the webhook name with `Form`, keeps its avatar and disables mentions and automatic embeds. The workflow token needs contents write for release body markers.

`release.published` sends automatically. For an existing release or a publication made by `GITHUB_TOKEN` that produces no follow-up event, select **Announce Form updates on Discord** in Actions, choose **master** and supply the exact tag. Manual runs preview by default. Only check **Post to Discord** (`send=true`) for a live delivery after confirming it was not already posted. Never run the sender live outside the serialized workflow. Do not edit, delete or recreate the release while announcing. Keep markers intact across future notes edits.

The site refreshes from public releases independently of Discord. The link ends in the exact release tag, for example `/form-lang/updates#v0.7.0`. If the site has not refreshed, check its changelog and deployment runs. Do not resend to Discord to refresh the site.

## Recovery

Runs serialize per tag. The sender writes and reads back a unique `form-discord-pending` HTML comment before one Discord POST with `wait=true`. It checks the body again and replaces pending with two receipt comments after obtaining a message ID. Matching receipts skip delivery. Pending, partial or conflicting markers block it. GitHub and Discord do not share a transaction. This is duplicate protection, not a guarantee against concurrent external edits or deleted markers.

1. Wait for all runs for the tag to stop. Inspect the raw release body and the destination channel, including any previous manual announcement. Never retry blindly after a timeout or failed write.
2. If the message exists, **do not repost**. Copy its Discord message ID and replace the pending or broken markers with the following pair at the end of the body, preserving all notes. Substitute the actual tag and numeric ID. Also use this to record an earlier manual post before enabling dispatch.

   ```html
   <!-- form-discord-announced:v0.7.0 -->
   <!-- form-discord-message:v0.7.0:MESSAGE_ID -->
   ```

3. Only if absence of delivery is established, fix the cause, remove any stale pending marker, preview again and dispatch once. If uncertain, leave pending in place and investigate. Do not assume a failed run means Discord rejected the message.

Offline checks (Python 3.11+):

```sh
python3 -m unittest -v scripts/test_post_discord_release.py
actionlint .github/workflows/discord-release.yml
```
