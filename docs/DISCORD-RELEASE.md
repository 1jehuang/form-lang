# Form kit announcements

Preview the current public description from the repository root:

```sh
python3 scripts/post_discord_release.py --tag v0.7.0 --dry-run
```

Preview is the default. It uses one anonymous GitHub API GET, needs no webhook or token, ignores delivery state and never writes. Check the wording before dispatch. Start release notes with a short plain paragraph, then a blank line before setup or notes. The message uses up to two opening sentences. For 0.7.0 it introduces Form, uses the first sentence and shows `--model`. Keep links, mentions and installation commands out of the opening. Unsafe or overly long openings can block delivery.

## Operator contract

Only the public, nonfork `1jehuang/form-lang` repository with `master` as default branch is supported. Protect master and restrict workflow edits and publishing to trusted maintainers. The workflow checks out master, not code from the release tag. It tests before exposing the webhook to the sender. The only external secret is `DISCORD_RELEASE_WEBHOOK`, a dedicated HTTPS discord.com webhook URL without query or fragment. Never put it in a command, release, issue or log. The message overrides the webhook name with `Form`, keeps its avatar and disables mentions and automatic embeds. The workflow token needs contents write for release body markers.

Only `release.published` and manual dispatch are wired. A tag push alone does nothing. The API must show a published stable `vX.Y.Z` release with a nonempty uploaded `form-X.Y.Z-linux-x86_64.tar.gz`. Publish after uploading assets. For an existing release or a publication without a follow-up event, select **Announce Form kit on Discord** in Actions, choose **master** and supply the exact tag. **Dispatch is live**, not a preview. Do not run the sender outside this serialized workflow. Do not edit, delete or recreate the release while announcing. Keep markers intact across future notes edits.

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
