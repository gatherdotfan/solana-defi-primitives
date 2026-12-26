# Release procedure

Source changes require a pull request, passing required CI and the normal protected
`main` rules. Do not bypass checks or weaken protections. A source merge does not
authorize deployment or a contract upgrade.

## Approve an exact release

1. Build from the approved main commit. Record its full SHA, successful workflow
   run, immutable artifact ID, archive/image digest, configuration and rollback
   target. Only a push to `main` that changes `web-app/` or `.github/` makes an artifact with
   provenance, so choose such a commit. Keep provider credentials out of build output and PR jobs.
2. Verify provenance against the repository, workflow, main ref and exact commit.
   The workflow is `.github/workflows/web-app.yml`; its display name is
   **Web app checks**. Never select a mutable `latest` artifact after approval.
3. Present the environment, account/region, public URL, configuration, costs and
   rollback target to the owner. Obtain explicit deployment authorization.
4. The human owner personally approves the exact production release through the
   protected environment. Agents must not approve or reject production jobs,
   impersonate the owner or bypass the gate. A second human reviewer is not a
   requirement of this sole-owner process.
5. Deploy the approved artifact without rebuilding, using short-lived credentials
   scoped to the required resources. Verify deployed files and functionality.
   Changed artifacts, targets, configuration and rollbacks need fresh approval.
6. Retain the approved manifest, archive, digest and provenance independently of
   the serving environment. GitHub artifact retention is finite.

The CI packages the standalone RPC server, browser assets and manifest. No AWS deployment workflow or cloud provisioning is supplied by
this repository.

The commit pinned in `src/loan-release.ts` must stay in the history of `main`. The Verify
page links to it and the rebuild uses it. Merge a pull request that contains it with a
merge commit, never with squash or rebase.

A program upgrade on devnet does not update this app. After one, the Verify page
reports a changed deployment or executable, or "Not verified" if the size of the program changed. Review and change the recorded values in
`src/loan-release.ts` in a new release. If the loan program address changes, also
change `src/loan-wire.ts`, `server/index.mjs` and `scripts/release-manifest.mjs`.

## Artifact verification and monitoring

```sh
npm run release:manifest
node scripts/verify-release.mjs

gh attestation verify solo-web.tar.gz \
  --repo gatherdotfan/solana-defi-primitives \
  --signer-workflow gatherdotfan/solana-defi-primitives/.github/workflows/web-app.yml \
  --source-ref refs/heads/main \
  --source-digest <APPROVED_FULL_COMMIT_SHA>
```

From an independently trusted checkout and retained manifest:

```sh
node scripts/check-hosted-release.mjs \
  https://your-host.example /trusted/approved-release-manifest.json
```

The monitor compares listed public files, not server runtime behavior or every
possible selective response. Schedule it separately with alerting when hosting is
configured. Provenance establishes build attribution, not code safety. The build
toolchain, GitHub account, browser, wallet, host and RPC providers remain trust
boundaries. Protect privileged accounts, recovery methods and release credentials.
