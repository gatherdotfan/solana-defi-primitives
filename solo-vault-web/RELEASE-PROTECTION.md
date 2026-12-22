# Web release protections

This work changes only web release tooling and GitHub repository configuration.
It does not deploy to AWS, change contracts, inspect wallet keys or change loader
authorities. The local acceptance preview remains independently pinned.

## Inspected and enforced

GitHub repository: `gatherdotfan/solana-defi-primitives` (public).
Inspection found no main protection, no rulesets, no environments, no Actions
secrets/variables, and only `gatherdotfan` as collaborator. Existing CI passed and
the default workflow token was already read-only with review approval disabled.
The owner reports authenticator-app MFA enabled for GitHub and AWS. This was
not independently confirmed through the API. Hardware-backed keys/passkeys remain
a recommended improvement, not a completed control. Local AWS profile names belong to older Gusto
work; no profile has been selected or used for this application.

Configured and read back:

- Active main ruleset: PR required, `verify` required from GitHub Actions app
  15368, branch must be current, resolved conversations, no force push/deletion,
  no bypass actors. Direct pushes used in earlier development are no longer the
  normal integration path.
- Main PR approval count is **zero** under the approved solo-owner process.
  Required CI and PRs remain enforced. The owner can merge their own passing PR;
  this is not independent human review. A second person is not a prerequisite
  for release. If collaborators join later, reconsider independent code review.
- Actions restricted to GitHub-owned actions with full commit pins required.
  Existing read-only token defaults and disabled PR approval remain in place.
- `web-production` environment: only the `main` branch, owner review required,
  self-review allowed so the sole owner can approve a run they initiated, but
  admin bypass remains disabled. The required reviewer is `gatherdotfan`. This
  is a deliberate human checkpoint, not a two-person control. No current job
  deploys to this environment and no AWS credentials are present.

## Verified artifacts and provenance

The web workflow runs on every main-targeting PR so its required check cannot be
left pending by path filters. It uses pinned official actions, Node 24.24.0,
`npm ci --ignore-scripts`, formatting, unit/server tests, dependency audit,
production build and simulated Chrome browser journeys. No PR checkout runs with
OIDC or attestation write permissions. A separate main-push-only job receives the
exact artifact ID from the successful build, executes no artifact code and emits
GitHub build provenance for the runtime tarball.

The runtime tarball contains only `dist/`, `server/index.mjs` and the manifest.
It contains no source keys, env files, node_modules or development artifacts.
The manifest records commit, Node version, run ID and attempt plus file hashes.
The verifier now also requires the runtime server hash, not only browser assets.
A tarball hash covers the entire package; GitHub artifacts are retained for 90
days, not indefinitely. Retain the approved manifest, archive, hash and provenance
in a separately controlled release store before deployment. An archive hash next
to an archive is not independent evidence if both can be replaced.

Before approving a future release, obtain the artifact from its verified main
run and verify provenance with trusted tools, including repository, signer
workflow and the intended main source commit:

```sh
gh attestation verify solo-web.tar.gz \
  --repo gatherdotfan/solana-defi-primitives \
  --signer-workflow gatherdotfan/solana-defi-primitives/.github/workflows/solo-vault-web.yml \
  --source-ref refs/heads/main \
  --source-digest <APPROVED_FULL_COMMIT_SHA>
```

Do not treat provenance as proof that the approved code is benign. A compromised
GitHub owner or release workflow remains a trust boundary. Protect the reviewer
and workflow ownership as well as the artifact. GitHub-hosted runner images and
transitive action dependencies also remain part of the build trust boundary.

## Hosted-file monitoring (prepared, not scheduled)

From a trusted checkout, using the independently retained approved manifest:

```sh
node solo-vault-web/scripts/check-hosted-release.mjs \
  https://<distribution>.cloudfront.net /trusted/approved-release-manifest.json
```

The monitor checks every listed public build file, exact bytes, successful HTTP
status, no redirects and bounded responses. A mismatch fails nonzero. It cannot
enumerate unlisted remote URLs, detect every selective response, prove server
code identity or protect a compromised browser. Correlate with deployed image
identity and audit logs. Schedule it outside the serving account with alerting
once an endpoint and alert recipient exist. No monitoring job is claimed active.

## AWS credentials (template only)

`release/aws-oidc-trust.template.json` binds short-lived role assumption to this
repository's `web-production` environment and the AWS STS audience. It is not a
usable role until ACCOUNT_ID is replaced and the resource-scoped IAM permissions
are reviewed. No wildcards for repository/ref and no stored AWS access keys.
The main-only environment restriction is essential because environment-based
OIDC subjects do not themselves identify a branch. Add explicit repository and
workflow safeguards to the final deployment design; never run PR code in an
AWS-authenticated job. Final permissions need concrete ECR/ECS/CloudFront/log/secret
resource identities. No account-wide policy has been created as a shortcut.

## Owner actions before public release

1. Keep authenticator MFA enabled. Confirm AWS root and everyday admin coverage;
   protect recovery email, password manager/authenticator sync, infrastructure
   dashboards and future registrar/DNS accounts. Prefer FIDO2 keys/passkeys for
   the most sensitive accounts, with a backup and offline recovery codes. Never
   share credentials or recovery material in chat.
2. Personally review and approve each exact production release in GitHub. Agents
   may prepare evidence and queue an explicitly authorized release but must never
   approve/reject production jobs, bypass gates or automate your approval.
3. Select the intended AWS account/profile, region and budget. Review the final
   OIDC role and least-privilege resource policy before authorizing provisioning.
4. Select independent evidence retention and monitoring/alert ownership. Protect
   the domain registrar with hardware MFA when a domain is purchased.

References: [GitHub secure use](https://docs.github.com/en/actions/reference/security/secure-use),
[GitHub artifact attestations](https://docs.github.com/en/actions/concepts/security/artifact-attestations),
[GitHub AWS OIDC](https://docs.github.com/en/actions/how-tos/secure-your-work/security-harden-deployments/oidc-in-aws).

## Solo-owner release procedure

1. Prepare a scoped PR and pass required CI; merge through normal protected-main
   rules. Source merging alone never authorizes deployment.
2. Build once from the approved main commit. Record the full commit, successful
   workflow run, immutable artifact ID, archive/image digest and rollback artifact.
   Verify provenance against the exact repository, workflow, main ref and commit.
3. Prepare the deployment plan and release summary for the owner. It must state
   environment, AWS account/region, public URL, configuration changes, costs and
   rollback target. Do not select a mutable `latest` artifact after approval.
4. After explicit deployment authorization, a future manual deployment workflow
   must wait at `web-production`. The owner personally clicks Review deployments
   and Approve in GitHub after checking the exact release summary. Agents must
   not call the approval API or click the approval button using the owner's session.
5. The approved job must revalidate and deploy that exact artifact without a
   rebuild, acquire only short-lived resource-scoped AWS credentials, then run
   hosted integrity and functional checks. Serialize production deployments.
   A changed artifact, target or configuration requires a fresh approval.
6. Record the release evidence outside the serving environment and retain a tested
   rollback. Rollbacks also need owner approval; never bypass the release gate.

This procedure is documented and the GitHub environment gate is configured;
there is not yet a deployment workflow, AWS role or cloud deployment. The owner
approval cannot yet be exercised end-to-end. No AWS deployment is authorized by
this document. Initial hosting will use an AWS-generated CloudFront HTTPS URL.

GitHub cannot distinguish the owner from automation using the same account/token.
An already compromised owner session can approve a release or change repository
settings. The prohibition on agent approvals is an operating rule, not a technical
identity separation. MFA, limited token/session exposure, hardened release
workflows and independently retained evidence reduce risk but do not eliminate
this single-account trust boundary. MFA is not necessarily re-prompted for every
approval. Do not claim independent review or guaranteed frontend integrity.
