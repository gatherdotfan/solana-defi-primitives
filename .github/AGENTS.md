# Release administration rules

The owner uses one GitHub account. Main changes require a PR and passing CI;
production deployment requires the human owner to approve the exact release.

- Agents may prepare PRs, verification evidence and concrete release plans.
- Merging source is not deployment authorization. Obtain explicit deployment
  authorization before queueing an AWS deployment.
- Never approve or reject production environment jobs on the owner's behalf,
  through either browser or API. Do not automate owner approval.
- Do not bypass gates or lower protection settings as a workaround. A change to
  approval policy requires an explicit user instruction.
- Keep AWS credentials out of build/PR jobs. Future deployment must use the
  protected web-production environment and short-lived scoped OIDC credentials.
- Preserve contracts, shared wallets and unrelated work when changing web release
  tooling. Never copy secrets or recovery codes into Git, logs or chat.
- Follow solo-vault-web/RELEASE-PROTECTION.md for the solo-owner release procedure.
