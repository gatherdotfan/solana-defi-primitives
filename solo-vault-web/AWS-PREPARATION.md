# AWS devnet hosting preparation

Status: planning only; no AWS resources created, no credentials inspected, no
contract changes or hosting deployment. Prepared 2026-12-21. Keep the active
acceptance preview on 4175 unchanged during infrastructure work.

## Proposed architecture

Use one same-origin Node service for built static assets and `/rpc`, running on
ECS Fargate behind an HTTPS Application Load Balancer. Use ACM for TLS, a regional
WAF web ACL for request limits, ECR for immutable image releases, Secrets Manager
for the server-only Helius RPC URL, and CloudWatch for redacted logs and alarms.
Use private task subnets with controlled outbound access. Document the NAT and
load-balancer cost before provisioning; one task is a staging cost option, not
an availability guarantee. Region, domain, account, budget and availability target
still need confirmation. Do not select or modify an unrelated existing VPC.

App Runner is not the default recommendation: AWS documents that it is closed to
new customers. This design instead uses established ECS/ALB resources.

## Existing controls and work to implement

The server already checks the exact Host and browser Origin, restricts RPC methods
and discovery filters, bounds request/response sizes, validates devnet genesis,
sets CSP/security headers, avoids upstream secret disclosure and emits redacted
structured logs. These are existing controls, not proof of complete hardening.

Before public hosting:

1. Add a per-process concurrent RPC request cap and configurable aggregate budget.
   Current rate limiting uses socket peer addresses, so a reverse proxy may group
   users together. Apply per-client IP limits at WAF; do not trust arbitrary
   X-Forwarded-For headers in the app. Bound expensive transaction/status queries.
2. Make health checks compatible with ALB target Host headers without relaxing Host
   validation on normal pages or RPC. Keep process health separate from upstream
   readiness so a Helius outage does not cause a task restart loop.
3. Prepare a multi-stage container with a digest-pinned Node LTS base, locked npm
   install, non-root runtime and read-only filesystem. Copy only built assets and
   server code into the runtime. Use an allowlisted build context excluding .env,
   wallets, keys, Git metadata and test artifacts. Docker is not installed in the
   current environment, so container execution remains an explicit validation gate.
4. Prepare infrastructure as code: private task ingress only from the ALB,
   HTTP-to-HTTPS redirect, exact public origin, immutable image reference, no
   application task IAM permissions, execution-role access limited to ECR/logs
   and the specific RPC secret, bounded task scaling, log retention and alarms.
5. Keep RPC secret rotation separate from builds. A task restart/new deployment is
   needed to load an updated secret injected as an environment variable. Do not
   put its value in commands, templates, logs, browser bundles or GitHub variables.
6. Configure WAF limits and provider quotas together; same-origin checks are not
   authentication and alone do not protect paid RPC capacity. Avoid logging wallet
   addresses, signatures, RPC bodies or full query strings at the edge.
7. Enable deployment health checks and ECS circuit-breaker rollback. Keep the
   previous reviewed image/configuration and test rollback. Preserve origin,
   program IDs and pending-transaction storage compatibility across releases.
8. Use a scoped GitHub OIDC deployment role, protected deployment environment and
   immutable release artifacts. No long-lived AWS keys in GitHub or the repository.

## Verification and release gates

- Dependency advisory check completed with zero reported vulnerabilities for the
  current lockfile. This is a point-in-time scan, not a security guarantee.
- Rerun client/server tests, browser journeys and production build after hardening.
- Validate the IaC schema and inspect a non-executed change set before approval.
- Build, scan and run the actual Linux container; verify graceful shutdown, Host
  handling, secret exclusion, resource limits and log redaction.
- Record source, lockfile, bundle and image hashes and a rollback procedure.
- Deploy only after explicit resource/cost approval; then test HTTPS, readiness,
  edge limits and real extension signing on the final domain.
- Real-wallet UI surplus recovery, USDC fallback/delivery and provider-specific
  acceptance remain separate open release checks. Updated repayment/cleanup and
  automatic maturity/claim flows have now been observed with real wallets.

## Authoritative references

- [App Runner availability](https://docs.aws.amazon.com/apprunner/latest/api/API_CreateService.html)
- [ECS secret injection and rotation](https://docs.aws.amazon.com/AmazonECS/latest/developerguide/secrets-envvar-secrets-manager.html)
- [ALB health-check troubleshooting](https://docs.aws.amazon.com/elasticloadbalancing/latest/application/load-balancer-troubleshooting.html)
- [ECS deployment rollback](https://docs.aws.amazon.com/AmazonECS/latest/developerguide/deployment-circuit-breaker.html)
- [WAF rate rules](https://docs.aws.amazon.com/AWSCloudFormation/latest/TemplateReference/aws-properties-wafv2-webacl-ratebasedstatement.html)
