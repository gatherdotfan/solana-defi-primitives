# Contributing

Everybody can help. The most useful help is to check the program and to say what you found.

- **A security problem:** report it privately, as described in [SECURITY.md](SECURITY.md).
- **A mistake, a question or an idea:** open an
  [issue](https://github.com/gatherdotfan/solana-defi-primitives/issues).
- **A result of your own checks:** an issue is welcome, also when everything passed. Say which
  commit, system and tool versions you used. A build with the same hash on Linux would help
  others most.

## Changes

- **The loan program is finished.** Its goal is to be as small as possible and very safe, so new
  features are not added to it. Report a bug instead of sending a changed program: every
  change to it needs new proofs and tests.
- **Tests, proofs, documents and the website:** pull requests to `main` are welcome. Keep them small, and
  say how you tested them.

Before a pull request for the website, run this in `web-app`:

```sh
npm ci --ignore-scripts
npm run check
npm run test:browser
```

The last command needs Google Chrome. Set `CHROME_CHANNEL` to use another installed browser, for
example `msedge`.

For the tests and proofs of the program, see [VERIFICATION.md](solo-loan/VERIFICATION.md). If you change a
code sample in the [developer guide](solo-loan/docs/INTEGRATION.md), also run `solo-loan/tests/guide/run.sh`, after the steps in
[Prepare the tests](solo-loan/VERIFICATION.md#prepare-the-tests).

Never put keys, recovery phrases or private data into an issue or a commit. Contributions are under the
[MIT license](LICENSE).
