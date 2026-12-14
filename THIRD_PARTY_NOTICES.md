# Third-party notices

The repository's original project code and documentation use the MIT license.
Dependencies and derived third-party material retain their respective licenses.

## lean-svm compiler patch

`vault-v1/toolchain/lean-svm-cursor.patch` modifies material from
[aeyakovenko/lean-svm](https://github.com/aeyakovenko/lean-svm), revision
`45d738cfaafb16bf3f74604a7d660484d5b3a554`.

Copyright 2026 lean-svm contributors.

The patch is distributed under Apache License 2.0, whose complete text is retained
in `vault-v1/toolchain/LICENSE-lean-svm`. The project MIT license does not replace
that license. Local modifications add allocation-cursor independence proofs,
an identical-memory syscall checker rule, regression theorems, and increased
certificate-construction traversal fuel. The changes and hashes are documented in
`vault-v1/toolchain/README.md` and `vault-v1/toolchain/lean-svm.json`.

The full SDK, Rust dependencies and Squads implementation are obtained separately;
they are not vendored into this repository.
