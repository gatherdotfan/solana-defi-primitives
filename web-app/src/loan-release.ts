// Public pins, never a successful verification result. Revisit as a unit after an upgrade.
export const release = {
  name: "Solo Loan",
  directory: "solo-loan",
  allocation: 34408,
  repository: "https://github.com/gatherdotfan/solana-defi-primitives",
  source: "a8813731500b4f62c8559af7fb554138b5c803c0",
  programTree: "7d124a3242598446dc1a5078d2dbe476ec86dfe5",
  program: "8aDAy3oHo9E6DEqE2iLKgdVH8eFRd1qfnzZYXYTiHo6K",
  data: "Chw2X8vq73HEcNr6kuD42tago312pKjQuhKLzunqThUA",
  loader: "BPFLoaderUpgradeab1e11111111111111111111111",
  authority: "7UYjvyr5D4yK1Lsbwbee8mDFymchmQpifoWpDJjSFzE5",
  deployed: 536509695,
  bytes: 34408,
  sha256: "e0f6c563c113b039924fe257800e1f214e2d81fa09c65e9ba413c16005fc7a9a",
  lock: "3288f77bec1d4e7d2f9a8011a082544a5ff31a0bdb383b15c61ac68a6b7a8718",
  tools: "Rust/Cargo 1.100.0 · cargo-build-sbf 4.1.0 · platform-tools v1.56",
  command:
    "cargo build-sbf --arch v3 --tools-version v1.56 -- --features devnet --locked",
} as const;
export type Release = typeof release;
export const loanSourceURL =
  release.repository + "/tree/" + release.source + "/solo-loan";
export const loanRecordURL =
  release.repository +
  "/blob/" +
  release.source +
  "/solo-loan/program/Cargo.lock";
export type Rebuild = {
  source: string;
  tree: string;
  lock: string;
  command: string;
  tools: string;
  sha256: string;
  bytes: number;
  builtAt: string;
};
