import { readFile, readdir, mkdir, writeFile } from "node:fs/promises";
import { execFileSync } from "node:child_process";
import { createHash } from "node:crypto";
import { resolve, relative } from "node:path";
const root = resolve(import.meta.dirname, "..");
async function files(dir) {
  const entries = await readdir(dir, { withFileTypes: true });
  const list = [];
  for (const entry of entries) {
    const path = resolve(dir, entry.name);
    if (entry.isDirectory()) list.push(...(await files(path)));
    else if (entry.isFile()) list.push(path);
  }
  return list;
}
const paths = [
  ...(await files(resolve(root, "src"))),
  ...(await files(resolve(root, "server"))),
  ...(await files(resolve(root, "dist"))),
  ...["package.json", "package-lock.json", "index.html", "vite.config.ts"].map(
    (p) => resolve(root, p),
  ),
].sort();
const hashes = {};
for (const path of paths)
  hashes[relative(root, path)] = createHash("sha256")
    .update(await readFile(path))
    .digest("hex");
const sourceCommit = execFileSync("git", ["rev-parse", "HEAD"], {
  cwd: root,
  encoding: "utf8",
}).trim();
const manifest = {
  schemaVersion: 1,
  sourceCommit,
  nodeVersion: process.version,
  workflowRun: process.env.GITHUB_RUN_ID ?? null,
  workflowAttempt: process.env.GITHUB_RUN_ATTEMPT ?? null,
  cluster: "devnet",
  program: "GfwsbvZxLU4Jyyw7StcFBzTAvMh7ztPdn9VkYZE4xLgw",
  files: hashes,
};
await mkdir(resolve(root, "artifacts"), { recursive: true });
await writeFile(
  resolve(root, "artifacts/release-manifest.json"),
  JSON.stringify(manifest, null, 2) + "\n",
);
console.log("Wrote artifacts/release-manifest.json (public file hashes only).");
