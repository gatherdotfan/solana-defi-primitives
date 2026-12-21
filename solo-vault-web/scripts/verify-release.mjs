// Run from a trusted checkout/CI job with a separately retained release manifest.
import { readFile, readdir, realpath } from "node:fs/promises";
import { createHash } from "node:crypto";
import { resolve, relative, sep } from "node:path";
import { fileURLToPath } from "node:url";

export async function verifyRelease(root, manifest) {
  root = await realpath(root);
  if (
    manifest.cluster !== "devnet" ||
    !manifest.files ||
    typeof manifest.files !== "object"
  )
    throw new Error("Invalid release manifest");
  const expected = Object.keys(manifest.files).filter(
    (p) => p.startsWith("dist/") || p === "server/index.mjs",
  );
  if (
    !expected.includes("dist/index.html") ||
    !expected.includes("server/index.mjs") ||
    expected.length < 3
  )
    throw new Error("Incomplete release manifest");
  const actual = ["server/index.mjs"];
  async function walk(dir) {
    for (const entry of await readdir(dir, { withFileTypes: true })) {
      const path = resolve(dir, entry.name);
      if (entry.isSymbolicLink())
        throw new Error("Release symlinks are forbidden");
      if (entry.isDirectory()) await walk(path);
      else if (entry.isFile()) actual.push(relative(root, path));
      else throw new Error("Unsupported release entry");
    }
  }
  await walk(resolve(root, "dist"));
  if (JSON.stringify(actual.sort()) !== JSON.stringify(expected.sort()))
    throw new Error("Release file inventory mismatch");
  for (const name of expected) {
    const path = await realpath(resolve(root, name));
    if (!path.startsWith(root + sep))
      throw new Error("Release path outside root");
    const hash = createHash("sha256")
      .update(await readFile(path))
      .digest("hex");
    if (hash !== manifest.files[name])
      throw new Error("Release hash mismatch: " + name);
  }
  return expected.length;
}
if (
  process.argv[1] &&
  resolve(process.argv[1]) === fileURLToPath(import.meta.url)
) {
  const root = process.argv[3]
    ? resolve(process.argv[3])
    : resolve(import.meta.dirname, "..");
  const manifest = JSON.parse(
    await readFile(
      resolve(
        process.argv[2] ?? resolve(root, "artifacts/release-manifest.json"),
      ),
      "utf8",
    ),
  );
  console.log(
    `Verified ${await verifyRelease(root, manifest)} built files against supplied manifest.`,
  );
}
