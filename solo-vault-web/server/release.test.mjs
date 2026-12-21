import { test } from "node:test";
import assert from "node:assert/strict";
import { mkdtemp, mkdir, writeFile, rm } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { createHash } from "node:crypto";
import { verifyRelease } from "../scripts/verify-release.mjs";

test("trusted release manifest requires complete matching build inventory", async (t) => {
  const root = await mkdtemp(join(tmpdir(), "web-release-"));
  t.after(() => rm(root, { recursive: true, force: true }));
  await mkdir(join(root, "dist"));
  const files = {
    "dist/index.html": "<html></html>",
    "dist/app.js": "export {};",
  };
  const manifest = { cluster: "devnet", files: {} };
  for (const [name, content] of Object.entries(files)) {
    await writeFile(join(root, name), content);
    manifest.files[name] = createHash("sha256").update(content).digest("hex");
  }
  assert.equal(await verifyRelease(root, manifest), 2);
  await writeFile(join(root, "dist/app.js"), "changed");
  await assert.rejects(verifyRelease(root, manifest), /hash mismatch/);
  await writeFile(join(root, "dist/app.js"), files["dist/app.js"]);
  await writeFile(join(root, "dist/extra.js"), "unexpected");
  await assert.rejects(verifyRelease(root, manifest), /inventory mismatch/);
  await assert.rejects(
    verifyRelease(root, { cluster: "devnet", files: {} }),
    /Incomplete/,
  );
});
