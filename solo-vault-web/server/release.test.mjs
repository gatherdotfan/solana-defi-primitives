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
  await mkdir(join(root, "server"));
  const files = {
    "dist/index.html": "<html></html>",
    "dist/app.js": "export {};",
    "server/index.mjs": "export {};",
  };
  const manifest = { cluster: "devnet", files: {} };
  for (const [name, content] of Object.entries(files)) {
    await writeFile(join(root, name), content);
    manifest.files[name] = createHash("sha256").update(content).digest("hex");
  }
  assert.equal(await verifyRelease(root, manifest), 3);
  await writeFile(join(root, "server/index.mjs"), "changed");
  await assert.rejects(verifyRelease(root, manifest), /hash mismatch/);
  await writeFile(join(root, "server/index.mjs"), files["server/index.mjs"]);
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

test("hosted monitoring checks approved hashes and rejects missing or changed content", async () => {
  const { checkHostedRelease } =
    await import("../scripts/check-hosted-release.mjs");
  const hash = createHash("sha256").update("approved").digest("hex");
  const manifest = {
    files: {
      "dist/index.html": hash,
      "dist/assets/app.js": hash,
      "dist/wallets/README.md": hash,
      "dist/THIRD-PARTY-LICENSES.txt": hash,
    },
  };
  const requests = [];
  assert.equal(
    await checkHostedRelease(
      "https://example.invalid",
      manifest,
      async (url, opts) => {
        requests.push(url);
        assert.equal(opts.redirect, "error");
        return new Response("approved");
      },
    ),
    2,
  );
  assert.deepEqual(requests, [
    "https://example.invalid/",
    "https://example.invalid/assets/app.js",
  ]);
  await assert.rejects(
    checkHostedRelease(
      "https://example.invalid",
      manifest,
      async () => new Response("changed"),
    ),
    /hash mismatch/,
  );
  await assert.rejects(
    checkHostedRelease(
      "https://example.invalid",
      manifest,
      async () => new Response("missing", { status: 404 }),
    ),
    /unavailable/,
  );
  await assert.rejects(
    checkHostedRelease("https://example.invalid", { files: {} }),
    /Incomplete/,
  );
  await assert.rejects(
    checkHostedRelease("http://example.invalid", manifest),
    /HTTPS/,
  );
});
