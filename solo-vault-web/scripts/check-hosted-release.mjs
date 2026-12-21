// Use from trusted tooling with an independently retained approved manifest.
import { createHash } from "node:crypto";
import { readFile } from "node:fs/promises";
import { resolve } from "node:path";
import { fileURLToPath } from "node:url";

export async function checkHostedRelease(origin, manifest, fetchImpl = fetch) {
  const url = new URL(origin);
  if (
    url.origin !== origin ||
    (url.protocol !== "https:" &&
      !(
        url.protocol === "http:" &&
        ["127.0.0.1", "localhost"].includes(url.hostname)
      ))
  )
    throw new Error(
      "An exact HTTPS origin is required (loopback HTTP allowed)",
    );
  const files = Object.entries(manifest.files ?? {}).filter(
    ([name]) =>
      name === "dist/index.html" ||
      ((name.startsWith("dist/assets/") || name.startsWith("dist/wallets/")) &&
        /\.(?:html|js|css|svg|png|woff2)$/.test(name)),
  );
  if (
    !files.some(([name]) => name === "dist/index.html") ||
    files.length < 2 ||
    files.length > 500
  )
    throw new Error("Incomplete or excessive manifest");
  for (const [name, hash] of files) {
    if (
      !/^dist\/(?:[A-Za-z0-9_-]+\/)*[A-Za-z0-9_.-]+$/.test(name) ||
      name.split("/").some((part) => part.startsWith(".")) ||
      !/^[0-9a-f]{64}$/.test(hash)
    )
      throw new Error("Invalid manifest entry");
  }
  let total = 0;
  for (const [name, expected] of files) {
    const path = name === "dist/index.html" ? "/" : "/" + name.slice(5);
    const response = await fetchImpl(origin + path, {
      redirect: "error",
      cache: "no-store",
      signal: AbortSignal.timeout(10_000),
    });
    if (response.status !== 200 || !response.body)
      throw new Error("Hosted file unavailable: " + name);
    const hash = createHash("sha256");
    const reader = response.body.getReader();
    let size = 0;
    try {
      for (;;) {
        const { done, value } = await reader.read();
        if (done) break;
        size += value.length;
        total += value.length;
        if (size > 8_000_000 || total > 50_000_000)
          throw new Error("Hosted response too large");
        hash.update(value);
      }
    } finally {
      await reader.cancel().catch(() => {});
    }
    if (hash.digest("hex") !== expected)
      throw new Error("Hosted hash mismatch: " + name);
  }
  return files.length;
}
if (
  process.argv[1] &&
  resolve(process.argv[1]) === fileURLToPath(import.meta.url)
) {
  try {
    const manifest = JSON.parse(await readFile(process.argv[3], "utf8"));
    console.log(
      `Verified ${await checkHostedRelease(process.argv[2], manifest)} hosted files.`,
    );
  } catch {
    console.error(
      "Hosted release verification failed. Check the trusted manifest and configured origin.",
    );
    process.exitCode = 1;
  }
}
