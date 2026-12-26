import type { DevnetRpc } from "./rpc";
import {
  build,
  observe,
  compare,
  utc,
  auditRequest,
  messages,
  ttl,
  type Observation,
} from "./loan-evidence";
import { release, loanRecordURL, loanSourceURL } from "./loan-release";
import { GENESIS, explorer } from "./solana";

const element = <T extends HTMLElement = HTMLElement>(id: string) =>
  document.getElementById(id) as T;

export function evidencePanel(rpc: DevnetRpc) {
  if (typeof document === "undefined") return () => {};
  const box = element<HTMLDetailsElement>("evidence"),
    facts = element("evidence-facts"),
    status = element("evidence-status");
  const check = element<HTMLButtonElement>("evidence-check"),
    copy = element<HTMLButtonElement>("audit-copy"),
    feedback = element("audit-feedback"),
    manual = element<HTMLTextAreaElement>("audit-manual");
  const links = element("evidence-links");
  for (const [name, url] of [
    ["Program on Explorer ↗", explorer(release.program)],
    ["ProgramData ↗", explorer(release.data)],
    ["Pinned source · " + release.source.slice(0, 8) + " ↗", loanSourceURL],
    ["Pinned dependencies ↗", loanRecordURL],
    [
      "Verification limits ↗",
      loanSourceURL.replace("/tree/", "/blob/") + "/VERIFICATION.md",
    ],
  ]) {
    const a = document.createElement("a");
    a.textContent = name;
    a.href = url;
    a.target = "_blank";
    a.rel = "noopener noreferrer";
    links.append(a);
  }
  let version = 0,
    floor = 0,
    timer = 0,
    current: Observation | undefined;
  function reset() {
    ++version;
    window.clearTimeout(timer);
    current = undefined;
    feedback.textContent = "";
    status.textContent = "";
    delete status.dataset.state;
    facts.replaceChildren();
    element("evidence-time").textContent = "";
    element("evidence-authority").textContent = "";
    manual.hidden = true;
    manual.value = "";
    check.disabled = false;
    copy.disabled = false;
  }
  function render() {
    const state = compare(current, build),
      o = current;
    status.textContent = messages[state];
    status.dataset.state = state;
    element("evidence-authority").textContent = !o
      ? "Upgrade authority unknown. The release retained authority to change the program."
      : (state === "expired" ? "Last observation · " : "") +
        (o.authority
          ? "Upgrade authority enabled. The program can change."
          : "No upgrade authority was present.");
    element("evidence-time").textContent = o
      ? "Checked " + utc(o.checkedAt) + " · Finalized slot " + o.slot
      : "";
    const lines = [
      ["Program on devnet", release.program],
      ["Genesis", GENESIS],
      ["Loader", release.loader],
      ["ProgramData", release.data],
      ["Recorded deployment slot", String(release.deployed)],
      ["Last deployment slot", o ? String(o.deployment) : "Unknown"],
      ["Upgrade authority", o ? (o.authority ?? "None") : "Unknown"],
      ["Finalized chain time", o ? utc(o.clockMs) : "Unavailable"],
      ["Live ELF · SHA-256", o?.hash ?? "Unavailable"],
      ["Rebuilt ELF · SHA-256", build?.sha256 ?? "No rebuild in this app"],
      ["Recorded ELF · SHA-256", release.sha256],
      [
        "Rebuilt ELF length",
        build
          ? build.bytes.toLocaleString("en-US") + " bytes"
          : "No rebuild in this app",
      ],
      [
        "Payload allocation",
        release.allocation.toLocaleString("en-US") + " bytes",
      ],
      ["Pinned source commit", release.source],
      ["Program Git tree", release.programTree],
      ["Rebuilt at", build ? utc(Date.parse(build.builtAt)) : "Unavailable"],
      ["Build profile", "devnet · sBPF v3 · locked dependencies"],
      ["Pinned toolchain", release.tools],
      ["Build command", release.command],
      ["Cargo.lock · SHA-256", release.lock],
    ];
    facts.replaceChildren();
    for (const [label, value] of lines) {
      const dt = document.createElement("dt"),
        dd = document.createElement("dd");
      dt.textContent = label;
      dd.textContent = value;
      facts.append(dt, dd);
    }
  }
  function expire() {
    if (!current) return;
    const last = current;
    reset();
    // Keep the historical values for comparison, never a current success indicator.
    current = last;
    render();
  }
  async function refresh() {
    reset();
    const request = version;
    render();
    check.disabled = true;
    copy.disabled = true;
    status.dataset.state = "checking";
    status.textContent = "Checking the finalized devnet program…";
    try {
      const snapshot = await observe(rpc, floor);
      if (version !== request || !box.open) return;
      current = snapshot;
      floor = snapshot.slot;
      const remaining =
        Math.min(snapshot.clockMs, snapshot.checkedAt) + ttl - Date.now();
      if (remaining > 0) timer = window.setTimeout(expire, remaining + 1);
    } catch {
      // No previous success or untrusted provider error survives a failed check.
    } finally {
      if (version === request) {
        check.disabled = false;
        copy.disabled = false;
        render();
      }
    }
  }
  check.onclick = () => void refresh();
  box.ontoggle = () => {
    if (box.open) void refresh();
    else reset();
  };
  function resume() {
    if (
      box.open &&
      current &&
      status.dataset.state !== "expired" &&
      compare(current, build) === "expired"
    )
      expire();
  }
  document.addEventListener("visibilitychange", resume);
  window.addEventListener("pageshow", resume);
  copy.onclick = async () => {
    resume();
    const request = version;
    const prompt = auditRequest(current, build);
    feedback.textContent = "";
    manual.hidden = true;
    try {
      await navigator.clipboard.writeText(prompt);
      if (request === version) feedback.textContent = "Audit request copied.";
    } catch {
      if (request !== version) return;
      feedback.textContent =
        "Clipboard unavailable. Select and copy the request below.";
      manual.hidden = false;
      manual.value = prompt;
      manual.focus();
      manual.select();
    }
  };
  return (visible: boolean) => {
    box.hidden = !visible;
    if (!visible) {
      box.open = false;
      reset();
    }
  };
}
