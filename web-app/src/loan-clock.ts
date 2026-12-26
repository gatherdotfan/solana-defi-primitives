// Time estimates only trigger reads. Only the on-chain clock determines actions.
export function countdown(seconds: bigint) {
  const pad = (n: bigint) => n.toString().padStart(2, "0");
  const days = seconds / 86400n;
  const hms = [(seconds / 3600n) % 24n, (seconds / 60n) % 60n, seconds % 60n]
    .map(pad)
    .join(":");
  return days ? days + "d " + hms : hms;
}

export class LoanClock {
  private timer?: number;
  private due?: number;
  private stopped = false;
  private display?: { element: HTMLElement; seconds: bigint; start: number };
  constructor(private readonly recheck: () => void) {}

  // Wake at the earliest deadline, even when another loan in the list
  // has an earlier one than the loan displayed. Only the visible timer ticks every second.
  watch(seconds: bigint, display?: HTMLElement) {
    if (this.stopped || seconds <= 0n) return;
    const start = performance.now();
    const due = start + Number(seconds) * 1000;
    if (display) this.display = { element: display, seconds, start };
    if (this.due !== undefined && this.due <= due && !display) return;
    this.due = Math.min(this.due ?? due, due);
    if (this.timer !== undefined) window.clearTimeout(this.timer);
    this.tick();
  }

  private tick = () => {
    if (this.stopped || this.due === undefined) return;
    const now = performance.now();
    let wait = Math.min(Math.ceil(this.due - now), 2147483647);
    if (wait <= 0) {
      this.stop();
      this.recheck();
      return;
    }
    if (this.display) {
      const { element, seconds, start } = this.display;
      const elapsed = Math.max(0, now - start);
      element.textContent = countdown(
        seconds - BigInt(Math.floor(elapsed / 1000)),
      );
      wait = Math.min(wait, Math.ceil(1000 - (elapsed % 1000)));
    }
    this.timer = window.setTimeout(this.tick, wait);
  };

  stop() {
    this.stopped = true;
    if (this.timer !== undefined) window.clearTimeout(this.timer);
  }
}
