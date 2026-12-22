import { withTransactionLock } from "../src/coordination";
const status = document.getElementById("status")!;
let release: () => void = () => {};
const error = (value: unknown) => {
  status.textContent = value instanceof Error ? value.message : String(value);
};
document.getElementById("hold")!.onclick = () =>
  void withTransactionLock(navigator.locks, async () => {
    status.textContent = "Lock held";
    await new Promise<void>((resolve) => {
      release = resolve;
    });
    status.textContent = "Lock released";
  }).catch(error);
document.getElementById("try")!.onclick = () =>
  void withTransactionLock(navigator.locks, async () => {
    status.textContent = "Lock acquired successfully";
  }).catch(error);
document.getElementById("release")!.onclick = () => release();
