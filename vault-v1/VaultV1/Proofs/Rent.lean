import VaultV1.Rent
import LeanSVM.Verify.Specs

open LeanSVM LeanSVM.Verify

namespace VaultV1.Proofs

/-- A precise supported policy, rather than an assumption that rent remains at
its old 3,480 lamports/year or that every binary64 threshold is supported. -/
def SupportedRent (rate threshold : UInt64) : Prop :=
  (threshold = rentThresholdOne ∧ rate ≤ rentRateBoundOne) ∨
  (threshold = rentThresholdTwo ∧ rate ≤ rentRateBoundTwo)

/-- Integer interpretation of the official on-chain branches. This definition
is only related to successful executions under `SupportedRent`. -/
def minimumReserve (rate threshold : UInt64) : Nat :=
  if threshold = rentThresholdOne then 272 * rate.toNat else 544 * rate.toNat

/-- Full withdrawal keeps both the network rent minimum and one lamport so the
canonical immutable account remains live even when the network rent rate is zero. -/
def effectiveReserve (rate threshold : UInt64) : Nat :=
  max (minimumReserve rate threshold) 1

theorem effectiveReserve_positive (rate threshold : UInt64) :
    0 < effectiveReserve rate threshold := by
  unfold effectiveReserve
  omega

theorem effectiveReserve_zero_rate (threshold : UInt64) :
    effectiveReserve 0 threshold = 1 := by
  simp [effectiveReserve, minimumReserve]

theorem effectiveReserve_eq_minimum (rate threshold : UInt64)
    (hPositive : 0 < minimumReserve rate threshold) :
    effectiveReserve rate threshold = minimumReserve rate threshold := by
  unfold effectiveReserve
  omega

theorem retainedReserve_toNat (raw : UInt64) :
    (retainedReserve raw).toNat = max raw.toNat 1 := by
  by_cases hz : raw = 0
  · simp [retainedReserve, hz]
  · have hn : raw.toNat ≠ 0 := by
      intro h
      exact hz (UInt64.toNat_inj.mp h)
    simp only [retainedReserve, beq_false_of_ne hz, Bool.false_eq_true, ite_false]
    omega

/-- Successful execution of the real arithmetic adapter reads an explicitly
supported policy, returns its exact nonwrapping natural-number reserve, and
leaves the entire VM state unchanged. -/
theorem reserveFromParams_exact {rate threshold result : UInt64} {s t : SvmState}
    (run : reserveFromParams rate threshold s = .ok result t) :
    SupportedRent rate threshold ∧
    result.toNat = minimumReserve rate threshold ∧ t = s := by
  unfold reserveFromParams at run
  split at run
  next hOne =>
    have hThreshold : threshold = rentThresholdOne := by simpa using hOne
    rcases (bind_ok_iff _ _ _ _ _).mp run with ⟨_, u, hRate, hMul⟩
    obtain ⟨hBound, rfl⟩ := (require_ok_iff _ _ _ _ _).mp hRate
    obtain ⟨_, _, hValue, hState⟩ := (checkedMul64_ok_iff _ _ _ _ _).mp hMul
    refine ⟨Or.inl ⟨hThreshold, by simpa using hBound⟩, ?_, hState⟩
    simpa [minimumReserve, hThreshold, stateSize] using hValue
  next hNotOne =>
    split at run
    next hTwo =>
      have hThreshold : threshold = rentThresholdTwo := by simpa using hTwo
      have hNe : threshold ≠ rentThresholdOne := by simpa using hNotOne
      rcases (bind_ok_iff _ _ _ _ _).mp run with ⟨_, u, hRate, hMul⟩
      obtain ⟨hBound, rfl⟩ := (require_ok_iff _ _ _ _ _).mp hRate
      obtain ⟨_, _, hValue, hState⟩ := (checkedMul64_ok_iff _ _ _ _ _).mp hMul
      refine ⟨Or.inr ⟨hThreshold, by simpa using hBound⟩, ?_, hState⟩
      simpa [minimumReserve, hNe, stateSize] using hValue
    next =>
      simp only [fail_ok_iff] at run

/-- Unsupported threshold encodings reject explicitly and preserve state. -/
theorem reserveFromParams_unsupported (rate threshold : UInt64) (s : SvmState)
    (hOne : threshold ≠ rentThresholdOne) (hTwo : threshold ≠ rentThresholdTwo) :
    reserveFromParams rate threshold s = .err Err.unsupportedSysvar s := by
  simp [reserveFromParams, hOne, hTwo, SolanaM.fail]

/-- Constructive execution for the SIMD-0194 branch. -/
theorem reserveFromParams_one_succeeds (rate : UInt64) (s : SvmState)
    (hRate : rate ≤ rentRateBoundOne) :
    reserveFromParams rate rentThresholdOne s = .ok (272 * rate) s := by
  have hNat : rate.toNat ≤ 1759197129867 := UInt64.le_iff_toNat_le.mp hRate
  have hFit : (272 : UInt64).toNat * rate.toNat < 2 ^ 64 := by
    change 272 * rate.toNat < 2 ^ 64
    omega
  have hRun := checkedMul64_succeeds 272 rate s hFit
  simpa [reserveFromParams, hRate, stateSize, SolanaM.require, Bind.bind, SolanaM.bind,
    SolanaM.pure] using hRun

/-- Constructive execution for the historical 2.0 branch. -/
theorem reserveFromParams_two_succeeds (rate : UInt64) (s : SvmState)
    (hRate : rate ≤ rentRateBoundTwo) :
    reserveFromParams rate rentThresholdTwo s = .ok (544 * rate) s := by
  have hNat : rate.toNat ≤ 879598564933 := UInt64.le_iff_toNat_le.mp hRate
  have hFit : (544 : UInt64).toNat * rate.toNat < 2 ^ 64 := by
    change 544 * rate.toNat < 2 ^ 64
    omega
  have hRun := checkedMul64_succeeds 544 rate s hFit
  simpa [reserveFromParams, rentThresholdOne, rentThresholdTwo, hRate,
    stateSize, SolanaM.require, Bind.bind, SolanaM.bind, SolanaM.pure] using hRun

theorem reserveFromParams_supported_succeeds (rate threshold : UInt64) (s : SvmState)
    (supported : SupportedRent rate threshold) :
    ∃ result, reserveFromParams rate threshold s = .ok result s ∧
      result.toNat = minimumReserve rate threshold := by
  rcases supported with ⟨rfl, hRate⟩ | ⟨rfl, hRate⟩
  · have hRun := reserveFromParams_one_succeeds rate s hRate
    exact ⟨_, hRun, (reserveFromParams_exact hRun).2.1⟩
  · have hRun := reserveFromParams_two_succeeds rate s hRate
    exact ⟨_, hRun, (reserveFromParams_exact hRun).2.1⟩

/-- Constructive execution of the actual syscall and arithmetic path for every
supported rent rate and aligned stack buffer, not a closed example evaluation. -/
theorem reserveFromSysvar_succeeds (buffer : Ptr) (s : SvmState)
    (hNonzero : buffer ≠ 0) (hStack : buffer.toNat < ACC_MEM_LO.toNat)
    (hAlign : buffer.toNat % 8 = 0)
    (supported : SupportedRent s.rent.lamportsPerByteYear s.rent.exemptionThresholdBits) :
    ∃ result t, reserveFromSysvar buffer s = .ok result t ∧
      result.toNat = minimumReserve s.rent.lamportsPerByteYear s.rent.exemptionThresholdBits := by
  obtain ⟨u, hGet, _, hRate, hThreshold, _, _, _⟩ :=
    (sysGetRent_spec buffer s).2 hNonzero hStack hAlign
  obtain ⟨result, hParams, hValue⟩ := reserveFromParams_supported_succeeds
    s.rent.lamportsPerByteYear s.rent.exemptionThresholdBits u supported
  refine ⟨result, u, ?_, hValue⟩
  simp [reserveFromSysvar, getRent, Bind.bind, SolanaM.bind, hGet,
    SolanaM.require, SolanaM.pure, loadU64, rawLoadU64, hRate, hThreshold, hParams]

/-- The real syscall-reading adapter returns the reserve from the VM's current
Rent sysvar and changes memory only in the supplied, valid stack scratch.
The three hypotheses are syscall-buffer geometry, not reserve conclusions. -/
theorem reserveFromSysvar_exact {buffer result : UInt64} {s t : SvmState}
    (hNonzero : buffer ≠ 0) (hStack : buffer.toNat < ACC_MEM_LO.toNat)
    (hAlign : buffer.toNat % 8 = 0)
    (run : reserveFromSysvar buffer s = .ok result t) :
    SupportedRent s.rent.lamportsPerByteYear s.rent.exemptionThresholdBits ∧
    result.toNat = minimumReserve s.rent.lamportsPerByteYear s.rent.exemptionThresholdBits ∧
    (∀ x : UInt64, (x.toNat < buffer.toNat ∨ buffer.toNat + 24 ≤ x.toNat) →
      t.mem x = s.mem x) := by
  obtain ⟨u, hGet, _, hRate, hThreshold, _, _, hFrame⟩ :=
    (sysGetRent_spec buffer s).2 hNonzero hStack hAlign
  unfold reserveFromSysvar at run
  rcases (bind_ok_iff _ _ _ _ _).mp run with ⟨rc, s1, hCall, hTail0⟩
  change sysGetRent buffer s = .ok rc s1 at hCall
  rw [hGet] at hCall
  cases hCall
  rcases (bind_ok_iff _ _ _ _ _).mp hTail0 with ⟨_, s2, hCheck, hTail1⟩
  obtain ⟨_, rfl⟩ := (require_ok_iff _ _ _ _ _).mp hCheck
  rcases (bind_ok_iff _ _ _ _ _).mp hTail1 with ⟨rate, s3, hLoadRate, hTail2⟩
  obtain ⟨hLoadedRate, rfl⟩ := (loadU64_ok_iff _ _ _ _ _).mp hLoadRate
  rcases (bind_ok_iff _ _ _ _ _).mp hTail2 with ⟨threshold, s4, hLoadThreshold, hTail3⟩
  obtain ⟨hLoadedThreshold, rfl⟩ := (loadU64_ok_iff _ _ _ _ _).mp hLoadThreshold
  have hRateEq : rate = s.rent.lamportsPerByteYear := by
    have hLoadedRate' : rate = s4.readU64 buffer := by simpa using hLoadedRate
    exact hLoadedRate'.trans hRate
  have hThresholdEq : threshold = s.rent.exemptionThresholdBits :=
    hLoadedThreshold.trans hThreshold
  obtain ⟨hSupported, hValue, rfl⟩ := reserveFromParams_exact hTail3
  rw [hRateEq, hThresholdEq] at hSupported hValue
  exact ⟨hSupported, hValue, hFrame⟩

/-- Refinement of the complete public internal adapter. Given valid available
stack space, every success is the exact current reserve, and every account-memory
byte remains unchanged. The model's rent syscall is the external runtime boundary. -/
theorem vaultReserve_exact {result : UInt64} {s t : SvmState}
    (hRoom : 24 < s.stackSp.toNat) (hStack : s.stackSp.toNat < ACC_MEM_LO.toNat)
    (hAlign : s.stackSp.toNat % 8 = 0)
    (run : vaultReserve s = .ok result t) :
    SupportedRent s.rent.lamportsPerByteYear s.rent.exemptionThresholdBits ∧
    result.toNat = effectiveReserve s.rent.lamportsPerByteYear s.rent.exemptionThresholdBits ∧
    (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → t.mem x = s.mem x) := by
  unfold vaultReserve vaultReserveAt at run
  rcases (bind_ok_iff _ _ _ _ _).mp run with ⟨buffer, u, hAlloc, hTail⟩
  rcases (bind_ok_iff _ _ _ _ _).mp hTail with ⟨raw, v, hRead, hPure⟩
  obtain ⟨rfl, rfl⟩ := (pure_ok_iff _ _ _ _).mp hPure
  obtain ⟨hBuffer, rfl⟩ := (stackAlloc_ok_iff _ _ _ _).mp hAlloc
  change buffer = s.stackSp - 24 at hBuffer
  subst buffer
  have hLe : (24 : UInt64) ≤ s.stackSp := UInt64.le_iff_toNat_le.mpr (by
    change 24 ≤ s.stackSp.toNat
    omega)
  have hNat : (s.stackSp - 24).toNat = s.stackSp.toNat - 24 :=
    UInt64.toNat_sub_of_le s.stackSp 24 hLe
  have hNonzero : s.stackSp - 24 ≠ 0 := by
    intro hZero
    have hZ := congrArg UInt64.toNat hZero
    rw [hNat] at hZ
    change s.stackSp.toNat - 24 = 0 at hZ
    omega
  have hLower : (s.stackSp - 24).toNat < ACC_MEM_LO.toNat := by omega
  have hAligned : (s.stackSp - 24).toNat % 8 = 0 := by omega
  obtain ⟨hSupported, hValue, hFrame⟩ :=
    reserveFromSysvar_exact hNonzero hLower hAligned hRead
  refine ⟨hSupported, ?_, ?_⟩
  · rw [retainedReserve_toNat, hValue]
    rfl
  · intro x hAccount
    exact hFrame x (Or.inr (by omega))

/-- The complete internally allocated adapter is executable for every supported
policy whenever its small stack allocation fits. -/
theorem vaultReserve_succeeds (s : SvmState)
    (hRoom : 24 < s.stackSp.toNat) (hStack : s.stackSp.toNat < ACC_MEM_LO.toNat)
    (hAlign : s.stackSp.toNat % 8 = 0)
    (supported : SupportedRent s.rent.lamportsPerByteYear s.rent.exemptionThresholdBits) :
    ∃ result t, vaultReserve s = .ok result t ∧
      result.toNat = effectiveReserve s.rent.lamportsPerByteYear s.rent.exemptionThresholdBits := by
  have hLe : (24 : UInt64) ≤ s.stackSp := UInt64.le_iff_toNat_le.mpr (by
    change 24 ≤ s.stackSp.toNat
    omega)
  have hNat : (s.stackSp - 24).toNat = s.stackSp.toNat - 24 :=
    UInt64.toNat_sub_of_le s.stackSp 24 hLe
  have hNonzero : s.stackSp - 24 ≠ 0 := by
    intro hZero
    have hZ := congrArg UInt64.toNat hZero
    rw [hNat] at hZ
    change s.stackSp.toNat - 24 = 0 at hZ
    omega
  have hLower : (s.stackSp - 24).toNat < ACC_MEM_LO.toNat := by omega
  have hAligned : (s.stackSp - 24).toNat % 8 = 0 := by omega
  obtain ⟨result, t, hRun, hValue⟩ := reserveFromSysvar_succeeds (s.stackSp - 24)
    { s with stackSp := s.stackSp - 24 } hNonzero hLower hAligned supported
  refine ⟨retainedReserve result, t, ?_, ?_⟩
  · simp [vaultReserve, vaultReserveAt, stackAlloc, rawStackAlloc, Bind.bind, SolanaM.bind, hRun,
      Pure.pure, SolanaM.pure]
  · rw [retainedReserve_toNat, hValue]
    rfl

theorem reserveFromParams_error_unchanged {rate threshold code : UInt64} {s t : SvmState}
    (run : reserveFromParams rate threshold s = .err code t) : t = s := by
  by_cases hOne : threshold = rentThresholdOne
  · subst threshold
    by_cases hRate : rate ≤ rentRateBoundOne
    · rw [reserveFromParams_one_succeeds rate s hRate] at run
      contradiction
    · simp [reserveFromParams, hRate, SolanaM.require, SolanaM.fail,
        Bind.bind, SolanaM.bind] at run
      exact run.2.symm
  · by_cases hTwo : threshold = rentThresholdTwo
    · subst threshold
      by_cases hRate : rate ≤ rentRateBoundTwo
      · rw [reserveFromParams_two_succeeds rate s hRate] at run
        contradiction
      · simp [reserveFromParams, hOne, hRate, SolanaM.require, SolanaM.fail,
          Bind.bind, SolanaM.bind] at run
        exact run.2.symm
    · rw [reserveFromParams_unsupported rate threshold s hOne hTwo] at run
      cases run
      rfl

/-- Failure of the arithmetic policy still preserves all bytes outside the
scratch buffer written by the real Rent syscall. -/
theorem reserveFromSysvar_error_frame {buffer code : UInt64} {s t : SvmState}
    (hNonzero : buffer ≠ 0) (hStack : buffer.toNat < ACC_MEM_LO.toNat)
    (hAlign : buffer.toNat % 8 = 0)
    (run : reserveFromSysvar buffer s = .err code t) :
    ∀ x : UInt64, (x.toNat < buffer.toNat ∨ buffer.toNat + 24 ≤ x.toNat) →
      t.mem x = s.mem x := by
  obtain ⟨u, hGet, _, hRate, hThreshold, _, _, hFrame⟩ :=
    (sysGetRent_spec buffer s).2 hNonzero hStack hAlign
  have hParams : reserveFromParams s.rent.lamportsPerByteYear
      s.rent.exemptionThresholdBits u = .err code t := by
    simpa [reserveFromSysvar, getRent, Bind.bind, SolanaM.bind, hGet,
      SolanaM.require, SolanaM.pure, loadU64, rawLoadU64, hRate, hThreshold] using run
  obtain rfl := reserveFromParams_error_unchanged hParams
  exact hFrame

/-- Both rejected rent policy and arithmetic failure preserve every account
byte. Scratch writes are confined below the account-memory boundary. -/
theorem vaultReserve_error_frame {code : UInt64} {s t : SvmState}
    (hRoom : 24 < s.stackSp.toNat) (hStack : s.stackSp.toNat < ACC_MEM_LO.toNat)
    (hAlign : s.stackSp.toNat % 8 = 0)
    (run : vaultReserve s = .err code t) :
    ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → t.mem x = s.mem x := by
  have hLe : (24 : UInt64) ≤ s.stackSp := UInt64.le_iff_toNat_le.mpr (by
    change 24 ≤ s.stackSp.toNat
    omega)
  have hNat : (s.stackSp - 24).toNat = s.stackSp.toNat - 24 :=
    UInt64.toNat_sub_of_le s.stackSp 24 hLe
  have hNonzero : s.stackSp - 24 ≠ 0 := by
    intro hZero
    have hZ := congrArg UInt64.toNat hZero
    rw [hNat] at hZ
    change s.stackSp.toNat - 24 = 0 at hZ
    omega
  have hLower : (s.stackSp - 24).toNat < ACC_MEM_LO.toNat := by omega
  have hAligned : (s.stackSp - 24).toNat % 8 = 0 := by omega
  have hRead : reserveFromSysvar (s.stackSp - 24)
      { s with stackSp := s.stackSp - 24 } = .err code t := by
    simp only [vaultReserve, vaultReserveAt, stackAlloc, rawStackAlloc, Bind.bind, SolanaM.bind,
      Pure.pure, SolanaM.pure] at run
    have hSize : ((24 + 7) &&& 18446744073709551608 : UInt64) = 24 := by decide
    rw [hSize] at run
    cases hResult : reserveFromSysvar (s.stackSp - 24)
        { s with stackSp := s.stackSp - 24 } with
    | ok value u =>
      simp only [hResult] at run
      contradiction
    | err error u =>
      simpa [hResult] using run
  have hFrame := reserveFromSysvar_error_frame hNonzero hLower hAligned hRead
  intro x hAccount
  exact hFrame x (Or.inr (by omega))



/-- The caller-owned adapter returns the exact effective reserve and writes only
its 24-byte scratch range; it performs no stack allocation. -/
theorem vaultReserveAt_exact {buffer result : UInt64} {s t : SvmState}
    (hNonzero : buffer ≠ 0) (hStack : buffer.toNat < ACC_MEM_LO.toNat)
    (hAlign : buffer.toNat % 8 = 0)
    (run : vaultReserveAt buffer s = .ok result t) :
    SupportedRent s.rent.lamportsPerByteYear s.rent.exemptionThresholdBits ∧
    result.toNat = effectiveReserve s.rent.lamportsPerByteYear s.rent.exemptionThresholdBits ∧
    (∀ x : UInt64, (x.toNat < buffer.toNat ∨ buffer.toNat + 24 ≤ x.toNat) →
      t.mem x = s.mem x) := by
  unfold vaultReserveAt at run
  obtain ⟨raw, u, read, tail⟩ := (bind_ok_iff ..).mp run
  obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp tail
  obtain ⟨supported, value, frame⟩ := reserveFromSysvar_exact hNonzero hStack hAlign read
  refine ⟨supported, ?_, frame⟩
  rw [retainedReserve_toNat, value]
  rfl

theorem vaultReserveAt_succeeds (buffer : Ptr) (s : SvmState)
    (hNonzero : buffer ≠ 0) (hStack : buffer.toNat < ACC_MEM_LO.toNat)
    (hAlign : buffer.toNat % 8 = 0)
    (supported : SupportedRent s.rent.lamportsPerByteYear s.rent.exemptionThresholdBits) :
    ∃ result t, vaultReserveAt buffer s = .ok result t ∧
      result.toNat = effectiveReserve s.rent.lamportsPerByteYear s.rent.exemptionThresholdBits := by
  obtain ⟨raw, t, run, value⟩ := reserveFromSysvar_succeeds buffer s hNonzero hStack hAlign supported
  refine ⟨retainedReserve raw, t, ?_, ?_⟩
  · simp [vaultReserveAt, Bind.bind, SolanaM.bind, run, Pure.pure, SolanaM.pure]
  · rw [retainedReserve_toNat, value]
    rfl

theorem vaultReserveAt_error_frame {buffer code : UInt64} {s t : SvmState}
    (hNonzero : buffer ≠ 0) (hStack : buffer.toNat < ACC_MEM_LO.toNat)
    (hAlign : buffer.toNat % 8 = 0)
    (run : vaultReserveAt buffer s = .err code t) :
    ∀ x : UInt64, (x.toNat < buffer.toNat ∨ buffer.toNat + 24 ≤ x.toNat) →
      t.mem x = s.mem x := by
  have read : reserveFromSysvar buffer s = .err code t := by
    simp only [vaultReserveAt, Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure] at run
    cases h : reserveFromSysvar buffer s with
    | ok value u => simp only [h] at run; contradiction
    | err error u => simpa [h] using run
  exact reserveFromSysvar_error_frame hNonzero hStack hAlign read

/-- Exact post-state of the real rent adapter. This exposes all unchanged
runtime metadata to callers, rather than assuming a metadata frame. -/
theorem reserveFromSysvar_state {buffer result : UInt64} {s t : SvmState}
    (hNonzero : buffer ≠ 0) (hStack : buffer.toNat < ACC_MEM_LO.toNat)
    (hAlign : buffer.toNat % 8 = 0)
    (run : reserveFromSysvar buffer s = .ok result t) :
    t = s.writeBytes buffer s.rent.toBytes := by
  obtain ⟨u, hGet, _, hRate, hThreshold, _, _, _⟩ :=
    (sysGetRent_spec buffer s).2 hNonzero hStack hAlign
  have direct : sysGetRent buffer s = .ok 0 (s.writeBytes buffer s.rent.toBytes) := by
    simp [sysGetRent, hNonzero, Nat.not_le.mpr hStack, hAlign]
  have uEq : u = s.writeBytes buffer s.rent.toBytes := by
    rw [direct] at hGet
    cases hGet
    rfl
  have params : reserveFromParams s.rent.lamportsPerByteYear s.rent.exemptionThresholdBits u =
      .ok result t := by
    simpa [reserveFromSysvar, getRent, Bind.bind, SolanaM.bind, hGet,
      SolanaM.require, SolanaM.pure, loadU64, rawLoadU64, hRate, hThreshold] using run
  exact (reserveFromParams_exact params).2.2.trans uEq

theorem vaultReserveAt_state {buffer result : UInt64} {s t : SvmState}
    (hNonzero : buffer ≠ 0) (hStack : buffer.toNat < ACC_MEM_LO.toNat)
    (hAlign : buffer.toNat % 8 = 0)
    (run : vaultReserveAt buffer s = .ok result t) :
    t = s.writeBytes buffer s.rent.toBytes := by
  unfold vaultReserveAt at run
  obtain ⟨raw, u, read, tail⟩ := (bind_ok_iff ..).mp run
  obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp tail
  exact reserveFromSysvar_state hNonzero hStack hAlign read

private theorem writeBytes_metadata (s : SvmState) (p : Ptr) (bytes : List UInt8) :
    (s.writeBytes p bytes).stackSp = s.stackSp ∧
    (s.writeBytes p bytes).cpiHandler = s.cpiHandler ∧
    (s.writeBytes p bytes).rent = s.rent := by
  induction bytes generalizing s p with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons byte rest ih => exact ih (s.writeU8 p byte) (p + 1)

theorem vaultReserveAt_metadata {buffer result : UInt64} {s t : SvmState}
    (hNonzero : buffer ≠ 0) (hStack : buffer.toNat < ACC_MEM_LO.toNat)
    (hAlign : buffer.toNat % 8 = 0)
    (run : vaultReserveAt buffer s = .ok result t) :
    t.stackSp = s.stackSp ∧ t.cpiHandler = s.cpiHandler ∧ t.rent = s.rent := by
  rw [vaultReserveAt_state hNonzero hStack hAlign run]
  exact writeBytes_metadata ..



theorem vaultReserve_wrapper_run (s : SvmState) :
    vaultReserve s = vaultReserveAt (s.stackSp - 24) {s with stackSp := s.stackSp - 24} := rfl

theorem vaultReserve_metadata {result : UInt64} {s t : SvmState}
    (hRoom : 24 < s.stackSp.toNat) (hStack : s.stackSp.toNat < ACC_MEM_LO.toNat)
    (hAlign : s.stackSp.toNat % 8 = 0)
    (run : vaultReserve s = .ok result t) :
    t.stackSp = s.stackSp - 24 ∧ t.cpiHandler = s.cpiHandler ∧ t.rent = s.rent := by
  have hLe : (24 : UInt64) ≤ s.stackSp := UInt64.le_iff_toNat_le.mpr (by
    change 24 ≤ s.stackSp.toNat
    omega)
  have hNat : (s.stackSp - 24).toNat = s.stackSp.toNat - 24 :=
    UInt64.toNat_sub_of_le s.stackSp 24 hLe
  have hNonzero : s.stackSp - 24 ≠ 0 := by
    intro zero
    have natZero := congrArg UInt64.toNat zero
    rw [hNat] at natZero
    change s.stackSp.toNat - 24 = 0 at natZero
    omega
  rw [vaultReserve_wrapper_run] at run
  exact vaultReserveAt_metadata hNonzero (by omega) (by omega) run

end VaultV1.Proofs
