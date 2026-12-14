import LeanSVM.Types

namespace VaultV1

/-- Versioned, fixed-size state. The 129 core bytes from the whitepaper are
three public keys, the destination, and the canonical bump. Metadata occupies
the remaining 15 bytes. No balance or mutable policy is stored in this data. -/
abbrev stateSize : UInt64 := 144
/-- Disjoint transient regions: Rent24, Squads160, initialization264. -/
abbrev workspaceSize : UInt64 := 448
abbrev squadsWorkspaceOff : UInt64 := 24
abbrev initWorkspaceOff : UInt64 := 184

abbrev magic : UInt64 := 0x003156544c554156
abbrev keyAOff : UInt64 := 8
abbrev keyBOff : UInt64 := 40
abbrev keyCOff : UInt64 := 72
abbrev ownerOff : UInt64 := 104
abbrev bumpOff : UInt64 := 136

end VaultV1
