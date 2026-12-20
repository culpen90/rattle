-- SPDX-License-Identifier: Apache-2.0
import X86.Chip.Claim

/-! What a proof may use on an Intel processor without knowing its family. -/

open X86

theorem intel_sin {n : Nat} {cfg : Config n} (valid : cfg.Valid .manual) (i : Fin n)
    (intel : (cfg.cpu i).vendor = .intel) (inputs : List Nat) :
    (cfg.cpu i).result .sin 6 inputs = Bits.ofNat 6 (IntelFunctions.all.answer .sin inputs) ∧
    (cfg.cpu i).result .looseFunctions 1 [] = 0#1 := by
  constructor <;> apply valid.resultFixed <;> rw [intel] <;> rfl

theorem amd_open (f : ChipResult) (n : Nat) (xs : List Nat) :
    Evidence.manual.knownResult .amd f n xs = none := rfl

theorem rcp_open (xs : List Nat) : Evidence.manual.knownResult .intel .rcp 32 xs = none := rfl

-- Survey case 1421. Intel's FCOS needs step 1 and bit 5 for C1. The Zen fit needs neither.
theorem fcos_rounding :
    let xs := [0x37F, 0xC009DE3EC026AB3E8F4E]
    Evidence.manual.knownResult .intel .cos 6 xs = some 33#6 ∧
    (Evidence.measured .skylake).knownResult .intel .cos 6 xs = some 33#6 ∧
    (Evidence.measured .zen4).knownResult .amd .cos 6 xs = some 0#6 := by
  decide +kernel

-- Survey cases 29493 and 29269 use the same angle. FSINCOS changes the sine's rounding
-- step by one and takes C1 from the cosine.
theorem paired_sine :
    let xs := [0x37F, 0x401A9425CBB937DDB73C]
    Evidence.manual.knownResult .intel .sin 6 xs = some 0#6 ∧
    Evidence.manual.knownResult .intel .pairedSin 6 xs = some 1#6 ∧
    Evidence.manual.knownResult .intel .pairedCos 6 xs = some 32#6 := by
  decide +kernel
