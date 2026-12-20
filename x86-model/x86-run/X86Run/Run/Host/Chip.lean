-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import X86.Chip.Claim

/-! The family that CPUID names, if the model knows it. A hypervisor may name another. -/
namespace X86

def CpuModel.chip (c : CpuModel) : Option Chip := c.vendor.chips.find? (·.includes c.modelLeaf.eax)

def CpuModel.evidence (c : CpuModel) : Evidence := c.chip.elim .manual .measured

/-- Selecting a family by CPUID preserves every result fixed for the vendor. -/
theorem CpuModel.evidence_knownResult (c : CpuModel) {f n xs y}
    (known : Evidence.manual.knownResult c.vendor f n xs = some y) :
    c.evidence.knownResult c.vendor f n xs = some y := by
  unfold evidence
  cases h : c.chip with
  | none => exact known
  | some chip =>
    have member : chip ∈ c.vendor.chips := List.mem_of_find?_eq_some h
    cases v : c.vendor with
    | amd => rw [v] at known; contradiction
    | intel =>
      rw [v] at member known
      have intel : chip.isIntel = true := List.contains_iff_mem.mpr member
      change IntelFunctions.all.knownResult f n xs = some y at known
      change chip.knownResult f n xs = some y
      unfold Chip.knownResult
      rw [Chip.functions, if_pos intel, known]
      rfl

end X86
