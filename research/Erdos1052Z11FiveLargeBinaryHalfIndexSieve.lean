import Erdos1052Z11FarBinaryHalfIndexExtraSieve
import Erdos1052Z11FiveLargeBinaryHalfIndexSieveRows1
import Erdos1052Z11FiveLargeBinaryHalfIndexSieveRows2
import Erdos1052Z11FiveLargeBinaryHalfIndexSieveRows3
import Erdos1052Z11FiveLargeBinaryHalfIndexSieveRows4
import Erdos1052Z11FiveLargeBinaryHalfIndexSieveRows5
import Erdos1052Z11FiveLargeBinaryHalfIndexSieveRows6

namespace OMA.Erdos1052Z11FiveLargeBinaryHalfIndexSieve

open OMA.Erdos1052Z11FarBinaryHalfIndexExtraSieve
  (furtherBinarySurvivors far_sixteen_binary_half_index_further_survivors)

set_option maxRecDepth 16000

private def legacyWitnesses : List (ℕ × ℕ) :=
  [(2693, 6185527958513), (2797, 3448145054608756273)]

/-- Binary half-indices remaining below 9751 after the divisor sieve. -/
def binarySurvivors9751 : Finset ℕ :=
  (furtherBinarySurvivors \ (legacyWitnesses.map Prod.fst).toFinset) ∪ extensionSurvivors.toFinset

/-- The same sieve restricted to the tighter window for a close profile. -/
def nearBinarySurvivors8063 : Finset ℕ :=
  binarySurvivors9751.filter (fun s => s < 8063)

/-- The finite uniform and close catalogs have 122 and 89 entries, respectively. -/
theorem binary_survivor_counts :
    binarySurvivors9751.card = 122 ∧ nearBinarySurvivors8063.card = 89 := by
  decide +kernel

private theorem legacy_witnesses_checked : legacyWitnesses.all witnessCheck = true := by
  decide +kernel

private theorem checked_window {chunk : ℕ} (hChunk : chunk < 42) :
    ∃ rows, binarySliceCheck (4425 + 128 * chunk) rows = true := by
  interval_cases chunk
  exacts [
    binary_slice_0_checked, binary_slice_1_checked, binary_slice_2_checked, binary_slice_3_checked,
    binary_slice_4_checked, binary_slice_5_checked, binary_slice_6_checked, binary_slice_7_checked,
    binary_slice_8_checked, binary_slice_9_checked, binary_slice_10_checked, binary_slice_11_checked,
    binary_slice_12_checked, binary_slice_13_checked, binary_slice_14_checked, binary_slice_15_checked,
    binary_slice_16_checked, binary_slice_17_checked, binary_slice_18_checked, binary_slice_19_checked,
    binary_slice_20_checked, binary_slice_21_checked, binary_slice_22_checked, binary_slice_23_checked,
    binary_slice_24_checked, binary_slice_25_checked, binary_slice_26_checked, binary_slice_27_checked,
    binary_slice_28_checked, binary_slice_29_checked, binary_slice_30_checked, binary_slice_31_checked,
    binary_slice_32_checked, binary_slice_33_checked, binary_slice_34_checked, binary_slice_35_checked,
    binary_slice_36_checked, binary_slice_37_checked, binary_slice_38_checked, binary_slice_39_checked,
    binary_slice_40_checked, binary_slice_41_checked]

private theorem extension_cases {s : ℕ} (hp : s.Prime) (hLo : 4425 ≤ s) (hHi : s < 9751) :
    s ∈ extensionSurvivors ∨ ∃ d : ℕ, 1 < d ∧ d < 10 ^ 19 ∧ d ∣ (2 ^ (2 * s) + 1) / 5 := by
  let chunk := (s - 4425) / 128
  have hChunk : chunk < 42 := by dsimp only [chunk]; omega
  have hChunkLo : 4425 + 128 * chunk ≤ s := by dsimp only [chunk]; omega
  have hChunkHi : s < 4425 + 128 * chunk + 128 := by dsimp only [chunk]; omega
  exact binary_slice_cases_of_checked (checked_window hChunk) (by omega) hp
    hChunkLo hChunkHi hHi (by omega)

/-- Outside the finite surviving set, the normalized binary seed has a
nontrivial divisor below the minimum possible exterior prime. -/
theorem binary_half_index_survives_or_has_small_divisor {s : ℕ}
    (hp : s.Prime) (hLo : 2503 ≤ s) (hHi : s < 9751) :
    s ∈ binarySurvivors9751 ∨ ∃ d : ℕ, 1 < d ∧ d < 10 ^ 19 ∧ d ∣ (2 ^ (2 * s) + 1) / 5 := by
  by_cases hLegacy : s < 4425
  · rcases far_sixteen_binary_half_index_further_survivors hp hLo hLegacy with hKeep | hDvd
    · by_cases hNew : s ∈ (legacyWitnesses.map Prod.fst).toFinset
      · exact Or.inr (small_divisor_of_mem_witnesses legacy_witnesses_checked
          (List.mem_toFinset.mp hNew))
      · exact Or.inl (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hKeep, hNew⟩))
    · exact Or.inr hDvd
  · rcases extension_cases hp (Nat.le_of_not_gt hLegacy) hHi with hKeep | hDvd
    · exact Or.inl (Finset.mem_union_right _ (List.mem_toFinset.mpr hKeep))
    · exact Or.inr hDvd

#print axioms binary_survivor_counts
#print axioms binary_half_index_survives_or_has_small_divisor

end OMA.Erdos1052Z11FiveLargeBinaryHalfIndexSieve
