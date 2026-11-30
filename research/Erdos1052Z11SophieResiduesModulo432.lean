import Erdos1052Z11SupportBinaryIndexLists
import Erdos1052Z11NestedSophieDivisibility

namespace OMA.Erdos1052Z11SophieResiduesModulo432

open OMA.Erdos1052Z11RefinedHalfIndexCatalogs
  (farBinaryHalfIndices7571 nearBinaryHalfIndices7851)
open OMA.Erdos1052Z11SupportIndexLists
  (farBinaryIndexList nearBinaryIndexList far_binary_index_list_eq near_binary_index_list_eq)
open OMA.Erdos1052Z11NestedSophieDivisibility (sophieMinus sophiePlus)

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 8500

private def residueCheck (s : ℕ) : Bool :=
  decide (2557 ≤ s ∧ sophieMinus s % 11 ^ 432 + 5 * 10 ^ 442 < 11 ^ 432 ∧
    sophiePlus s % 11 ^ 432 + 5 * 10 ^ 442 < 11 ^ 432)

private theorem far_residues_checked : farBinaryIndexList.all residueCheck = true := by
  decide +kernel

private theorem near_residues_checked : nearBinaryIndexList.all residueCheck = true := by
  decide +kernel

private theorem not_dvd_of_residue {F d : ℕ}
    (hGap : F % 11 ^ 432 + 5 * 10 ^ 442 < 11 ^ 432)
    (hdPos : 0 < d) (hdLe : d ≤ 5 * 10 ^ 442) :
    ¬ 11 ^ 432 ∣ F + d := by
  intro hd
  have hSum := (Nat.add_le_add_left hdLe (F % 11 ^ 432)).trans_lt hGap
  have hdMod : d % 11 ^ 432 = d :=
    Nat.mod_eq_of_lt ((Nat.le_add_left d (F % 11 ^ 432)).trans_lt hSum)
  have hZero := Nat.dvd_iff_mod_eq_zero.mp hd
  rw [Nat.add_mod, hdMod, Nat.mod_eq_of_lt hSum] at hZero
  exact (hdPos.trans_le (Nat.le_add_left d _)).ne' hZero

/-- Both Sophie factors in the two binary catalogs have residues too small
to reach a multiple of \(11^{432}\) with the allowed cofactors. -/
theorem sophie_residue_obstruction_of_refined_index {s : ℕ}
    (hs : s ∈ farBinaryHalfIndices7571 ∨ s ∈ nearBinaryHalfIndices7851) :
    2557 ≤ s ∧ ∀ d : ℕ, 0 < d → d ≤ 5 * 10 ^ 442 →
      (¬ 11 ^ 432 ∣ sophieMinus s + d) ∧ (¬ 11 ^ 432 ∣ sophiePlus s + d) := by
  have hRow : residueCheck s = true := by
    rcases hs with hsFar | hsNear
    · rw [← far_binary_index_list_eq, List.mem_toFinset] at hsFar
      exact List.all_eq_true.mp far_residues_checked s hsFar
    · rw [← near_binary_index_list_eq, List.mem_toFinset] at hsNear
      exact List.all_eq_true.mp near_residues_checked s hsNear
  obtain ⟨hsLo, hMinus, hPlus⟩ := of_decide_eq_true hRow
  exact ⟨hsLo, fun _d hdPos hdLe =>
    ⟨not_dvd_of_residue hMinus hdPos hdLe, not_dvd_of_residue hPlus hdPos hdLe⟩⟩

#print axioms sophie_residue_obstruction_of_refined_index

end OMA.Erdos1052Z11SophieResiduesModulo432
