import Erdos1052Z11SophieResiduesModulo432

namespace OMA.Erdos1052Z11HighSophieIndexChecks

open OMA.Erdos1052Z11RefinedHalfIndexCatalogs
  (farBinaryHalfIndices7571 nearBinaryHalfIndices7851)
open OMA.Erdos1052Z11SupportIndexLists
  (farBinaryIndexList nearBinaryIndexList far_binary_index_list_eq near_binary_index_list_eq)
open OMA.Erdos1052Z11NestedSophieDivisibility (sophieMinus sophiePlus)
open OMA.Erdos1052Z11SophieResiduesModulo432 (sophie_residue_obstruction_of_refined_index)

set_option maxRecDepth 12000
set_option maxHeartbeats 4500000
set_option exponentiation.threshold 8500

private def farHighCheck (s : ℕ) : Bool :=
  decide (3389 < s → 3533 ≤ s ∧
    sophieMinus s % 11 ^ 408 + 5 * 10 ^ 421 < 11 ^ 408 ∧
    sophiePlus s % 11 ^ 408 + 5 * 10 ^ 421 < 11 ^ 408)

private theorem far_high_checks : farBinaryIndexList.all farHighCheck = true := by
  decide +kernel

private theorem near_high_floor_checks :
    nearBinaryIndexList.all (fun s => decide (3533 < s → 3613 ≤ s)) = true := by
  decide +kernel

private theorem sophie_lower_bounds {s : ℕ} (hs : 3 ≤ s) :
    (2 : ℕ) ^ (s - 1) ≤ sophieMinus s ∧ 2 ^ (s - 1) ≤ sophiePlus s := by
  have hShift : (2 : ℕ) ^ ((s + 1) / 2) ≤ 2 ^ (s - 1) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hPower : (2 : ℕ) ^ s = 2 ^ (s - 1) * 2 := by
    conv_lhs => rw [show s = (s - 1) + 1 by omega, pow_succ]
  constructor
  · unfold sophieMinus
    omega
  · unfold sophiePlus
    rw [hPower]
    exact (Nat.le_mul_of_pos_right _ (by decide : 0 < 2)).trans
      ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))

private theorem not_dvd_of_mod_add_lt {M F d : ℕ} (hdPos : 0 < d)
    (hGap : F % M + d < M) : ¬ M ∣ F + d := by
  intro hd
  have hdMod : d % M = d := Nat.mod_eq_of_lt ((Nat.le_add_left d (F % M)).trans_lt hGap)
  have hZero := Nat.dvd_iff_mod_eq_zero.mp hd
  rw [Nat.add_mod, hdMod, Nat.mod_eq_of_lt hGap] at hZero
  exact (hdPos.trans_le (Nat.le_add_left d _)).ne' hZero

/-- The high far indices satisfy both size and residue tests with modulus \(11^{408}\). -/
theorem far_high_sophie_index_check {s : ℕ}
    (hs : s ∈ farBinaryHalfIndices7571) (hHi : 3389 < s) :
    10 * 11 ^ (408 - 1) * (10 ^ 194 * 10 ^ 421) < sophieMinus s ∧
    10 * 11 ^ (408 - 1) * (10 ^ 194 * 10 ^ 421) < sophiePlus s ∧
    ∀ d : ℕ, 0 < d → d ≤ 5 * 10 ^ 421 →
      (¬ 11 ^ 408 ∣ sophieMinus s + d) ∧ (¬ 11 ^ 408 ∣ sophiePlus s + d) := by
  rw [← far_binary_index_list_eq, List.mem_toFinset] at hs
  have hRow : 3389 < s → 3533 ≤ s ∧
      sophieMinus s % 11 ^ 408 + 5 * 10 ^ 421 < 11 ^ 408 ∧
      sophiePlus s % 11 ^ 408 + 5 * 10 ^ 421 < 11 ^ 408 :=
    of_decide_eq_true (List.all_eq_true.mp far_high_checks s hs)
  obtain ⟨hFloor, hMinus, hPlus⟩ := hRow hHi
  obtain ⟨hMinusLower, hPlusLower⟩ := sophie_lower_bounds (by omega : 3 ≤ s)
  have hMagnitude : 10 * 11 ^ (408 - 1) * (10 ^ 194 * 10 ^ 421) < (2 : ℕ) ^ (s - 1) :=
    (by decide +kernel : 10 * 11 ^ (408 - 1) * (10 ^ 194 * 10 ^ 421) < (2 : ℕ) ^ 3532).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega))
  exact ⟨hMagnitude.trans_le hMinusLower, hMagnitude.trans_le hPlusLower, fun _ hdPos hdLe =>
    ⟨not_dvd_of_mod_add_lt hdPos ((Nat.add_le_add_left hdLe _).trans_lt hMinus),
      not_dvd_of_mod_add_lt hdPos ((Nat.add_le_add_left hdLe _).trans_lt hPlus)⟩⟩

/-- The high near indices satisfy both size and residue tests with modulus \(11^{432}\). -/
theorem near_high_sophie_index_check {s : ℕ}
    (hs : s ∈ nearBinaryHalfIndices7851) (hHi : 3533 < s) :
    10 * 11 ^ (432 - 1) * (10 ^ 194 * 10 ^ 442) < sophieMinus s ∧
    10 * 11 ^ (432 - 1) * (10 ^ 194 * 10 ^ 442) < sophiePlus s ∧
    ∀ d : ℕ, 0 < d → d ≤ 5 * 10 ^ 442 →
      (¬ 11 ^ 432 ∣ sophieMinus s + d) ∧ (¬ 11 ^ 432 ∣ sophiePlus s + d) := by
  have hList : s ∈ nearBinaryIndexList :=
    List.mem_toFinset.mp (near_binary_index_list_eq.symm ▸ hs)
  have hCheck : 3533 < s → 3613 ≤ s :=
    of_decide_eq_true (List.all_eq_true.mp near_high_floor_checks s hList)
  have hFloor := hCheck hHi
  obtain ⟨hMinusLower, hPlusLower⟩ := sophie_lower_bounds (by omega : 3 ≤ s)
  have hMagnitude : 10 * 11 ^ (432 - 1) * (10 ^ 194 * 10 ^ 442) < (2 : ℕ) ^ (s - 1) :=
    (by decide +kernel : 10 * 11 ^ (432 - 1) * (10 ^ 194 * 10 ^ 442) < (2 : ℕ) ^ 3612).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega))
  exact ⟨hMagnitude.trans_le hMinusLower, hMagnitude.trans_le hPlusLower,
    (sophie_residue_obstruction_of_refined_index (Or.inr hs)).2⟩

#print axioms far_high_sophie_index_check
#print axioms near_high_sophie_index_check

end OMA.Erdos1052Z11HighSophieIndexChecks
