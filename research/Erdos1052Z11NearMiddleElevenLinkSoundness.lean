import Erdos1052Z11NearMiddleElevenLinkData
import Erdos1052Z11NearFourPairLinkSoundness
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearMiddleElevenLinkChecks

open OMA.Erdos1052Z11NearFourPairLinkChecks (nearLinkFloor nearLinkCap nearLinkLowCap)
open private product_mod_one_of_order from Erdos1052Z11NearFourPairLinkSoundness

set_option maxRecDepth 18000
set_option maxHeartbeats 8500000
set_option exponentiation.threshold 2000

private theorem middle_row_607_seed : middleRow607.seed = 1 + (11 : ℕ) ^ (2 * middleRow607.index) := by
  decide +kernel

private theorem middle_row_647_seed : middleRow647.seed = 1 + (11 : ℕ) ^ (2 * middleRow647.index) := by
  decide +kernel

private theorem middle_power_tag_of_checked {row : MiddleSeedRow} {a : ℕ}
    (hCheck : (List.range' 1 149).all
      (fun k => decide (row.powerTag ((2 : ℕ) ^ k % row.index) = k)) = true)
    (ha : 1 ≤ a) (haHi : a ≤ 149) : row.powerTag ((2 : ℕ) ^ a % row.index) = a :=
  of_decide_eq_true (List.all_eq_true.mp hCheck a (List.mem_range'_1.mpr ⟨ha, by omega⟩))

private theorem checked_cells_of_mem {d inv607 inv647 bound : ℕ} {rows : List MiddleCoefficient}
    {row : MiddleCoefficient} (hSorted : rows.Pairwise (fun p q => p.value ≤ q.value))
    (hCheck : middleCheckCoefficients middleRow607 middleRow647 d inv607 inv647 bound rows = true)
    (hRow : row ∈ rows) (hFit : row.value ≤ bound) :
    middleCheckCell middleRow607 d inv607 row.value row.inverse607 = true ∧
      middleCheckCell middleRow647 d inv647 row.value row.inverse647 = true := by
  induction rows with
  | nil => simp at hRow
  | cons p rows ih =>
      obtain ⟨hHead, hTail⟩ := List.pairwise_cons.mp hSorted
      rcases List.mem_cons.mp hRow with rfl | hRow
      · rw [middleCheckCoefficients, if_pos hFit] at hCheck
        exact (Bool.and_eq_true_iff.mp hCheck).1 |> Bool.and_eq_true_iff.mp
      · rw [middleCheckCoefficients, if_pos ((hHead row hRow).trans hFit)] at hCheck
        exact ih hTail (Bool.and_eq_true_iff.mp hCheck).2 hRow

private theorem middle_not_dvd_of_cell {seedRow : MiddleSeedRow} {d inv c ci a r x : ℕ}
    (hSeed : seedRow.seed = 1 + (11 : ℕ) ^ (2 * seedRow.index))
    (hTag : seedRow.powerTag ((2 : ℕ) ^ a % seedRow.index) = a)
    (hCell : middleCheckCell seedRow d inv c ci = true)
    (hDInv : d * inv ≡ 1 [MOD seedRow.index]) (hCInv : c * ci ≡ 1 [MOD seedRow.index])
    (ha : 1 ≤ a) (hr : r + 1 = 2 ^ a * d) (hrLo : nearLinkFloor ≤ r)
    (hx : x + 1 = 2 * r * c) (hxPos : 1 ≤ x) (hxHi : x + 1 ≤ nearLinkCap)
    (hOrder : 4 * seedRow.index ∣ x - 1) : ¬ x ∣ 1 + (11 : ℕ) ^ (2 * seedRow.index) := by
  have hOrder' := product_mod_one_of_order hxPos hx hOrder
  have hrMod : r ≡ ci [MOD seedRow.index] := calc
    r = r * 1 := (Nat.mul_one r).symm
    _ ≡ r * (c * ci) [MOD seedRow.index] := hCInv.symm.mul_left r
    _ = (r * c) * ci := (Nat.mul_assoc _ _ _).symm
    _ ≡ 1 * ci [MOD seedRow.index] := hOrder'.mul_right _
    _ = ci := Nat.one_mul _
  have hPowMod : (2 : ℕ) ^ a ≡ inv * (ci + 1) [MOD seedRow.index] := calc
    (2 : ℕ) ^ a = 2 ^ a * 1 := (Nat.mul_one _).symm
    _ ≡ 2 ^ a * (d * inv) [MOD seedRow.index] := hDInv.symm.mul_left _
    _ = (2 ^ a * d) * inv := (Nat.mul_assoc _ _ _).symm
    _ = (r + 1) * inv := by rw [← hr]
    _ ≡ (ci + 1) * inv [MOD seedRow.index] := (hrMod.add_right 1).mul_right inv
    _ = inv * (ci + 1) := Nat.mul_comm _ _
  have hTag' : seedRow.powerTag ((inv * (ci + 1)) % seedRow.index) = a := by
    rw [← show (2 : ℕ) ^ a % seedRow.index = (inv * (ci + 1)) % seedRow.index from hPowMod]
    exact hTag
  have hrEq : 2 ^ a * d - 1 = r := by omega
  have hxEq : 2 * r * c - 1 = x := by omega
  have hFit : nearLinkFloor ≤ r ∧ x < nearLinkCap := ⟨hrLo, Nat.lt_of_succ_le hxHi⟩
  have hRem : seedRow.seed % x ≠ 0 := of_decide_eq_true (by
    simpa only [middleCheckCell, hTag', if_neg (by omega : a ≠ 0), hrEq, hxEq, if_pos hFit] using hCell)
  rw [hSeed] at hRem
  exact fun hDvd => hRem (Nat.dvd_iff_mod_eq_zero.mp hDvd)

/-- One checked predecessor part excludes each seed for every covered destination coefficient. -/
theorem near_middle_check_not_dvd {b t d c a r x : ℕ} {row : MiddleCoefficient}
    (ht : t = 607 ∨ t = 647) (hCheck : middleCheck b d = true)
    (hSorted : (middleCoefficients b).Pairwise (fun p q => p.value ≤ q.value))
    (hMem : row ∈ middleCoefficients b) (hValue : row.value = c)
    (hInv607 : (c * row.inverse607) % 607 = 1) (hInv647 : (c * row.inverse647) % 647 = 1)
    (hdPos : 0 < d) (hcPos : 0 < c) (ha : 1 ≤ a)
    (hr : r + 1 = 2 ^ a * d) (hrLo : nearLinkFloor ≤ r) (hrHi : r + 1 ≤ nearLinkLowCap)
    (hx : x + 1 = 2 * r * c) (hxHi : x + 1 ≤ nearLinkCap) (hOrder : 4 * t ∣ x - 1) :
    ¬ x ∣ 1 + (11 : ℕ) ^ (2 * t) := by
  let inv607 := middleRow607.inverse d
  let inv647 := middleRow647.inverse d
  have haHi : a ≤ 149 := by
    by_contra! hLarge
    have hPow : (2 : ℕ) ^ 150 ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) hLarge
    have hLe : (2 : ℕ) ^ a ≤ r + 1 := hr ▸ Nat.le_mul_of_pos_right _ hdPos
    exact (by decide +kernel : ¬ (2 : ℕ) ^ 150 ≤ nearLinkLowCap) (hPow.trans (hLe.trans hrHi))
  have hxPos : 1 ≤ x := by
    have hRC : 0 < r * c := Nat.mul_pos ((by decide : 0 < nearLinkFloor).trans_le hrLo) hcPos
    rw [Nat.mul_assoc] at hx
    omega
  have hdLo : 2 * d - 1 ≤ r := by
    have hPow : (2 : ℕ) ^ 1 ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) ha
    have hLe : 2 * d ≤ r + 1 := hr ▸ Nat.mul_le_mul_right d hPow
    omega
  have hcFit : c ≤ middleCoefficientCap d := by
    apply (Nat.le_div_iff_mul_le (show 0 < 2 * max nearLinkFloor (2 * d - 1) by
      have hm : 0 < max nearLinkFloor (2 * d - 1) := (by decide : 0 < nearLinkFloor).trans_le (le_max_left _ _)
      omega)).mpr
    rw [Nat.mul_comm c]
    exact (Nat.mul_le_mul_right c (Nat.mul_le_mul_left 2 (max_le hrLo hdLo))).trans (hx ▸ hxHi)
  change (decide ((d * inv607) % 607 = 1) && decide ((d * inv647) % 647 = 1) &&
    middleCheckCoefficients middleRow607 middleRow647 d inv607 inv647 (middleCoefficientCap d)
      (middleCoefficients b)) = true at hCheck
  obtain ⟨hDInverses, hCells⟩ := Bool.and_eq_true_iff.mp hCheck
  obtain ⟨hD607, hD647⟩ := Bool.and_eq_true_iff.mp hDInverses
  have hRow := checked_cells_of_mem hSorted hCells hMem (hValue.symm ▸ hcFit)
  rw [hValue] at hRow
  rcases ht with rfl | rfl
  · exact middle_not_dvd_of_cell middle_row_607_seed
      (middle_power_tag_of_checked (by decide +kernel) ha haHi) hRow.1
      (of_decide_eq_true hD607) hInv607 ha hr hrLo hx hxPos hxHi hOrder
  · exact middle_not_dvd_of_cell middle_row_647_seed
      (middle_power_tag_of_checked (by decide +kernel) ha haHi) hRow.2
      (of_decide_eq_true hD647) hInv647 ha hr hrLo hx hxPos hxHi hOrder

#print axioms near_middle_check_not_dvd

end OMA.Erdos1052Z11NearMiddleElevenLinkChecks
