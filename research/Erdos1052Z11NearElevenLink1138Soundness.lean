import Erdos1052Z11NearElevenLink1138Kernel
import Batteries.Tactic.OpenPrivate
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring

namespace OMA.Erdos1052Z11NearElevenLink1138

open OMA.Erdos1052Z11NearFourPairLinkChecks (nearLinkFloor nearLinkCap nearLinkLowCap)

open private seed1138 powerTag coefficientCap checkCell checkCoefficients from Erdos1052Z11NearElevenLink1138Kernel

set_option exponentiation.threshold 1300 in
private theorem seed_eq : seed1138 = 1 + (11 : ℕ) ^ 1138 := by
  decide +kernel

private theorem pow_tag_of_exponent {a : ℕ} (ha : 1 ≤ a) (haHi : a ≤ 149) :
    powerTag ((2 : ℕ) ^ a % 569) = a := by
  have hCheck : (List.range' 1 149).all
      (fun k => decide (powerTag ((2 : ℕ) ^ k % 569) = k)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp hCheck a (List.mem_range'_1.mpr ⟨ha, by omega⟩))

private theorem checked_cell_of_mem {d inv bound : ℕ} {rows : List (ℕ × ℕ)} {row : ℕ × ℕ}
    (hSorted : rows.Pairwise (fun r s => r.1 ≤ s.1))
    (hCheck : checkCoefficients d inv bound rows = true)
    (hRow : row ∈ rows) (hFit : row.1 ≤ bound) :
    checkCell d inv row = true := by
  induction rows with
  | nil => simp at hRow
  | cons p rows ih =>
    obtain ⟨hHead, hTail⟩ := List.pairwise_cons.mp hSorted
    rcases List.mem_cons.mp hRow with rfl | hRow
    · rw [checkCoefficients, if_pos hFit] at hCheck
      exact (Bool.and_eq_true_iff.mp hCheck).1
    · rw [checkCoefficients, if_pos ((hHead row hRow).trans hFit)] at hCheck
      exact ih hTail (Bool.and_eq_true_iff.mp hCheck).2 hRow

private theorem product_mod_one_of_order {r c x : ℕ}
    (hxPos : 1 ≤ x) (hx : x + 1 = 2 * r * c) (hOrder : 4 * 569 ∣ x - 1) :
    r * c ≡ 1 [MOD 569] := by
  obtain ⟨k, hk⟩ := hOrder
  rw [show 4 * 569 * k = 2 * (569 * (2 * k)) by ring] at hk
  rw [Nat.mul_assoc] at hx
  have hEq : r * c = 1 + 569 * (2 * k) := by omega
  show (r * c) % 569 = 1 % 569
  rw [hEq, Nat.add_mul_mod_self_left]

/-- Checked coefficients and one checked odd part exclude divisibility by the
raw eleven seed for every exponent allowed by the size bound. -/
theorem near_eleven_check_not_dvd {d c ci a r x : ℕ} {rows : List (ℕ × ℕ)}
    (hCheck : nearElevenCheckOddPart rows d = true)
    (hSorted : rows.Pairwise (fun p q => p.1 ≤ q.1))
    (hMem : (c, ci) ∈ rows) (hCInv : (c * ci) % 569 = 1)
    (hdPos : 0 < d) (hcPos : 0 < c) (ha : 1 ≤ a)
    (hr : r + 1 = 2 ^ a * d) (hrLo : nearLinkFloor ≤ r)
    (hrHi : r + 1 ≤ nearLinkLowCap) (hx : x + 1 = 2 * r * c)
    (hxHi : x + 1 ≤ nearLinkCap) (hOrder : 4 * 569 ∣ x - 1) :
    ¬ x ∣ 1 + (11 : ℕ) ^ 1138 := by
  let inv := elevenInverse d
  have haHi : a ≤ 149 := by
    by_contra! hLarge
    have hPow : (2 : ℕ) ^ 150 ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) hLarge
    have hLe : (2 : ℕ) ^ a ≤ r + 1 := hr ▸ Nat.le_mul_of_pos_right _ hdPos
    exact (by decide +kernel : ¬ (2 : ℕ) ^ 150 ≤ nearLinkLowCap) (hPow.trans (hLe.trans hrHi))
  have hxPos : 1 ≤ x := by
    have hRC : 0 < r * c := Nat.mul_pos (by
      exact (by decide : 0 < nearLinkFloor).trans_le hrLo) hcPos
    rw [Nat.mul_assoc] at hx
    omega
  obtain ⟨hInvCheck, hCells⟩ := Bool.and_eq_true_iff.mp hCheck
  have hDInv : d * inv ≡ 1 [MOD 569] := of_decide_eq_true hInvCheck
  have hC : c * ci ≡ 1 [MOD 569] := hCInv
  have hOrder' := product_mod_one_of_order hxPos hx hOrder
  have hrMod : r ≡ ci [MOD 569] := calc
    r = r * 1 := (Nat.mul_one r).symm
    _ ≡ r * (c * ci) [MOD 569] := hC.symm.mul_left r
    _ = (r * c) * ci := (Nat.mul_assoc _ _ _).symm
    _ ≡ 1 * ci [MOD 569] := hOrder'.mul_right _
    _ = ci := Nat.one_mul _
  have hPowMod : (2 : ℕ) ^ a ≡ inv * (ci + 1) [MOD 569] := calc
    (2 : ℕ) ^ a = 2 ^ a * 1 := (Nat.mul_one _).symm
    _ ≡ 2 ^ a * (d * inv) [MOD 569] := hDInv.symm.mul_left _
    _ = (2 ^ a * d) * inv := (Nat.mul_assoc _ _ _).symm
    _ = (r + 1) * inv := by rw [← hr]
    _ ≡ (ci + 1) * inv [MOD 569] := (hrMod.add_right 1).mul_right inv
    _ = inv * (ci + 1) := Nat.mul_comm _ _
  have hTag : powerTag ((inv * (ci + 1)) % 569) = a := by
    rw [← show (2 : ℕ) ^ a % 569 = (inv * (ci + 1)) % 569 from hPowMod]
    exact pow_tag_of_exponent ha haHi
  have hdLo : 2 * d - 1 ≤ r := by
    have hPow : (2 : ℕ) ^ 1 ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) ha
    have hLe : 2 * d ≤ r + 1 := hr ▸ Nat.mul_le_mul_right d hPow
    omega
  have hcFit : c ≤ coefficientCap d := by
    apply (Nat.le_div_iff_mul_le (show 0 < 2 * max nearLinkFloor (2 * d - 1) by
      have hm : 0 < max nearLinkFloor (2 * d - 1) :=
        (by decide : 0 < nearLinkFloor).trans_le (le_max_left _ _)
      omega)).mpr
    rw [Nat.mul_comm c]
    exact (Nat.mul_le_mul_right c (Nat.mul_le_mul_left 2 (max_le hrLo hdLo))).trans (hx ▸ hxHi)
  have hCell := checked_cell_of_mem hSorted hCells hMem hcFit
  have hrEq : 2 ^ a * d - 1 = r := by omega
  have hxEq : 2 * r * c - 1 = x := by omega
  have hCellFit : nearLinkFloor ≤ r ∧ x < nearLinkCap := ⟨hrLo, Nat.lt_of_succ_le hxHi⟩
  change checkCell d inv (c, ci) = true at hCell
  have hRem : seed1138 % x ≠ 0 := by
    apply of_decide_eq_true
    simpa only [checkCell, Prod.fst, Prod.snd, hTag, if_neg (by omega : a ≠ 0), hrEq, hxEq,
      if_pos hCellFit] using hCell
  rw [seed_eq] at hRem
  exact fun hDvd => hRem (Nat.dvd_iff_mod_eq_zero.mp hDvd)

#print axioms near_eleven_check_not_dvd

end OMA.Erdos1052Z11NearElevenLink1138
