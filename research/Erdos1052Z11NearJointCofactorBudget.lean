import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.Ring
import Erdos1052Z11NearSophieCofactorGrid

namespace OMA.Erdos1052Z11NearJointCofactorBudget

open OMA.Erdos1052Z11NearSophieCofactorGrid (sophie_factors_add_not_dvd_eleven_grid_853)

set_option exponentiation.threshold 853

private theorem binary_seed_weight_cofactor_bound_853 {F p d c : ℕ}
    (hd : 0 < d) (hdHi : d ≤ 10 ^ 853) (hcHi : c ≤ 5)
    (hEq : F = p * (c * d))
    (hGrid : ∀ j, 1 ≤ j → j ≤ 104 → c * d ≤ 5 * 11 ^ (8 * (j - 1)) →
      ¬ 11 ^ (8 * j) ∣ F + c * d) :
    ∃ g, 11 ^ g ≤ d ∧ padicValNat 11 (p + 1) ≤ g + 15 := by
  let v := padicValNat 11 (p + 1)
  have hDiv {j : ℕ} (hj : 8 * j ≤ v) : (11 : ℕ) ^ (8 * j) ∣ F + c * d := by
    have hSucc :=
      (padicValNat_dvd_iff_le_of_ne_one (by decide : 11 ≠ 1) (Nat.succ_ne_zero p)).2 hj
    have hFactor : (p + 1) * (c * d) = F + c * d := by
      rw [hEq, Nat.add_mul, Nat.one_mul]
    exact hFactor ▸ dvd_mul_of_dvd_left hSucc (c * d)
  have hvHi : v < 832 := by
    by_contra! hv
    have hCut : d ≤ (11 : ℕ) ^ (8 * (104 - 1)) := hdHi.trans (by decide +kernel)
    exact hGrid 104 (by decide) (by decide) (Nat.mul_le_mul hcHi hCut) (hDiv (j := 104) hv)
  by_cases hvSmall : v < 8
  · refine ⟨0, ?_, ?_⟩
    · change 1 ≤ d
      exact hd
    · change v ≤ 0 + 15
      omega
  let j := v / 8
  let g := 8 * (j - 1)
  have hjLo : 1 ≤ j := by dsimp only [j]; omega
  have hjHi : j ≤ 104 := by dsimp only [j]; omega
  have hjWeight : 8 * j ≤ v := by dsimp only [j]; omega
  have hdLo : (11 : ℕ) ^ g ≤ d := by
    by_contra! hdSmall
    exact hGrid j hjLo hjHi (Nat.mul_le_mul hcHi hdSmall.le) (hDiv hjWeight)
  refine ⟨g, hdLo, ?_⟩
  change v ≤ g + 15
  dsimp only [g, j]
  omega

private theorem eleven_seed_weight_cofactor_bound_853 {e p d : ℕ}
    (he : 838 ≤ e) (hdPos : 0 < d) (hd : d ≤ 10 ^ 853)
    (hEq : 1 + 11 ^ e = 122 * p * d) :
    ∃ g, 11 ^ g ≤ d ∧ padicValNat 11 (p + 1) ≤ g + 3 := by
  let v := padicValNat 11 (p + 1)
  have hSum : (122 * d) * (p + 1) = 11 ^ e + (122 * d + 1) := by
    calc
      _ = 122 * p * d + 122 * d := by ring
      _ = _ := by rw [← hEq]; ac_rfl
  have hResidue (k : ℕ) (hkE : k ≤ e) (hkV : k ≤ v) : (11 : ℕ) ^ k ∣ 122 * d + 1 := by
    have hPower : (11 : ℕ) ^ k ∣ 11 ^ e := Nat.pow_dvd_pow _ hkE
    have hDvd : (11 : ℕ) ^ k ∣ p + 1 :=
      (Nat.pow_dvd_pow 11 hkV).trans pow_padicValNat_dvd
    apply (Nat.dvd_add_right hPower).mp
    rw [← hSum]
    exact dvd_mul_of_dvd_right hDvd (122 * d)
  have hvLt : v < e := by
    by_contra! heV
    have hSmall : 122 * d + 1 < (11 : ℕ) ^ e :=
      ((Nat.succ_le_succ (Nat.mul_le_mul_left 122 hd)).trans_lt
        (by decide +kernel : 122 * 10 ^ 853 + 1 < (11 : ℕ) ^ 838)).trans_le
        (Nat.pow_le_pow_right (by decide) he)
    exact hSmall.not_ge (Nat.le_of_dvd (Nat.succ_pos _) (hResidue e le_rfl heV))
  have hBound : (11 : ℕ) ^ v ≤ 11 ^ 3 * d := calc
    _ ≤ 122 * d + 1 := Nat.le_of_dvd (Nat.succ_pos _) (hResidue v hvLt.le le_rfl)
    _ ≤ 11 ^ 3 * d := by
      rw [show (11 : ℕ) ^ 3 = 1331 by decide]
      omega
  refine ⟨v - 3, ?_, show v ≤ v - 3 + 3 by omega⟩
  by_cases hv : v ≤ 3
  · rw [Nat.sub_eq_zero_of_le hv, pow_zero]
    exact hdPos
  · apply (Nat.mul_le_mul_left_iff (by decide : 0 < (11 : ℕ) ^ 3)).mp
    rw [← pow_add, show 3 + (v - 3) = v by omega]
    exact hBound

private theorem near_three_seed_successor_weight_le_852_of_grid
    {s e u v y da dg dy j k : ℕ}
    (he : 838 ≤ e) (hda : 0 < da) (hdg : 0 < dg) (hdy : 0 < dy)
    (hProduct : da * dg * dy ≤ 10 ^ 853)
    (hjPos : 0 < j) (hjCap : j ≤ 5) (hkPos : 0 < k) (hkCap : k ≤ 5)
    (hu : 2 ^ s + 1 - 2 ^ ((s + 1) / 2) = u * (j * da))
    (hv : 2 ^ s + 1 + 2 ^ ((s + 1) / 2) = v * (k * dg))
    (hy : 1 + 11 ^ e = 122 * y * dy)
    (hGrid : ∀ l c : ℕ, 1 ≤ l → l ≤ 104 → 0 < c → c ≤ 5 * 11 ^ (8 * (l - 1)) →
      (¬ 11 ^ (8 * l) ∣ (2 ^ s + 1 - 2 ^ ((s + 1) / 2)) + c) ∧
      (¬ 11 ^ (8 * l) ∣ (2 ^ s + 1 + 2 ^ ((s + 1) / 2)) + c)) :
    padicValNat 11 (u + 1) + padicValNat 11 (v + 1) + padicValNat 11 (y + 1) ≤ 852 := by
  have hPairCap := (Nat.le_mul_of_pos_right (da * dg) hdy).trans hProduct
  have hdaCap := (Nat.le_mul_of_pos_right da hdg).trans hPairCap
  have hdgCap := (Nat.le_mul_of_pos_left dg hda).trans hPairCap
  have hdyCap := (Nat.le_mul_of_pos_left dy (Nat.mul_pos hda hdg)).trans hProduct
  obtain ⟨a, ha, huWeight⟩ := binary_seed_weight_cofactor_bound_853 hda hdaCap hjCap hu
    (fun l hlLo hlHi hcCap => (hGrid l (j * da) hlLo hlHi (Nat.mul_pos hjPos hda) hcCap).1)
  obtain ⟨g, hg, hvWeight⟩ := binary_seed_weight_cofactor_bound_853 hdg hdgCap hkCap hv
    (fun l hlLo hlHi hcCap => (hGrid l (k * dg) hlLo hlHi (Nat.mul_pos hkPos hdg) hcCap).2)
  obtain ⟨b, hb, hyWeight⟩ := eleven_seed_weight_cofactor_bound_853 he hdy hdyCap hy
  have hPower : (11 : ℕ) ^ (a + g + b) ≤ 10 ^ 853 := by
    rw [pow_add (11 : ℕ) (a + g) b, pow_add (11 : ℕ) a g]
    exact (Nat.mul_le_mul (Nat.mul_le_mul ha hg) hb).trans hProduct
  have hExp : a + g + b ≤ 819 := by
    have hSmall := hPower.trans_lt (by decide +kernel : (10 : ℕ) ^ 853 < 11 ^ 820)
    exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide)).mp hSmall)
  omega

/-- The cofactor product and the Sophie Germain residue certificates bound the
total eleven-adic successor valuation of the three seed representatives. -/
theorem near_three_seed_successor_weight_le_852 {s e u v y da dg dy j k : ℕ}
    (hsLo : 2850 ≤ s) (hsHi : s < 7195) (hsOdd : Odd s)
    (he : 838 ≤ e) (hda : 0 < da) (hdg : 0 < dg) (hdy : 0 < dy)
    (hProduct : da * dg * dy ≤ 10 ^ 853)
    (hjPos : 0 < j) (hjCap : j ≤ 5) (hkPos : 0 < k) (hkCap : k ≤ 5)
    (hu : 2 ^ s + 1 - 2 ^ ((s + 1) / 2) = u * (j * da))
    (hv : 2 ^ s + 1 + 2 ^ ((s + 1) / 2) = v * (k * dg))
    (hy : 1 + 11 ^ e = 122 * y * dy) :
    padicValNat 11 (u + 1) + padicValNat 11 (v + 1) + padicValNat 11 (y + 1) ≤ 852 :=
  near_three_seed_successor_weight_le_852_of_grid he hda hdg hdy hProduct hjPos hjCap hkPos hkCap
    hu hv hy fun _ _ hlLo hlHi hcPos hcCap =>
      sophie_factors_add_not_dvd_eleven_grid_853 hsLo hsHi hsOdd hlLo hlHi hcPos hcCap

end OMA.Erdos1052Z11NearJointCofactorBudget
