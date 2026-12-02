import Mathlib.Data.Nat.ModEq
import Mathlib.NumberTheory.Padics.PadicVal.Basic

namespace OMA.Erdos1052Z11NineTwoNonseedValuationMinima

set_option Elab.async false
set_option exponentiation.threshold 10000

private theorem dvd_product_sub_one {d r s : ℕ} (hr : d ∣ r + 1) (hs : d ∣ s + 1) :
    d ∣ r * s - 1 := by
  have h := Nat.dvd_sub (hr.mul_right s) hs
  rwa [Nat.add_mul, Nat.one_mul, Nat.add_comm (r * s) s, Nat.add_sub_add_left] at h

private theorem common_successor_power_dvd {p k r s : ℕ}
    (hk : k ≤ min (padicValNat p (r + 1)) (padicValNat p (s + 1))) :
    p ^ k ∣ r * s - 1 :=
  dvd_product_sub_one
    ((pow_dvd_pow p (hk.trans (min_le_left _ _))).trans pow_padicValNat_dvd)
    ((pow_dvd_pow p (hk.trans (min_le_right _ _))).trans pow_padicValNat_dvd)

private theorem correction_pos {A : ℕ} (hA : 0 < A) : 123 < 244 * A :=
  (by decide : 123 < 244 * (1 : ℕ)).trans_le (Nat.mul_le_mul_left 244 (Nat.succ_le_of_lt hA))

private theorem raw_power_split {X r s A : ℕ} (hr : 0 < r) (hs : 0 < s) (hA : 0 < A)
    (hRaw : 244 * A * r * s = X + 123) :
    X = (244 * A - 123) + 244 * A * (r * s - 1) := by
  have hRS : 1 ≤ r * s := Nat.succ_le_of_lt (Nat.mul_pos hr hs)
  have hEq : X + 123 = ((244 * A - 123) + 244 * A * (r * s - 1)) + 123 := calc
    _ = 244 * A * r * s := hRaw.symm
    _ = 244 * A * (r * s) := Nat.mul_assoc _ _ _
    _ = 244 * A * (r * s - 1 + 1) := by rw [Nat.sub_add_cancel hRS]
    _ = 244 * A * (r * s - 1) + ((244 * A - 123) + 123) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.sub_add_cancel (correction_pos hA).le]
    _ = _ := by
      rw [← Nat.add_assoc (244 * A * (r * s - 1)) (244 * A - 123) 123,
        Nat.add_comm (244 * A * (r * s - 1)) (244 * A - 123)]
  exact Nat.add_right_cancel hEq

private theorem binary_min_le_of_residue {X r s A cap bound : ℕ}
    (hr : 0 < r) (hs : 0 < s) (hA : 0 < A) (hACap : A ≤ cap)
    (hRaw : 244 * A * r * s = X + 123)
    (hResidue : 244 * cap - 123 < X % 2 ^ (bound + 3)) :
    min (padicValNat 2 (r + 1)) (padicValNat 2 (s + 1)) ≤ bound := by
  by_contra! hMin
  have hProduct : (2 : ℕ) ^ (bound + 1) ∣ r * s - 1 := common_successor_power_dvd hMin
  have hFour : (2 : ℕ) ^ 2 ∣ 244 * A := (by decide : (2 : ℕ) ^ 2 ∣ 244).mul_right A
  have hDiv := mul_dvd_mul hFour hProduct
  rw [← pow_add, show 2 + (bound + 1) = bound + 3 by omega] at hDiv
  have hMod : X % 2 ^ (bound + 3) = (244 * A - 123) % 2 ^ (bound + 3) := by
    rw [raw_power_split hr hs hA hRaw, Nat.add_comm (244 * A - 123), ← Nat.mod_add_mod,
      Nat.mod_eq_zero_of_dvd hDiv, Nat.zero_add]
  have hCap := Nat.sub_le_sub_right (Nat.mul_le_mul_left 244 hACap) 123
  exact hResidue.not_ge (hMod.trans_le ((Nat.mod_le _ _).trans hCap))

private theorem eleven_min_le_of_bound {e r s A cap bound : ℕ}
    (hr : 0 < r) (hs : 0 < s) (hA : 0 < A) (hACap : A ≤ cap)
    (hRaw : 244 * A * r * s = 11 ^ e + 123) (he : bound + 1 ≤ e)
    (hCut : 244 * cap < 11 ^ (bound + 1)) :
    min (padicValNat 11 (r + 1)) (padicValNat 11 (s + 1)) ≤ bound := by
  by_contra! hMin
  have hProduct : (11 : ℕ) ^ (bound + 1) ∣ r * s - 1 := common_successor_power_dvd hMin
  have hDivPow : (11 : ℕ) ^ (bound + 1) ∣ 11 ^ e := pow_dvd_pow 11 he
  have hDiv := hProduct.mul_left (244 * A)
  have hDivCorrection : (11 : ℕ) ^ (bound + 1) ∣ 244 * A - 123 := by
    apply (Nat.dvd_add_iff_left hDiv).mpr
    rw [← raw_power_split hr hs hA hRaw]
    exact hDivPow
  have hLower := Nat.le_of_dvd (Nat.sub_pos_of_lt (correction_pos hA)) hDivCorrection
  exact (hLower.trans ((Nat.sub_le _ _).trans (Nat.mul_le_mul_left 244 hACap))).not_gt hCut

/-- The two successors cannot both have binary valuation above 1712. -/
theorem two_direct_nonseeds_binary_min_le_1712 {e r s A : ℕ}
    (hr : 0 < r) (hs : 0 < s) (hA : 0 < A) (hACap : A ≤ 10 ^ 508)
    (hRaw : 244 * A * r * s = 11 ^ e + 123)
    (hResidue : 244 * 10 ^ 508 - 123 < (11 : ℕ) ^ e % 2 ^ 1715) :
    min (padicValNat 2 (r + 1)) (padicValNat 2 (s + 1)) ≤ 1712 :=
  binary_min_le_of_residue (X := 11 ^ e) (cap := 10 ^ 508) (bound := 1712)
    hr hs hA hACap hRaw hResidue

/-- The two successors cannot both have eleven-adic valuation above 490. -/
theorem two_direct_nonseeds_eleven_min_le_490 {e r s A : ℕ}
    (hr : 0 < r) (hs : 0 < s) (hA : 0 < A) (hACap : A ≤ 10 ^ 508)
    (hRaw : 244 * A * r * s = 11 ^ e + 123) (he : 491 ≤ e) :
    min (padicValNat 11 (r + 1)) (padicValNat 11 (s + 1)) ≤ 490 :=
  eleven_min_le_of_bound (cap := 10 ^ 508) (bound := 490) hr hs hA hACap hRaw he
    (by decide +kernel)

#print axioms two_direct_nonseeds_binary_min_le_1712
#print axioms two_direct_nonseeds_eleven_min_le_490

end OMA.Erdos1052Z11NineTwoNonseedValuationMinima
