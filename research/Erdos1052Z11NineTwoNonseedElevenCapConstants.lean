import Mathlib.Data.Nat.Basic

namespace OMA.Erdos1052Z11NineTwoNonseedElevenCapConstants

set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option exponentiation.threshold 500000

private theorem lower_cut_checked :
    4 * ((11 : ℕ) ^ 1118 + 123) < 244 * 2 ^ 3868 := by
  decide +kernel

/-- Two supplied nonseeds of this total weight require the stated eleven exponent. -/
theorem two_direct_nonseeds_eleven_ge_1122 {e r s a b A : ℕ}
    (hr : 0 < r) (hs : 0 < s) (hA : 0 < A) (he4 : e % 4 = 2)
    (hW : 3868 ≤ a + b) (hR : (2 : ℕ) ^ a ≤ r + 1) (hS : (2 : ℕ) ^ b ≤ s + 1)
    (hRaw : 244 * A * r * s = 11 ^ e + 123) :
    1122 ≤ e := by
  have hRa : (2 : ℕ) ^ a ≤ 2 * r := Nat.le_trans hR (by omega)
  have hSb : (2 : ℕ) ^ b ≤ 2 * s := Nat.le_trans hS (by omega)
  have hProduct : (2 : ℕ) ^ 3868 ≤ 4 * (r * s) := calc
    _ ≤ 2 ^ (a + b) := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hW
    _ = 2 ^ a * 2 ^ b := Nat.pow_add 2 a b
    _ ≤ (2 * r) * (2 * s) := Nat.mul_le_mul hRa hSb
    _ = 4 * (r * s) := by
      change (2 * r) * (2 * s) = (2 * 2) * (r * s)
      ac_rfl
  have hAR : r ≤ A * r := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right r (show 1 ≤ A from hA)
  have hARs : r * s ≤ A * r * s := Nat.mul_le_mul_right s hAR
  have hRawGrouped : 244 * (A * r * s) = 11 ^ e + 123 := by
    rw [← hRaw]
    ac_rfl
  have hMass : 244 * (2 : ℕ) ^ 3868 ≤ 4 * (11 ^ e + 123) := calc
    _ ≤ 244 * (4 * (r * s)) := Nat.mul_le_mul_left 244 hProduct
    _ = 4 * (244 * (r * s)) := by ac_rfl
    _ ≤ 4 * (244 * (A * r * s)) := Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left 244 hARs)
    _ = _ := by rw [hRawGrouped]
  by_cases hSmall : 1122 ≤ e
  · exact hSmall
  · exfalso
    have heSmall : e ≤ 1118 := by omega
    have hPow : (11 : ℕ) ^ e ≤ 11 ^ 1118 :=
      Nat.pow_le_pow_right (by decide : 0 < (11 : ℕ)) heSmall
    have hUpper : 4 * ((11 : ℕ) ^ e + 123) ≤ 4 * (11 ^ 1118 + 123) :=
      Nat.mul_le_mul_left 4 (Nat.add_le_add_right hPow 123)
    exact (Nat.not_lt_of_ge hMass) (Nat.lt_of_le_of_lt hUpper lower_cut_checked)

private theorem eleven_le_of_binary_cap {m e mCap k L eCap : ℕ}
    (hCapMod : eCap % 4 = 2)
    (hCut :
      (244 * 10 ^ k) ^ 2 * 2 ^ (2 * (mCap - 386)) * 11 ^ (2 * L) < (11 : ℕ) ^ (eCap + 4))
    (hm : m ≤ mCap) (he4 : e % 4 = 2)
    (hPower : (11 : ℕ) ^ e < (244 * 10 ^ k) ^ 2 * 2 ^ (2 * (m - 386)) * 11 ^ (2 * L)) :
    e ≤ eCap := by
  by_cases hHigh : e ≤ eCap
  · exact hHigh
  · exfalso
    have heNext : eCap + 4 ≤ e := by omega
    have hLower : (11 : ℕ) ^ (eCap + 4) ≤ 11 ^ e :=
      Nat.pow_le_pow_right (by decide : 0 < (11 : ℕ)) heNext
    have hBinary : (2 : ℕ) ^ (2 * (m - 386)) ≤ 2 ^ (2 * (mCap - 386)) :=
      Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ))
        (Nat.mul_le_mul_left 2 (Nat.sub_le_sub_right hm 386))
    have hUpper := Nat.mul_le_mul_right (11 ^ (2 * L))
      (Nat.mul_le_mul_left ((244 * 10 ^ k) ^ 2) hBinary)
    exact (Nat.not_lt_of_ge hLower) (Nat.lt_trans (Nat.lt_of_lt_of_le hPower hUpper) hCut)

private theorem near_cut_checked :
    (244 * 10 ^ 508) ^ 2 * 2 ^ (2 * (213670 - 386)) * 11 ^ (2 * 490) <
      (11 : ℕ) ^ (125266 + 4) := by
  decide +kernel

private theorem far_cut_checked :
    (244 * 10 ^ 487) ^ 2 * 2 ^ (2 * (204882 - 386)) * 11 ^ (2 * 469) <
      (11 : ℕ) ^ (120102 + 4) := by
  decide +kernel

theorem two_direct_nonseeds_eleven_le_125266 {m e : ℕ}
    (hm : m ≤ 213670) (he4 : e % 4 = 2)
    (hPower : (11 : ℕ) ^ e < (244 * 10 ^ 508) ^ 2 * 2 ^ (2 * (m - 386)) * 11 ^ (2 * 490)) :
    e ≤ 125266 :=
  eleven_le_of_binary_cap (mCap := 213670) (k := 508) (L := 490) (eCap := 125266)
    (by decide) near_cut_checked hm he4 hPower

theorem two_direct_nonseeds_eleven_le_120102 {m e : ℕ}
    (hm : m ≤ 204882) (he4 : e % 4 = 2)
    (hPower : (11 : ℕ) ^ e < (244 * 10 ^ 487) ^ 2 * 2 ^ (2 * (m - 386)) * 11 ^ (2 * 469)) :
    e ≤ 120102 :=
  eleven_le_of_binary_cap (mCap := 204882) (k := 487) (L := 469) (eCap := 120102)
    (by decide) far_cut_checked hm he4 hPower

theorem near_correction_lt_eleven_pow_491 : (244 : ℕ) * 10 ^ 508 < 11 ^ 491 := by
  decide +kernel

theorem far_correction_lt_eleven_pow_470 : (244 : ℕ) * 10 ^ 487 < 11 ^ 470 := by
  decide +kernel

#print axioms two_direct_nonseeds_eleven_ge_1122
#print axioms two_direct_nonseeds_eleven_le_125266
#print axioms two_direct_nonseeds_eleven_le_120102
#print axioms near_correction_lt_eleven_pow_491
#print axioms far_correction_lt_eleven_pow_470

end OMA.Erdos1052Z11NineTwoNonseedElevenCapConstants
