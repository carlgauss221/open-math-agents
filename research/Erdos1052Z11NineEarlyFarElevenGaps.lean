import Erdos1052Z11NineElevenChainValuationCuts
import Mathlib.Tactic.Ring

namespace OMA.Erdos1052Z11NineEarlyFarElevenGaps

open OMA.Erdos1052Z11NineElevenChainValuationCuts (not_dvd_add_of_positive_correction_in_gap)

set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 3500000
set_option exponentiation.threshold 5000

private def childLower : ℕ := 2 ^ 1578 - 1

private def farModulus : ℕ := 242 * 2 ^ 1578

private def elevenProduct (e : ℕ) : ℕ := (1 + 11 ^ e) / 122

private def correctionWidth (e : ℕ) : ℕ := 3 * elevenProduct e / (2 * childLower - 1) + 1

private theorem checked_gap {e : ℕ} (he : e = 898 ∨ e = 914) :
    elevenProduct e % farModulus + correctionWidth e < farModulus := by
  rcases he with rfl | rfl <;> decide +kernel

private theorem correction_coefficient {a r y : ℕ} (ha : 2 ≤ a) (hr : 0 < r)
    (hY : y + 1 = a * r) : (2 * r - 1) * (a + 1) ≤ 3 * y := by
  have hrTwo : 1 ≤ 2 * r := Nat.le_trans (by decide) (Nat.le_mul_of_pos_right 2 hr)
  have haThree : 2 * (a + 1) ≤ 3 * a := by omega
  apply Nat.le_of_add_le_add_right (b := 3)
  calc
    _ ≤ (2 * r - 1) * (a + 1) + (a + 1) := Nat.add_le_add_left (Nat.succ_le_succ ha) _
    _ = (2 * r - 1 + 1) * (a + 1) := by rw [Nat.add_mul, Nat.one_mul]
    _ = (2 * (a + 1)) * r := by rw [Nat.sub_add_cancel hrTwo]; ac_rfl
    _ ≤ (3 * a) * r := Nat.mul_le_mul_right _ haThree
    _ = _ := by rw [Nat.mul_assoc, ← hY, Nat.mul_add, Nat.mul_one]

/-- The far child weight excludes eleven exponents 898 and 914. -/
theorem nine_early_far_eleven_gap_impossible {e y z r A : ℕ}
    (he : e = 898 ∨ e = 914) (hA : 0 < A)
    (hRaw : 122 * (y * z) = 1 + 11 ^ e) (hY : y + 1 = 242 * A * r)
    (hRDiv : (2 : ℕ) ^ 1578 ∣ r + 1) : False := by
  have hrSucc : (2 : ℕ) ^ 1578 ≤ r + 1 := Nat.le_of_dvd (Nat.succ_pos r) hRDiv
  have hrLower : childLower ≤ r :=
    (Nat.sub_le_sub_right hrSucc 1).trans_eq (Nat.add_sub_cancel _ _)
  have hrPos : 0 < r := (by decide +kernel : 0 < childLower).trans_le hrLower
  have hzPos : 0 < z := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz, Nat.mul_zero, Nat.mul_zero] at hRaw
    exact (Nat.ne_of_lt (Nat.add_pos_left Nat.zero_lt_one _)) hRaw
  have hProduct : elevenProduct e = y * z := by
    unfold elevenProduct
    rw [← hRaw, Nat.mul_div_cancel_left _ (by decide : 0 < (122 : ℕ))]
  let C := z * (242 * A + 1)
  have hCPos : 0 < C := Nat.mul_pos hzPos (Nat.succ_pos _)
  have ha : 2 ≤ 242 * A := (by decide : 2 ≤ 242).trans (Nat.le_mul_of_pos_right _ hA)
  have hCoeff : (2 * childLower - 1) * (242 * A + 1) ≤ 3 * y :=
    (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right (Nat.mul_le_mul_left 2 hrLower) 1)).trans
      (correction_coefficient ha hrPos hY)
  have hDenom : 0 < 2 * childLower - 1 := by decide +kernel
  have hCLe : C ≤ 3 * elevenProduct e / (2 * childLower - 1) := by
    apply (Nat.le_div_iff_mul_le hDenom).mpr
    calc
      _ = ((2 * childLower - 1) * (242 * A + 1)) * z := by dsimp only [C]; ac_rfl
      _ ≤ (3 * y) * z := Nat.mul_le_mul_right _ hCoeff
      _ = _ := by rw [hProduct, Nat.mul_assoc]
  have hSum : elevenProduct e + C = 242 * A * z * (r + 1) := calc
    _ = (y + 1) * z + 242 * A * z := by rw [hProduct]; dsimp only [C]; ring
    _ = _ := by rw [hY]; ring
  have hDiv : farModulus ∣ elevenProduct e + C := by
    obtain ⟨q, hq⟩ := hRDiv
    refine ⟨q * A * z, ?_⟩
    rw [hSum, hq]
    dsimp only [farModulus]
    ac_rfl
  exact not_dvd_add_of_positive_correction_in_gap hCPos (Nat.lt_succ_of_le hCLe)
    (checked_gap he) hDiv

#print axioms nine_early_far_eleven_gap_impossible

end OMA.Erdos1052Z11NineEarlyFarElevenGaps
