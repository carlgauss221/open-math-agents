import Erdos1052Z11OddPartBoundsAt2446
import Erdos1052Z11ElevenTerminalOddPart

namespace OMA.Erdos1052Z11ExceptionalTerminalAt2446

open OMA.Erdos1052Z11OddPartBoundsAt2446 (elevenSeed2446 exceptionalLargeNonseed2446)
open OMA.Erdos1052Z11ElevenTerminalOddPart (complement_mod_eq_of_dvd_add)

set_option maxRecDepth 12000
set_option maxHeartbeats 4500000
set_option exponentiation.threshold 5000

local notation "Y" => elevenSeed2446
local notation "r" => exceptionalLargeNonseed2446

private def complement2446 : ℕ := r - Y % r

private theorem exceptional_data :
    0 < r ∧ 0 < Y % r ∧ Nat.gcd 14676 r = 1 ∧
      Nat.ModEq 14676 (complement2446 + r * 11806) 1 ∧
      Nat.ModEq 14676 (r * 9230) 2 ∧
      (Y / (524288 * r) + 1) / r = 555109 := by
  decide +kernel

private theorem small_complement_not_dvd {i : ℕ} (hi : i < 35) :
    ¬ (complement2446 + r * (11806 + 14676 * i)) ∣ Y := by
  have hCheck : ((List.range 35).all fun j =>
      decide (¬ (complement2446 + r * (11806 + 14676 * j)) ∣ Y)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp hCheck i (List.mem_range.mpr hi))

private theorem small_multiplier_not_dvd {i : ℕ} (hi : i < 38) :
    ¬ (r * (9230 + 14676 * i) - 1) ∣ Y := by
  have hCheck : ((List.range 38).all fun j =>
      decide (¬ (r * (9230 + 14676 * j) - 1) ∣ Y)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp hCheck i (List.mem_range.mpr hi))

/-- The exceptional candidate at eleven exponent 2446 has no larger supplier in the seed. -/
theorem no_terminal_of_exceptional_large_nonseed2446 {y : ℕ}
    (hResidues : ∀ d : ℕ, d ∣ elevenSeed2446 → d % 14676 = 1)
    (_hy : exceptionalLargeNonseed2446 < y)
    (hDvd : exceptionalLargeNonseed2446 ∣ y + 1)
    (hSeed : y ∣ elevenSeed2446) : False := by
  obtain ⟨hr, hRem, hCoprime, hComplementClass, hMultiplierClass, hQuotient⟩ := exceptional_data
  have hyResidue : Nat.ModEq 14676 y 1 := hResidues y hSeed
  obtain ⟨d, hY⟩ := hSeed
  have hdSeed : d ∣ Y := ⟨y, hY.trans (Nat.mul_comm y d)⟩
  by_cases hSmall : d < 524288 * r
  · have hAddDvd : r ∣ Y + d := by
      simpa only [Nat.add_mul, one_mul, ← hY] using hDvd.mul_right d
    have hdRem : d % r = complement2446 := complement_mod_eq_of_dvd_add hr hRem hAddDvd
    let u := d / r
    have huHi : u < 524288 := (Nat.div_lt_iff_lt_mul hr).mpr hSmall
    have hdEq : d = complement2446 + r * u := by
      have h := Nat.mod_add_div d r
      rw [hdRem] at h
      exact h.symm
    have hdClass : Nat.ModEq 14676 (complement2446 + r * u) 1 := by
      rw [← hdEq]
      exact hResidues d hdSeed
    have huResidue : u % 14676 = 11806 :=
      Nat.ModEq.cancel_left_of_coprime hCoprime
        (Nat.ModEq.add_left_cancel' complement2446 (hdClass.trans hComplementClass.symm))
    let i := u / 14676
    have huEq : 11806 + 14676 * i = u := by
      have h := Nat.mod_add_div u 14676
      rwa [huResidue] at h
    have hi : i < 35 := by omega
    apply small_complement_not_dvd hi
    rwa [huEq, ← hdEq]
  · have hdLarge : 524288 * r ≤ d := Nat.le_of_not_gt hSmall
    have hScalePos : 0 < 524288 * r := Nat.mul_pos (by decide) hr
    have hyCap : y ≤ Y / (524288 * r) := (Nat.le_div_iff_mul_le hScalePos).mpr (by
      rw [hY]
      exact Nat.mul_le_mul_left y hdLarge)
    obtain ⟨k, hk⟩ := hDvd
    have hkCap : k ≤ 555109 := by
      rw [← hQuotient]
      apply (Nat.le_div_iff_mul_le hr).mpr
      rw [Nat.mul_comm k r, ← hk]
      exact Nat.succ_le_succ hyCap
    have hkClass : Nat.ModEq 14676 (r * k) 2 := by
      rw [← hk]
      exact hyResidue.add_right 1
    have hkResidue : k % 14676 = 9230 :=
      Nat.ModEq.cancel_left_of_coprime hCoprime (hkClass.trans hMultiplierClass.symm)
    let i := k / 14676
    have hkEq : 9230 + 14676 * i = k := by
      have h := Nat.mod_add_div k 14676
      rwa [hkResidue] at h
    have hi : i < 38 := by omega
    apply small_multiplier_not_dvd hi
    rw [hkEq, ← hk, Nat.add_sub_cancel]
    exact ⟨d, hY⟩

#print axioms no_terminal_of_exceptional_large_nonseed2446

end OMA.Erdos1052Z11ExceptionalTerminalAt2446
