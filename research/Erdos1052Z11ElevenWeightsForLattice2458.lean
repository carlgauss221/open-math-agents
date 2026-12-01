import Erdos1052Z11OddPartBoundsAt2458And2558
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.MaxPowDiv

namespace OMA.Erdos1052Z11ElevenWeightsForLattice2458

open scoped BigOperators
open OMA.Erdos1052Z11OddPartBoundsAt2458And2558 (elevenSeed2458)

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 9000

/-- The small successors have limited eleven valuation once their binary weight is at least 745. -/
theorem small_eleven_weight_le_389 {S : Finset ℕ} (hCard : S.card ≤ 14)
    (hSize : ∀ p ∈ S, p ≤ 10 ^ 45)
    (hBinary : 745 ≤ ∑ p ∈ S, padicValNat 2 (p + 1)) :
    (∑ p ∈ S, padicValNat 11 (p + 1)) ≤ 389 := by
  have hPowDvd (q : ℕ) : q ^ (∑ p ∈ S, padicValNat q (p + 1)) ∣ ∏ p ∈ S, (p + 1) := by
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun _ _ => pow_padicValNat_dvd
  by_contra! hLarge
  have hTwo : (2 : ℕ) ^ 745 ∣ ∏ p ∈ S, (p + 1) :=
    (pow_dvd_pow 2 hBinary).trans (hPowDvd 2)
  have hEleven : (11 : ℕ) ^ 390 ∣ ∏ p ∈ S, (p + 1) :=
    (pow_dvd_pow 11 (show 390 ≤ ∑ p ∈ S, padicValNat 11 (p + 1) by omega)).trans (hPowDvd 11)
  have hJoint := ((by decide : Nat.Coprime 2 11).pow 745 390).mul_dvd_of_dvd_of_dvd hTwo hEleven
  have hLower := Nat.le_of_dvd (Finset.prod_pos fun p _ => Nat.succ_pos p) hJoint
  have hUpper : (∏ p ∈ S, (p + 1)) ≤ (10 ^ 45 + 1) ^ 14 := calc
    _ ≤ ∏ _p ∈ S, ((10 : ℕ) ^ 45 + 1) :=
      Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun p hp => Nat.succ_le_succ (hSize p hp)
    _ = ((10 : ℕ) ^ 45 + 1) ^ S.card := by rw [Finset.prod_const]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hCard
  have hIncompatible : ((10 : ℕ) ^ 45 + 1) ^ 14 < 2 ^ 745 * 11 ^ 390 := by
    decide +kernel
  exact hIncompatible.not_ge (hLower.trans hUpper)

/-- The odd-part cutoff bounds the eleven valuation of the nonseed successor. -/
theorem terminal_r_eleven_weight_le_105 {w q r : ℕ} (hEq : r + 1 = 2 ^ w * q)
    (hq : q < 11 ^ 106) : padicValNat 11 (r + 1) ≤ 105 := by
  have hPositive : 0 < q := Nat.pos_of_ne_zero fun hZero => by simp [hZero] at hEq
  by_contra! hLarge
  have hPow : (11 : ℕ) ^ 106 ∣ r + 1 :=
    (pow_dvd_pow 11 (show 106 ≤ padicValNat 11 (r + 1) by omega)).trans pow_padicValNat_dvd
  rw [hEq] at hPow
  have hOddPart := ((by decide : Nat.Coprime 11 2).pow 106 w).dvd_of_dvd_mul_left hPow
  exact hq.not_ge (Nat.le_of_dvd hPositive hOddPart)

/-- At least one of the two eleven seed successors contributes 344 to the eleven valuation. -/
theorem high_eleven_seed_successor_at_2458 {y d : ℕ} (hY : elevenSeed2458 = y * d)
    (hTot : 2458 ≤ 1618 + 389 + 105 + padicValNat 11 (y + 1) + padicValNat 11 (d + 1)) :
    11 ^ 344 ∣ y + 1 ∨ 11 ^ 344 ∣ d + 1 := by
  have hResidue (u : ℕ) (hDiv : (11 : ℕ) ^ 3 ∣ u + 1) : u % 1331 = 1330 := by
    change 1331 ∣ u + 1 at hDiv
    have hMod := Nat.mod_eq_zero_of_dvd hDiv
    rw [Nat.add_mod, show (1 : ℕ) % 1331 = 1 by decide] at hMod
    have hLt := Nat.mod_lt u (by decide : 0 < (1331 : ℕ))
    omega
  have hOneSmall : padicValNat 11 (y + 1) ≤ 2 ∨ padicValNat 11 (d + 1) ≤ 2 := by
    by_contra! hLarge
    have hyPow : (11 : ℕ) ^ 3 ∣ y + 1 :=
      (pow_dvd_pow 11 (show 3 ≤ padicValNat 11 (y + 1) by omega)).trans pow_padicValNat_dvd
    have hdPow : (11 : ℕ) ^ 3 ∣ d + 1 :=
      (pow_dvd_pow 11 (show 3 ≤ padicValNat 11 (d + 1) by omega)).trans pow_padicValNat_dvd
    have hRem : elevenSeed2458 % 1331 = 1 := by
      rw [hY, Nat.mul_mod, hResidue y hyPow, hResidue d hdPow]
    exact (by decide +kernel : elevenSeed2458 % 1331 ≠ 1) hRem
  have hHigh : 344 ≤ padicValNat 11 (y + 1) ∨ 344 ≤ padicValNat 11 (d + 1) := by omega
  rcases hHigh with hyHigh | hdHigh
  · exact Or.inl ((pow_dvd_pow 11 hyHigh).trans pow_padicValNat_dvd)
  · exact Or.inr ((pow_dvd_pow 11 hdHigh).trans pow_padicValNat_dvd)

#print axioms small_eleven_weight_le_389
#print axioms terminal_r_eleven_weight_le_105
#print axioms high_eleven_seed_successor_at_2458

end OMA.Erdos1052Z11ElevenWeightsForLattice2458
