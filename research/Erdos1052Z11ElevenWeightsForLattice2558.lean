import Erdos1052Z11TerminalLatticeLimits2558
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.MaxPowDiv
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

namespace OMA.Erdos1052Z11ElevenWeightsForLattice2558

open scoped BigOperators
open OMA.Erdos1052Z11OddPartBoundsAt2458And2558 (elevenSeed2558)
open OMA.Erdos1052Z11TerminalLatticeLimits2558
  (smallSuccessorProductLimit2558 elevenSeedMinLimit2558 elevenSeedHighWeight2558)

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 9000

/-- The product cutoff and the binary weight bound the eleven weight of small successors. -/
theorem small_eleven_weight_le_of_successor_product2558 {S : Finset ℕ} {w u : ℕ}
    (hProduct : (∏ p ∈ S, (p + 1)) ≤ smallSuccessorProductLimit2558)
    (hW : 4930 - w ≤ ∑ p ∈ S, padicValNat 2 (p + 1))
    (hSize : smallSuccessorProductLimit2558 < 2 ^ (4930 - w) * 11 ^ (u + 1)) :
    (∑ p ∈ S, padicValNat 11 (p + 1)) ≤ u := by
  have hPowDvd (q : ℕ) : q ^ (∑ p ∈ S, padicValNat q (p + 1)) ∣ ∏ p ∈ S, (p + 1) := by
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun _ _ => pow_padicValNat_dvd
  by_contra! hLarge
  have hTwo : (2 : ℕ) ^ (4930 - w) ∣ ∏ p ∈ S, (p + 1) :=
    (pow_dvd_pow 2 hW).trans (hPowDvd 2)
  have hEleven : (11 : ℕ) ^ (u + 1) ∣ ∏ p ∈ S, (p + 1) :=
    (pow_dvd_pow 11 (show u + 1 ≤ ∑ p ∈ S, padicValNat 11 (p + 1) by omega)).trans
      (hPowDvd 11)
  have hJoint :=
    ((by decide : Nat.Coprime 2 11).pow (4930 - w) (u + 1)).mul_dvd_of_dvd_of_dvd hTwo hEleven
  have hPositive : 0 < ∏ p ∈ S, (p + 1) := Finset.prod_pos fun p _ => Nat.succ_pos p
  have hLower := Nat.le_of_dvd hPositive hJoint
  exact hSize.not_ge (hLower.trans hProduct)

/-- A cutoff on the odd part bounds the eleven weight of the terminal successor. -/
theorem terminal_eleven_weight_le_of_odd_part2558 {r w q v : ℕ}
    (hrSucc : r + 1 = 2 ^ w * q) (hQ : q < 11 ^ (v + 1)) :
    padicValNat 11 (r + 1) ≤ v := by
  have hPositive : 0 < q := Nat.pos_of_ne_zero fun hZero => by simp [hZero] at hrSucc
  by_contra! hLarge
  have hPow : (11 : ℕ) ^ (v + 1) ∣ r + 1 :=
    (pow_dvd_pow 11 (show v + 1 ≤ padicValNat 11 (r + 1) by omega)).trans pow_padicValNat_dvd
  rw [hrSucc] at hPow
  have hOddPart := ((by decide : Nat.Coprime 11 2).pow (v + 1) w).dvd_of_dvd_mul_left hPow
  exact hQ.not_ge (Nat.le_of_dvd hPositive hOddPart)

/-- The seed congruence bounds the smaller eleven weight. The budget then forces
one of the two large successors to supply the remaining weight. -/
theorem large_eleven_seed_successor_high2558 {j u v y z s : ℕ}
    (hj : j ≤ 2) (hsPos : 0 < s) (hs : s ≤ 10 ^ (45 * j))
    (hY : elevenSeed2558 = y * (z * s))
    (hTot : 2558 ≤ 1618 + u + v + padicValNat 11 (y + 1) + padicValNat 11 (z + 1)) :
    11 ^ elevenSeedHighWeight2558 j u v ∣ y + 1 ∨
      11 ^ elevenSeedHighWeight2558 j u v ∣ z + 1 := by
  let D := (11 : ℕ) ^ (elevenSeedMinLimit2558 j + 1)
  have hExp : elevenSeedMinLimit2558 j + 1 ≤ 2558 := by
    interval_cases j <;> decide
  have hCut : 122 * 10 ^ (45 * j) - 1 < D := by
    dsimp [D]
    interval_cases j <;> decide +kernel
  have hOneSmall : padicValNat 11 (y + 1) ≤ elevenSeedMinLimit2558 j ∨
      padicValNat 11 (z + 1) ≤ elevenSeedMinLimit2558 j := by
    by_contra! hLarge
    have hyPow : D ∣ y + 1 :=
      (pow_dvd_pow 11 (show elevenSeedMinLimit2558 j + 1 ≤ padicValNat 11 (y + 1) by omega)).trans
        pow_padicValNat_dvd
    have hzPow : D ∣ z + 1 :=
      (pow_dvd_pow 11 (show elevenSeedMinLimit2558 j + 1 ≤ padicValNat 11 (z + 1) by omega)).trans
        pow_padicValNat_dvd
    have hyZero := Nat.modEq_zero_iff_dvd.mpr hyPow
    have hzZero := Nat.modEq_zero_iff_dvd.mpr hzPow
    have hShift : (y + 1) * (z + 1) ≡ (y + 1) + (z + 1) [MOD D] :=
      (hyZero.mul hzZero).trans (hyZero.add hzZero).symm
    have hExpanded : y * z + ((y + 1) + (z + 1)) ≡ 1 + ((y + 1) + (z + 1)) [MOD D] := by
      convert hShift.add_right 1 using 1 <;> ring
    have hOne : y * z ≡ 1 [MOD D] := hExpanded.add_right_cancel' _
    have hSeedResidue : elevenSeed2558 ≡ s [MOD D] := by
      rw [hY, ← Nat.mul_assoc]
      simpa only [one_mul] using hOne.mul_right s
    have hSeedEquation : 122 * elevenSeed2558 = 1 + 11 ^ 2558 := by decide +kernel
    have hNormalized : 122 * elevenSeed2558 ≡ 1 [MOD D] := by
      rw [hSeedEquation]
      have hEleven : D ∣ 11 ^ 2558 := pow_dvd_pow 11 hExp
      simpa only [add_zero] using (Nat.modEq_zero_iff_dvd.mpr hEleven).add_left 1
    have hReduced : 1 ≡ 122 * s [MOD D] := hNormalized.symm.trans (hSeedResidue.mul_left 122)
    have hDiv : D ∣ 122 * s - 1 := (Nat.modEq_iff_dvd' (by omega : 1 ≤ 122 * s)).mp hReduced
    have hLower := Nat.le_of_dvd (by omega : 0 < 122 * s - 1) hDiv
    have hUpper := Nat.sub_le_sub_right (Nat.mul_le_mul_left 122 hs) 1
    exact hCut.not_ge (hLower.trans hUpper)
  have hHigh : elevenSeedHighWeight2558 j u v ≤ padicValNat 11 (y + 1) ∨
      elevenSeedHighWeight2558 j u v ≤ padicValNat 11 (z + 1) := by
    unfold elevenSeedHighWeight2558
    rcases hOneSmall with hySmall | hzSmall <;> omega
  rcases hHigh with hyHigh | hzHigh
  · exact Or.inl ((pow_dvd_pow 11 hyHigh).trans pow_padicValNat_dvd)
  · exact Or.inr ((pow_dvd_pow 11 hzHigh).trans pow_padicValNat_dvd)

#print axioms small_eleven_weight_le_of_successor_product2558
#print axioms terminal_eleven_weight_le_of_odd_part2558
#print axioms large_eleven_seed_successor_high2558

end OMA.Erdos1052Z11ElevenWeightsForLattice2558
