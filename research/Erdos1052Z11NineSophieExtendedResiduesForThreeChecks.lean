import Erdos1052Z11NineSophieLowElevenResidueScan
import Erdos1052Z11NineSophieSecondWeightResidueKernel
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineSophieExtendedResiduesForThree

open OMA.Erdos1052Z11NineSophieLowElevenResidues (sophieLowElevenExceptions)
open OMA.Erdos1052Z11NineSophieSecondWeightResidues
  (sophieSecondWeightWindow sophie_second_weight_gap_of_window)
open private badResidues rawResidue scanRow scanWindow row_of_scan_window
  from Erdos1052Z11NineSophieLowElevenResidueScan

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 10000

private theorem lower0 : scanWindow 2079 512 = true ∧ sophieSecondWeightWindow 2079 512 = true := by
  decide +kernel

private theorem lower1 : scanWindow 2591 512 = true ∧ sophieSecondWeightWindow 2591 512 = true := by
  decide +kernel

private theorem lower2 : scanWindow 3103 512 = true ∧ sophieSecondWeightWindow 3103 512 = true := by
  decide +kernel

private theorem lower3 : scanWindow 3615 512 = true ∧ sophieSecondWeightWindow 3615 512 = true := by
  decide +kernel

private theorem lower4 : scanWindow 4127 512 = true ∧ sophieSecondWeightWindow 4127 512 = true := by
  decide +kernel

private theorem lower_tail : scanWindow 4639 273 = true ∧ sophieSecondWeightWindow 4639 273 = true := by
  decide +kernel

private theorem lower_full_checked {i : ℕ} (hi : i < 5) :
    scanWindow (2079 + 512 * i) 512 = true ∧ sophieSecondWeightWindow (2079 + 512 * i) 512 = true := by
  have hCases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases hCases with rfl | rfl | rfl | rfl | rfl
  · exact lower0
  · exact lower1
  · exact lower2
  · exact lower3
  · exact lower4

private theorem exceptions_lower :
    sophieLowElevenExceptions.all (fun t => decide (13311 ≤ t)) = true := by
  decide +kernel

private theorem lower_raw_avoids {a : ℕ} (hHi : a ≤ 4911)
    (hScan : scanRow a ((2 : ℕ) ^ a % 14641) = true) (sign : Bool) :
    (((2 : ℕ) ^ a % 14641 + (if sign then 1 else 14640)) ^ 2 + 1) % 14641 ∉
      ([2, 10, 14639, 14631] : List ℕ) := by
  intro hBad
  let r := (2 : ℕ) ^ a % 14641
  have hFlag : badResidues.contains (rawResidue r sign) = true := List.contains_iff_mem.mpr hBad
  have hEither : (badResidues.contains (rawResidue r true) || badResidues.contains (rawResidue r false)) = true := by
    apply Bool.or_eq_true_iff.mpr
    cases sign
    · exact Or.inr hFlag
    · exact Or.inl hFlag
  change (!(badResidues.contains (rawResidue r true) || badResidues.contains (rawResidue r false)) ||
    sophieLowElevenExceptions.contains (2 * a - 1)) = true at hScan
  simp only [hEither, Bool.not_true, Bool.false_or] at hScan
  have hException : 2 * a - 1 ∈ sophieLowElevenExceptions := List.contains_iff_mem.mp hScan
  have hLower : 13311 ≤ 2 * a - 1 :=
    of_decide_eq_true (List.all_eq_true.mp exceptions_lower _ hException)
  omega

private theorem lower_gaps_of_window {start length i : ℕ}
    (hSmall : scanWindow start length = true) (hLarge : sophieSecondWeightWindow start length = true)
    (hi : i < length) (hHi : start + i ≤ 4911) (sign : Bool) :
    ((((2 : ℕ) ^ (start + i) % 14641 + (if sign then 1 else 14640)) ^ 2 + 1) % 14641 ∉
      ([2, 10, 14639, 14631] : List ℕ)) ∧
    (let M : ℕ := 11 ^ 499
     let r := (((2 : ℕ) ^ (start + i) % M + (if sign then 1 else M - 1)) ^ 2 + 1) % M
     10 ^ 513 < r ∧ r + 10 ^ 513 < M) :=
  ⟨lower_raw_avoids hHi (row_of_scan_window hSmall hi) sign,
    sophie_second_weight_gap_of_window hLarge hi sign⟩

/-- The two residue conditions on the additional, lower interval of exponents. -/
theorem sophie_three_lower_raw_gaps {a : ℕ} (hLo : 2079 ≤ a) (hHi : a ≤ 4911) (sign : Bool) :
    ((((2 : ℕ) ^ a % 14641 + (if sign then 1 else 14640)) ^ 2 + 1) % 14641 ∉
      ([2, 10, 14639, 14631] : List ℕ)) ∧
    (let M : ℕ := 11 ^ 499
     let r := (((2 : ℕ) ^ a % M + (if sign then 1 else M - 1)) ^ 2 + 1) % M
     10 ^ 513 < r ∧ r + 10 ^ 513 < M) := by
  by_cases hFull : a < 4639
  · let d := a - 2079
    have hBlock : d / 512 < 5 := by dsimp only [d]; omega
    obtain ⟨hSmall, hLarge⟩ := lower_full_checked hBlock
    have hEq : 2079 + 512 * (d / 512) + d % 512 = a := by
      rw [Nat.add_assoc, Nat.div_add_mod]
      exact Nat.add_sub_of_le hLo
    have hGap := lower_gaps_of_window hSmall hLarge (Nat.mod_lt d (by decide : 0 < 512))
      (hEq.symm ▸ hHi) sign
    rwa [hEq] at hGap
  · have hOffset : a - 4639 < 273 := by omega
    have hEq : 4639 + (a - 4639) = a := Nat.add_sub_of_le (Nat.le_of_not_gt hFull)
    have hGap := lower_gaps_of_window lower_tail.1 lower_tail.2 hOffset (hEq.symm ▸ hHi) sign
    rwa [hEq] at hGap

#print axioms sophie_three_lower_raw_gaps

end OMA.Erdos1052Z11NineSophieExtendedResiduesForThree
