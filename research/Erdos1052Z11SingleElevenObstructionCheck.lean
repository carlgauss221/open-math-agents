import Erdos1052Z11NearPrimeElevenPeriodicRows
import Erdos1052Z11NearElevenSuccessorRows
import Erdos1052Z11NearSingleElevenDirectOverlap
import Erdos1052Z11NineSingleElevenExtraPeriodicRows
import Erdos1052Z11NearElevenSmallDivisorCheck
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SingleElevenObstructionData

open OMA.Erdos1052Z11NearElevenSuccessorRows (elevenSuccessorRowCheck eleven_successor_row_sound)
open OMA.Erdos1052Z11NearSingleElevenDirectOverlap (singleElevenIndexAllowed)
open OMA.Erdos1052Z11NineSingleElevenExtraPeriodicRows (elevenExtraIndexPass)
open OMA.Erdos1052Z11NearElevenSmallDivisorCheck (elevenSmallDivisorRowCheck)
open private powMod powMod_eq from Erdos1052Z11NearPrimeElevenPeriodicRows

set_option Elab.async false

/-- Check a successor divisor by modular exponentiation. -/
def fastElevenSuccessorCheck (row : ℕ × ℕ) : Bool :=
  let (t, r) := row
  decide (1 < r ∧ r < 907039141 ∧ r % 2 = 1 ∧ ¬ 11 ∣ r) &&
    decide ((powMod 121 (122 * r) t + 123) % (122 * r) = 0)

theorem fast_eleven_successor_row_sound {t r : ℕ}
    (hCheck : fastElevenSuccessorCheck (t, r) = true) :
    1 < r ∧ Odd r ∧ ¬ 11 ∣ r ∧ r < 907039141 ∧
      r ∣ ((1 + 11 ^ (2 * t)) / 122) + 1 := by
  unfold fastElevenSuccessorCheck at hCheck
  obtain ⟨hBounds, hResidue⟩ := Bool.and_eq_true_iff.mp hCheck
  obtain ⟨hLo, hHi, hOdd, hNoEleven⟩ := of_decide_eq_true hBounds
  have hPow : powMod 121 (122 * r) t = (11 : ℕ) ^ (2 * t) % (122 * r) := by
    simp only [powMod_eq, pow_mul, show (11 : ℕ) ^ 2 = 121 by decide]
  have hRaw : ((11 : ℕ) ^ (2 * t) + 123) % (122 * r) = 0 := by
    have h := of_decide_eq_true hResidue
    rwa [hPow, Nat.mod_add_mod] at h
  have hNotEleven : r ≠ 11 := fun hEq => hNoEleven (by simp [hEq])
  have hOld : elevenSuccessorRowCheck t r = true := by
    unfold elevenSuccessorRowCheck
    exact Bool.and_eq_true_iff.mpr
      ⟨decide_eq_true ⟨hHi, hOdd, hNotEleven⟩, decide_eq_true hRaw⟩
  obtain ⟨hOdd', _, hHi', hDiv⟩ := eleven_successor_row_sound hOld
  exact ⟨hLo, hOdd', hNoEleven, hHi', hDiv⟩

/-- Check the index conditions and one of its two divisor obstructions. -/
def singleElevenObstructionRowCheck (row : ℕ × ℕ) : Bool :=
  (singleElevenIndexAllowed row.1 && elevenExtraIndexPass row.1) &&
    (elevenSmallDivisorRowCheck row || fastElevenSuccessorCheck row)

#print axioms fast_eleven_successor_row_sound

end OMA.Erdos1052Z11SingleElevenObstructionData
