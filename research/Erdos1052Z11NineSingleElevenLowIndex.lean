import Erdos1052Z11SingleElevenFinalCandidates
import Mathlib.FieldTheory.Finite.Basic
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineSingleElevenLowIndex

open OMA.Erdos1052Z11SingleElevenFinalCandidates (singleElevenFinalCandidates)
open OMA.Erdos1052Z11NearSingleElevenOriginalFacts (mem_near_prime_eleven_half_candidates)
open OMA.Erdos1052Z11NearSingleElevenDirectOverlap (singleElevenDirectOverlap)
open OMA.Erdos1052Z11NearPrimeElevenPeriodicIndexCheck (nearPrimeElevenIndexPass)
open OMA.Erdos1052Z11NineSingleElevenExtraPeriodicRows (elevenExtraIndexPass)
open private powMod powMod_eq from Erdos1052Z11NearPrimeElevenPeriodicRows

set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000

private theorem low_indices_checked :
    ∀ i : Fin 55, (nearPrimeElevenIndexPass (191 + i.val) && elevenExtraIndexPass (191 + i.val)) = true →
      191 + i.val = 191 ∨ 191 + i.val = 197 ∨ 191 + i.val = 199 ∨ 191 + i.val = 223 := by
  decide +kernel

private theorem index199_in_direct_overlap : 199 ∈ singleElevenDirectOverlap := by
  decide +kernel

private def fermatCheck (t : ℕ) : Bool :=
  let q := (1 + 11 ^ (2 * t)) / 122
  decide (2 < q ∧ powMod 2 q (q - 1) ≠ 1)

private theorem not_prime_of_fermat_check {t : ℕ} (hCheck : fermatCheck t = true) :
    ¬ Nat.Prime ((1 + 11 ^ (2 * t)) / 122) := by
  let q := (1 + 11 ^ (2 * t)) / 122
  intro hPrime
  change q.Prime at hPrime
  have hBounds : 2 < q ∧ powMod 2 q (q - 1) ≠ 1 := of_decide_eq_true hCheck
  have hCoprime : (2 : ℕ).Coprime q :=
    (hPrime.coprime_iff_not_dvd.mpr fun hd => hBounds.1.not_ge (Nat.le_of_dvd (by decide) hd)).symm
  have hFermat := Nat.ModEq.pow_card_sub_one_eq_one hPrime hCoprime
  change (2 : ℕ) ^ (q - 1) % q = 1 % q at hFermat
  apply hBounds.2
  rw [powMod_eq, hFermat, Nat.mod_eq_of_lt (by omega : 1 < q)]

/-- A surviving half-index at most 245 has a composite normalized eleven seed. -/
theorem single_eleven_candidate_not_prime_of_le_245 {t : ℕ}
    (ht : t ∈ singleElevenFinalCandidates) (hLo : t ≤ 245) :
    ¬ Nat.Prime ((1 + 11 ^ (2 * t)) / 122) := by
  obtain ⟨hRefined, hExtra⟩ := Finset.mem_filter.mp (Finset.mem_sdiff.mp ht).1
  obtain ⟨hOriginal, hNotOverlap⟩ := Finset.mem_sdiff.mp hRefined
  obtain ⟨hLower, _, hOld⟩ :=
    mem_near_prime_eleven_half_candidates.mp (List.mem_toFinset.mp hOriginal)
  let i : Fin 55 := ⟨t - 191, by omega⟩
  have hIndex : 191 + i.val = t := by dsimp only [i]; omega
  have hPass : (nearPrimeElevenIndexPass (191 + i.val) && elevenExtraIndexPass (191 + i.val)) = true := by
    simp only [hIndex, hOld, hExtra, Bool.and_self]
  have hCases := low_indices_checked i hPass
  rw [hIndex] at hCases
  rcases hCases with rfl | rfl | rfl | rfl
  · exact not_prime_of_fermat_check (t := 191) (by decide +kernel)
  · exact not_prime_of_fermat_check (t := 197) (by decide +kernel)
  · exact (hNotOverlap (List.mem_toFinset.mpr index199_in_direct_overlap)).elim
  · exact not_prime_of_fermat_check (t := 223) (by decide +kernel)

#print axioms single_eleven_candidate_not_prime_of_le_245

end OMA.Erdos1052Z11NineSingleElevenLowIndex
