import Erdos1052Z11NineExtendedBinaryRemainingWindow
import Erdos1052Z11NineSophieLowElevenResidueScan
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineSophieLowElevenResidues

open OMA.Erdos1052Z11NineExtendedBinaryRemainingWindow (extendedBinaryCandidates)
open OMA.Erdos1052Z11NearNineBinaryRemainingWindow (nearBinaryRemainingCandidates)
open OMA.Erdos1052Z11NearBinaryPrimeWindowCheck (mem_near_binary_prime_index_range)
open OMA.Erdos1052Z11NearNineBinarySmallDivisorExclusions (excludedNearBinaryHalfIndices)
open OMA.Erdos1052Z11NearElevenSmallDivisorBlocks (DivisorBlock)
open OMA.Erdos1052Z11NearBinarySmallDivisorData
  (divisorRowsPart00 divisorRowsPart01 divisorRowsPart02 divisorRowsPart06 divisorRowsPart07
    divisorRowsPart08 divisorRowsPart09 divisorRowsPart10)
open private binaryPrimeWindow window_eq_range from Erdos1052Z11NearNineBinaryRemainingWindow
open private nearBinarySmallDivisorRowsLeft nearBinarySmallDivisorRowsRight
  nearBinarySmallDivisorRowsLeftLeft nearBinarySmallDivisorRowsLeftRight
  nearBinarySmallDivisorRowsLeftLeftRight nearBinarySmallDivisorRowsRightLeft
  nearBinarySmallDivisorRowsRightLeftRight nearBinarySmallDivisorRowsRightRight
  nearBinarySmallDivisorRowsRightRightLeft nearBinarySmallDivisorRowsRightRightRight
  from Erdos1052Z11NearBinarySmallDivisorData

set_option Elab.async false
set_option maxRecDepth 18000

private theorem mem_append_indices {lo mid hi m n : ℕ} {check : ℕ × ℕ → Bool}
    (left : DivisorBlock lo mid m check) (right : DivisorBlock mid hi n check)
    (hLeft : lo ≤ mid) (hRight : mid ≤ hi) {t : ℕ}
    (ht : t ∈ left.indices ∨ t ∈ right.indices) : t ∈ (left.append right hLeft hRight).indices := by
  change t ∈ (left.rows ++ right.rows).map Prod.fst
  rw [List.map_append]
  exact List.mem_append.mpr ht

private theorem index13313_excluded : 13313 ∈ excludedNearBinaryHalfIndices := by
  have hLLR : 13313 ∈ nearBinarySmallDivisorRowsLeftLeftRight.indices :=
    mem_append_indices divisorRowsPart01 divisorRowsPart02
      (by decide) (by decide) (Or.inl index13313_in_old_part)
  have hLL : 13313 ∈ nearBinarySmallDivisorRowsLeftLeft.indices :=
    mem_append_indices divisorRowsPart00 nearBinarySmallDivisorRowsLeftLeftRight
      (by decide) (by decide) (Or.inr hLLR)
  have hL : 13313 ∈ nearBinarySmallDivisorRowsLeft.indices :=
    mem_append_indices nearBinarySmallDivisorRowsLeftLeft nearBinarySmallDivisorRowsLeftRight
      (by decide) (by decide) (Or.inl hLL)
  exact mem_append_indices nearBinarySmallDivisorRowsLeft nearBinarySmallDivisorRowsRight
    (by decide) (by decide) (Or.inl hL)

private theorem index66553_excluded : 66553 ∈ excludedNearBinaryHalfIndices := by
  have hRLR : 66553 ∈ nearBinarySmallDivisorRowsRightLeftRight.indices :=
    mem_append_indices divisorRowsPart07 divisorRowsPart08
      (by decide) (by decide) (Or.inl index66553_in_old_part)
  have hRL : 66553 ∈ nearBinarySmallDivisorRowsRightLeft.indices :=
    mem_append_indices divisorRowsPart06 nearBinarySmallDivisorRowsRightLeftRight
      (by decide) (by decide) (Or.inr hRLR)
  have hR : 66553 ∈ nearBinarySmallDivisorRowsRight.indices :=
    mem_append_indices nearBinarySmallDivisorRowsRightLeft nearBinarySmallDivisorRowsRightRight
      (by decide) (by decide) (Or.inl hRL)
  exact mem_append_indices nearBinarySmallDivisorRowsLeft nearBinarySmallDivisorRowsRight
    (by decide) (by decide) (Or.inr hR)

private theorem index79861_excluded : 79861 ∈ excludedNearBinaryHalfIndices := by
  have hRRL : 79861 ∈ nearBinarySmallDivisorRowsRightRightLeft.indices :=
    mem_append_indices divisorRowsPart09 divisorRowsPart10
      (by decide) (by decide) (Or.inl index79861_in_old_part)
  have hRR : 79861 ∈ nearBinarySmallDivisorRowsRightRight.indices :=
    mem_append_indices nearBinarySmallDivisorRowsRightRightLeft nearBinarySmallDivisorRowsRightRightRight
      (by decide) (by decide) (Or.inl hRRL)
  have hR : 79861 ∈ nearBinarySmallDivisorRowsRight.indices :=
    mem_append_indices nearBinarySmallDivisorRowsRightLeft nearBinarySmallDivisorRowsRightRight
      (by decide) (by decide) (Or.inr hRR)
  exact mem_append_indices nearBinarySmallDivisorRowsLeft nearBinarySmallDivisorRowsRight
    (by decide) (by decide) (Or.inr hR)

/-- Neither Sophie sign gives a forbidden residue for an admissible binary half-index. -/
theorem sophie_half_index_avoids_raw_residue {u : ℕ} (hIndex : u ∈ extendedBinaryCandidates)
    (hLo : 9823 ≤ u) (hHi : u ≤ 106835) (hOdd : Odd u) (sign : Bool) :
    (((2 : ℕ) ^ ((u + 1) / 2) % 14641 + (if sign then 1 else 14640)) ^ 2 + 1) % 14641 ∉
      ([2, 10, 14639, 14631] : List ℕ) := by
  intro hBad
  have hNear : u ∈ nearBinaryRemainingCandidates := (Finset.mem_sdiff.mp hIndex).1
  obtain ⟨hWindow, hNotOld⟩ := Finset.mem_sdiff.mp hNear
  have hList : u ∈ binaryPrimeWindow := List.mem_toFinset.mp hWindow
  rw [window_eq_range] at hList
  have hPrime : u.Prime := ((mem_near_binary_prime_index_range hHi).mp hList).2.2
  let a := (u + 1) / 2
  have haLo : 4912 ≤ a := by dsimp only [a]; omega
  have haHi : a ≤ 53418 := by dsimp only [a]; omega
  have huMod := Nat.odd_iff.mp hOdd
  have hIndexEq : 2 * a - 1 = u := by dsimp only [a]; omega
  have hException := sophie_low_eleven_exception_of_bad_raw haLo haHi sign hBad
  rw [hIndexEq] at hException
  have hExcluded : u ∈ excludedNearBinaryHalfIndices := by
    rcases sophie_low_eleven_exception_prime hException hPrime hHi with rfl | rfl | rfl
    · exact index13313_excluded
    · exact index66553_excluded
    · exact index79861_excluded
  exact hNotOld (List.mem_toFinset.mpr hExcluded)

#print axioms sophie_half_index_avoids_raw_residue

end OMA.Erdos1052Z11NineSophieLowElevenResidues
