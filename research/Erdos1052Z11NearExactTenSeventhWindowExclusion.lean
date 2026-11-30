import Erdos1052Z11NearExactTenSeventhCoreGaps
import Erdos1052Z11NearExactTenSeventhSourceWindow
import Erdos1052Z11NearExactTenSixthCandidateCases
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearExactTenSeventhWindowExclusion

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open OMA.Erdos1052Z11NearExactTenSeventhCoreGaps (seventhCoreGapOK seventh_core_gap_excludes)
open OMA.Erdos1052Z11NearExactTenSeventhSourceWindow
  (sixthSourceWindowEmpty sixth_source_window_empty_of_shape)
open OMA.Erdos1052Z11NearExactTenSixthCandidateCases (nearExactTenSixthCandidates)
open OMA.Erdos1052Z11NearExactTenSixthSourceCandidates (nearExactTenSixthSourceCandidates)
open private sourceCandidateAt passesSourceSieve from Erdos1052Z11NearExactTenSixthSourceCandidates
open private smallPrimeProduct from Erdos1052Z11NearFifthSourceCandidates

private def compositeSource : ℕ := 1542886278886881624971442175

/-- Check each source window, allowing the known composite already eliminated
by the small-prime sieve. -/
private def sourceWindowCheck (d lo hi : ℕ) : Bool :=
  sixthSourceWindowEmpty d lo hi ||
    (sixthSourceWindowEmpty d lo (compositeSource - 1) &&
      sixthSourceWindowEmpty d compositeSource hi)

/-- Certify a gap in the core catalog and check all five earlier sources. -/
def seventhWindowEmpty (b c p q r s t gap lo hi : ℕ) : Bool :=
  seventhCoreGapOK b c gap lo hi &&
    [p, q, r, s, t].all fun d => sourceWindowCheck d lo hi

private theorem sixth_source_shape {d u : ℕ} (hd : 0 < d)
    (hu : u ∈ nearExactTenSixthSourceCandidates d) :
    ∃ a j : ℕ, 1 ≤ a ∧ a ≤ 29 ∧ j ≤ 8 ∧ u + 1 = 2 ^ a * 11 ^ j * d ∧
      passesSourceSieve u := by
  rw [nearExactTenSixthSourceCandidates, List.mem_toFinset] at hu
  obtain ⟨i, hi, hRest⟩ := List.mem_flatMap.mp hu
  obtain ⟨j, hj, hAt⟩ := List.mem_filterMap.mp hRest
  have hA := List.mem_range.mp hi
  have hJ := List.mem_range.mp hj
  simp only [sourceCandidateAt] at hAt
  split at hAt
  · rename_i hPass
    have hEq := Option.some.inj hAt
    refine ⟨i + 1, j, by omega, by omega, by omega, ?_, hEq ▸ hPass.2.2⟩
    have hProd : 1 ≤ 2 ^ (i + 1) * 11 ^ j * d :=
      Nat.succ_le_of_lt (by positivity)
    rw [← hEq, Nat.sub_add_cancel hProd]
  · contradiction

private theorem source_window_excludes {d lo hi u : ℕ} (hd : 0 < d)
    (hCheck : sourceWindowCheck d lo hi = true)
    (hSource : u ∈ nearExactTenSixthSourceCandidates d) (hlo : lo < u) : hi < u := by
  obtain ⟨a, j, ha, hA, hJ, hShape, hSieve⟩ := sixth_source_shape hd hSource
  simp only [sourceWindowCheck, Bool.or_eq_true, Bool.and_eq_true] at hCheck
  rcases hCheck with hRaw | ⟨hBefore, hAfter⟩
  · exact sixth_source_window_empty_of_shape hd hRaw ha hA hJ hShape hlo
  · have hBad : compositeSource.gcd smallPrimeProduct ≠ 1 := by decide +kernel
    have hNotComposite : u ≠ compositeSource := fun hEq => hBad (hEq ▸ hSieve.1)
    rcases lt_or_gt_of_ne hNotComposite with hBelow | hAbove
    · have hTooLarge := sixth_source_window_empty_of_shape hd hBefore ha hA hJ hShape hlo
      omega
    · exact sixth_source_window_empty_of_shape hd hAfter ha hA hJ hShape hAbove

/-- A sixth candidate above the lower endpoint also exceeds the upper endpoint
of a window certified for the seventh-minimum bound. -/
theorem seventh_window_empty_excludes {b c p q r s t u gap lo hi : ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hs : 0 < s) (ht : 0 < t)
    (hEmpty : seventhWindowEmpty b c p q r s t gap lo hi = true)
    (hCandidate : u ∈ nearExactTenSixthCandidates b c p q r s t)
    (hlo : lo < u) : hi < u := by
  simp only [seventhWindowEmpty, Bool.and_eq_true, List.all_eq_true] at hEmpty
  unfold nearExactTenSixthCandidates at hCandidate
  obtain ⟨hEligible, _, _, _, hNoClose, _⟩ := Finset.mem_filter.mp hCandidate
  rcases Finset.mem_union.mp hEligible with hMemCore | hMemSource
  · exact seventh_core_gap_excludes hb hc hEmpty.1 hMemCore hNoClose hlo
  · obtain ⟨d, hd, huSource⟩ := Finset.mem_biUnion.mp hMemSource
    have hdCases : d = p ∨ d = q ∨ d = r ∨ d = s ∨ d = t := by
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hd
    have hdList : d ∈ [p, q, r, s, t] := by
      simpa only [List.mem_cons, List.not_mem_nil, or_false] using hdCases
    have hdPos : 0 < d := by
      rcases hdCases with rfl | rfl | rfl | rfl | rfl <;> assumption
    exact source_window_excludes hdPos (hEmpty.2 d hdList) huSource hlo

end OMA.Erdos1052Z11NearExactTenSeventhWindowExclusion
