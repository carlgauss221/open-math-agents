import Erdos1052Z11NearExactTenSourceWindow
import Erdos1052Z11NearFifthCandidateCases
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearExactTenSixthWindowExclusion

open OMA.Erdos1052Z11NearExactTenSourceWindow (sourceWindowEmpty source_window_empty_of_shape)
open OMA.Erdos1052Z11NearEightCandidates (nearEightCoreList nearEightCoreCandidates)
open OMA.Erdos1052Z11NearFifthCoreCandidates (nearFifthHighCoreList nearFifthHighCoreCandidates)
open OMA.Erdos1052Z11NearFifthCandidateCases (nearFifthCandidates)
open OMA.Erdos1052Z11NearFifthSourceCandidates (nearFifthSourceCandidates)
open private sourceCandidateAt from Erdos1052Z11NearFifthSourceCandidates

/-- Check that no core candidate or raw source shape lies in (lo, hi]. -/
def fifthWindowEmpty (b c p q r s lo hi : ℕ) : Bool :=
  ((nearEightCoreList b c 4 ++ nearFifthHighCoreList b c).all fun x =>
    decide (x ≤ lo ∨ hi < x)) &&
  [p, q, r, s].all fun d => sourceWindowEmpty d lo hi

private theorem fifth_source_shape {d t : ℕ} (hd : 0 < d)
    (ht : t ∈ nearFifthSourceCandidates d) :
    ∃ a j : ℕ, 1 ≤ a ∧ a ≤ 25 ∧ j ≤ 7 ∧ t + 1 = 2 ^ a * 11 ^ j * d := by
  rw [nearFifthSourceCandidates, List.mem_toFinset] at ht
  obtain ⟨i, hi, hRest⟩ := List.mem_flatMap.mp ht
  obtain ⟨j, hj, hAt⟩ := List.mem_filterMap.mp hRest
  have hA := List.mem_range.mp hi
  have hJ := List.mem_range.mp hj
  simp only [sourceCandidateAt] at hAt
  split at hAt
  · have hEq := Option.some.inj hAt
    refine ⟨i + 1, j, by omega, by omega, by omega, ?_⟩
    have hProd : 1 ≤ 2 ^ (i + 1) * 11 ^ j * d :=
      Nat.succ_le_of_lt (by positivity)
    rw [← hEq, Nat.sub_add_cancel hProd]
  · contradiction

/-- A fifth candidate strictly above the lower endpoint of a certified empty
window also exceeds its upper endpoint. -/
theorem fifth_window_empty_excludes {b c p q r s t lo hi : ℕ}
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hs : 0 < s)
    (hEmpty : fifthWindowEmpty b c p q r s lo hi = true)
    (hCandidate : t ∈ nearFifthCandidates b c p q r s)
    (hlo : lo < t) : hi < t := by
  simp only [fifthWindowEmpty, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hEmpty
  have ht : t ∈ (nearEightCoreCandidates b c 4 ∪ nearFifthHighCoreCandidates b c) ∪
      ({p, q, r, s} : Finset ℕ).biUnion nearFifthSourceCandidates := by
    unfold nearFifthCandidates at hCandidate
    exact (Finset.mem_filter.mp hCandidate).1
  rcases Finset.mem_union.mp ht with hCore | hSource
  · have hList : t ∈ nearEightCoreList b c 4 ++ nearFifthHighCoreList b c := by
      apply List.mem_append.mpr
      rcases Finset.mem_union.mp hCore with hLow | hHigh
      · exact Or.inl (List.mem_toFinset.mp hLow)
      · exact Or.inr (List.mem_toFinset.mp hHigh)
    exact (hEmpty.1 t hList).resolve_left (not_le_of_gt hlo)
  · obtain ⟨d, hd, htSource⟩ := Finset.mem_biUnion.mp hSource
    have hdCases : d = p ∨ d = q ∨ d = r ∨ d = s := by
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hd
    have hdList : d ∈ [p, q, r, s] := by
      simpa only [List.mem_cons, List.not_mem_nil, or_false] using hdCases
    have hdPos : 0 < d := by
      rcases hdCases with rfl | rfl | rfl | rfl <;> assumption
    obtain ⟨a, j, ha, hA, hJ, hShape⟩ := fifth_source_shape hdPos htSource
    exact source_window_empty_of_shape hdPos (hEmpty.2 d hdList) ha hA hJ hShape hlo

end OMA.Erdos1052Z11NearExactTenSixthWindowExclusion
