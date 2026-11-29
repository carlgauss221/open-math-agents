import Erdos1052Z11SingleExteriorGapData
import Erdos1052Z11FarRootsAfterFirst
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SingleExteriorGapFirst

open OMA.Erdos1052Z11FarRootsAfterFirst (farFirsts)
open OMA.Erdos1052Z11SecondCoreSieve (secondCandidates)
open OMA.Erdos1052Z11SingleExteriorGapData (tripleGap)

set_option maxRecDepth 22000
set_option maxHeartbeats 6500000
set_option exponentiation.threshold 512

private abbrev firstBranch : ℕ := 57541523965341613

section
open private candidateList from Erdos1052Z11Core45FarSieveTable

private def firstList : List ℕ :=
  (candidateList firstBranch).filter (fun p => decide (p < 600000000000000000000))
end

private theorem firstList_toFinset : firstList.toFinset = farFirsts firstBranch := by
  decide +kernel

open private candidateList from Erdos1052Z11SecondCoreSieve

private def secondList : List ℕ := candidateList firstBranch

private def row (p : ℕ) : Bool :=
  secondList.all fun q =>
    if p < q ∧ q < 900000000000000000000 then
      secondList.all fun r =>
        if q < r ∧ r < 4000000000000000000000 then decide (tripleGap firstBranch p q r) else true
    else true

private theorem row_checked (i : Fin firstList.length) : row (firstList.get i) = true := by
  fin_cases i <;> decide +kernel

/-- The first core satisfies the adjacent-weight gap for all ordered triples in the exterior windows. -/
theorem first_gap_checks {p q r : ℕ}
    (hp : p ∈ farFirsts 57541523965341613) (hq : q ∈ secondCandidates 57541523965341613)
    (hr : r ∈ secondCandidates 57541523965341613) (hpq : p < q) (hqr : q < r)
    (hqHi : q < 900000000000000000000) (hrHi : r < 4000000000000000000000) :
    tripleGap 57541523965341613 p q r := by
  have hpList : p ∈ firstList := List.mem_toFinset.mp (firstList_toFinset.symm ▸ hp)
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hpList
  have hqList : q ∈ secondList := List.mem_toFinset.mp hq
  have hrList : r ∈ secondList := List.mem_toFinset.mp hr
  have hColumn := List.all_eq_true.mp (row_checked i) q hqList
  rw [if_pos ⟨hpq, hqHi⟩] at hColumn
  have hCell := List.all_eq_true.mp hColumn r hrList
  rw [if_pos ⟨hqr, hrHi⟩] at hCell
  exact of_decide_eq_true hCell

end OMA.Erdos1052Z11SingleExteriorGapFirst
