import Erdos1052Z11NearTwoParentCompositeElevenRows
import Erdos1052Z11NearPrimeSeedsCheck
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearTwoParentPrimeSeedsRowsData

open OMA.Erdos1052Z11NearCoreOnlyCompositeElevenRows (coreOnlySmallDivisors)
open OMA.Erdos1052Z11NearPrimeSeedsCheck (nearPrimeSeedsCheck)
open OMA.Erdos1052Z11NearTwoParentCompositeElevenRows (nearTwoParentCompositeElevenParents)
open private rowFirstParents rowPartners from Erdos1052Z11NearTwoParentCompositeElevenRows

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

/-- Candidate successors from the ordered parent rows, filtered by a wheel. -/
def nearTwoParentPrimeSeedCandidates (j : ℕ) : List ℕ :=
  ((rowFirstParents j).flatMap fun p =>
    (rowPartners j p).map fun q => 2 * 11 ^ j * p * q - 1).filter fun x =>
      decide (Nat.gcd x coreOnlySmallDivisors.prod = 1 ∧ x % 4 = 1)

/-- First parents in the order of the geometric rows. -/
def nearTwoParentPrimeSeedRowParents (j : ℕ) : List ℕ := rowFirstParents j

/-- Candidates that pass the wheel for a fixed first parent. -/
def nearTwoParentPrimeSeedRowCandidates (j p : ℕ) : List ℕ :=
  ((rowPartners j p).map fun q => 2 * 11 ^ j * p * q - 1).filter fun x =>
    decide (Nat.gcd x coreOnlySmallDivisors.prod = 1 ∧ x % 4 = 1)

def nearTwoParentPrimeSeedRowCheck (j p : ℕ) : Bool :=
  (nearTwoParentPrimeSeedRowCandidates j p).all nearPrimeSeedsCheck

/-- Checking the rows separately covers the filtered list of all candidates. -/
theorem near_two_parent_prime_seed_rows_checked_of_parent_rows {j : ℕ}
    (hRows : (nearTwoParentPrimeSeedRowParents j).all (nearTwoParentPrimeSeedRowCheck j) = true) :
    (nearTwoParentPrimeSeedCandidates j).all nearPrimeSeedsCheck = true := by
  rw [nearTwoParentPrimeSeedCandidates, List.filter_flatMap, List.all_flatMap]
  exact hRows

/-- Membership in the old geometric rows implies coverage by the new residue check. -/
theorem near_two_parent_prime_seed_check_of_row {p q j : ℕ}
    (hRow : (nearTwoParentPrimeSeedCandidates j).all nearPrimeSeedsCheck = true)
    (hp : p ∈ nearTwoParentCompositeElevenParents) (hq : q ∈ nearTwoParentCompositeElevenParents)
    (hOrder : p < q) (hFit : 2 * 11 ^ j * p * q ≤ 10 ^ 45 - 35)
    (hCoprime : Nat.gcd (2 * 11 ^ j * p * q - 1) coreOnlySmallDivisors.prod = 1) :
    nearPrimeSeedsCheck (2 * 11 ^ j * p * q - 1) = true := by
  by_cases hMod : (2 * 11 ^ j * p * q - 1) % 4 = 1
  · have hBound : 2 * 11 ^ j * p * p ≤ 10 ^ 45 - 35 :=
      (Nat.mul_le_mul_left _ hOrder.le).trans hFit
    have hpRow : p ∈ rowFirstParents j :=
      List.mem_filter.mpr ⟨hp, decide_eq_true hBound⟩
    have hqRow : q ∈ rowPartners j p :=
      List.mem_filter.mpr ⟨hq, decide_eq_true ⟨hOrder,hFit⟩⟩
    have hMem : 2 * 11 ^ j * p * q - 1 ∈ nearTwoParentPrimeSeedCandidates j :=
      List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨p,hpRow,List.mem_map.mpr ⟨q,hqRow,rfl⟩⟩,
        decide_eq_true ⟨hCoprime,hMod⟩⟩
    exact List.all_eq_true.mp hRow _ hMem
  · exact if_neg hMod

#print axioms near_two_parent_prime_seed_rows_checked_of_parent_rows
#print axioms near_two_parent_prime_seed_check_of_row

end OMA.Erdos1052Z11NearTwoParentPrimeSeedsRowsData
