import Erdos1052Z11NearCoreOnlyCompositeElevenRows
import Erdos1052Z11NearNineCatalogData

namespace OMA.Erdos1052Z11NearTwoParentCompositeElevenRows

open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open OMA.Erdos1052Z11NearNineCatalogData (nearNinePrimeList)
open OMA.Erdos1052Z11NearCoreOnlyCompositeElevenRows (coreOnlyCompositeElevenCheck)

set_option maxRecDepth 30000
set_option maxHeartbeats 18000000

/-- The close primes and all catalogued parents below the two-parent cutoff. -/
def nearTwoParentCompositeElevenParents : List ℕ :=
  [25364273089539473407, 40509232342592651263] ++ nearNinePrimeList.take 212

private theorem near_nine_parents_below_cut :
    nearNinePrimeList.filter (fun p => decide (p < 2 * 10 ^ 25)) = nearNinePrimeList.take 212 := by
  decide +kernel

private theorem close_parent_membership :
    ∀ p ∈ closePrimes, p ∈ ([25364273089539473407, 40509232342592651263] : List ℕ) := by
  decide +kernel

theorem mem_near_two_parent_composite_eleven_parents {p : ℕ}
    (hp : p ∈ closePrimes ∨ p ∈ nearNinePrimeList) (hPos : p < 2 * 10 ^ 25) :
    p ∈ nearTwoParentCompositeElevenParents := by
  rcases hp with hClose | hCatalog
  · exact List.mem_append_left _ (close_parent_membership p hClose)
  · apply List.mem_append_right
    rw [← near_nine_parents_below_cut]
    exact List.mem_filter.mpr ⟨hCatalog, decide_eq_true hPos⟩

private def rowPartners (j p : ℕ) : List ℕ :=
  nearTwoParentCompositeElevenParents.filter fun q =>
    decide (p < q ∧ 2 * 11 ^ j * p * q ≤ 10 ^ 45 - 35)

private def rowFirstParents (j : ℕ) : List ℕ :=
  nearTwoParentCompositeElevenParents.filter fun p =>
    decide (2 * 11 ^ j * p * p ≤ 10 ^ 45 - 35)

private def twoParentRows (j : ℕ) : Bool :=
  (rowFirstParents j).all fun p =>
    (rowPartners j p).all fun q => coreOnlyCompositeElevenCheck (2 * 11 ^ j * p * q - 1)

private theorem two_parent_rows_zero : twoParentRows 0 = true := by
  decide +kernel

private theorem two_parent_rows_two : twoParentRows 2 = true := by
  decide +kernel

private theorem two_parent_rows_four : twoParentRows 4 = true := by
  decide +kernel

/-- Every fitting ordered pair passes the residue check for the three
possible even powers of eleven. -/
theorem near_two_parent_composite_eleven_check_of_mem {p q j : ℕ}
    (hp : p ∈ nearTwoParentCompositeElevenParents) (hq : q ∈ nearTwoParentCompositeElevenParents)
    (hOrder : p < q) (hj : j = 0 ∨ j = 2 ∨ j = 4) (hFit : 2 * 11 ^ j * p * q ≤ 10 ^ 45 - 35) :
    coreOnlyCompositeElevenCheck (2 * 11 ^ j * p * q - 1) = true := by
  have hpFit : 2 * 11 ^ j * p * p ≤ 10 ^ 45 - 35 :=
    (Nat.mul_le_mul_left _ hOrder.le).trans hFit
  have hpRow : p ∈ rowFirstParents j :=
    List.mem_filter.mpr ⟨hp, decide_eq_true hpFit⟩
  have hqRow : q ∈ rowPartners j p :=
    List.mem_filter.mpr ⟨hq, decide_eq_true ⟨hOrder, hFit⟩⟩
  have hRows : twoParentRows j = true := by
    rcases hj with rfl | rfl | rfl
    · exact two_parent_rows_zero
    · exact two_parent_rows_two
    · exact two_parent_rows_four
  exact List.all_eq_true.mp (List.all_eq_true.mp hRows p hpRow) q hqRow

#print axioms mem_near_two_parent_composite_eleven_parents
#print axioms near_two_parent_composite_eleven_check_of_mem

end OMA.Erdos1052Z11NearTwoParentCompositeElevenRows
