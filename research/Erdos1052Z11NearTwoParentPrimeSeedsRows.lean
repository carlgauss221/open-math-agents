import Erdos1052Z11NearTwoParentPrimeSeedsRowsZeroHead
import Erdos1052Z11NearTwoParentPrimeSeedsRowsZeroTail
import Erdos1052Z11NearTwoParentPrimeSeedsRowsShort

namespace OMA.Erdos1052Z11NearTwoParentPrimeSeedsRows

open OMA.Erdos1052Z11NearCoreOnlyPrimeSeedsData (all_of_take_and_drop)
open OMA.Erdos1052Z11NearPrimeSeedsCheck (nearPrimeSeedsCheck)
open OMA.Erdos1052Z11NearTwoParentPrimeSeedsRowsData

/-- Every fitting two-parent candidate passes both prime-seed checks. -/
theorem near_two_parent_prime_seed_rows_checked (j : ℕ) (hj : j = 0 ∨ j = 2 ∨ j = 4) :
    (nearTwoParentPrimeSeedCandidates j).all nearPrimeSeedsCheck = true := by
  apply near_two_parent_prime_seed_rows_checked_of_parent_rows
  rcases hj with rfl | rfl | rfl
  · exact all_of_take_and_drop near_two_parent_prime_seed_rows_zero_head
      near_two_parent_prime_seed_rows_zero_tail
  · exact near_two_parent_prime_seed_rows_two
  · exact near_two_parent_prime_seed_rows_four

#print axioms near_two_parent_prime_seed_rows_checked

end OMA.Erdos1052Z11NearTwoParentPrimeSeedsRows
