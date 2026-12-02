import Erdos1052Z11NearOneParentPrimeSeedRowsZero
import Erdos1052Z11NearOneParentPrimeSeedRowsTwoFour
import Erdos1052Z11NearOneParentPrimeSeedRowsUpper

namespace OMA.Erdos1052Z11NearOneParentPrimeSeedRows

open OMA.Erdos1052Z11NearOneParentPrimeSeedRowsData (oneParentPrimeSeedRow)

/-- The one-parent rows are checked for every allowed power of eleven. -/
theorem near_one_parent_prime_seed_row_checked {j : ℕ} (hj : j ≤ 42) (hEven : j % 2 = 0) :
    oneParentPrimeSeedRow j = true := by
  by_cases hHigh : 6 ≤ j
  · exact one_parent_prime_seed_row_upper hHigh hj hEven
  · have hCases : j = 0 ∨ j = 2 ∨ j = 4 := by omega
    rcases hCases with rfl | rfl | rfl
    · exact one_parent_prime_seed_row_zero
    · exact one_parent_prime_seed_row_two
    · exact one_parent_prime_seed_row_four

#print axioms near_one_parent_prime_seed_row_checked

end OMA.Erdos1052Z11NearOneParentPrimeSeedRows
