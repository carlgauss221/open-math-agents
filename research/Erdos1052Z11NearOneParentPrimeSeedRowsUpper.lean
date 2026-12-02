import Erdos1052Z11NearOneParentPrimeSeedRowsUpperJ06
import Erdos1052Z11NearOneParentPrimeSeedRowsUpperJ08
import Erdos1052Z11NearOneParentPrimeSeedRowsUpperJ10J12
import Erdos1052Z11NearOneParentPrimeSeedRowsUpperJ14Onward

namespace OMA.Erdos1052Z11NearOneParentPrimeSeedRows

open OMA.Erdos1052Z11NearOneParentPrimeSeedRowsData (oneParentPrimeSeedRow)

/-- Every even power from six through forty-two passes the one-parent prime-seed check. -/
theorem one_parent_prime_seed_row_upper {j : ℕ} (hLo : 6 ≤ j) (hHi : j ≤ 42)
    (hEven : j % 2 = 0) : oneParentPrimeSeedRow j = true := by
  obtain ⟨i, hiLo, hiHi, hiEq⟩ : ∃ i : ℕ, 3 ≤ i ∧ i ≤ 21 ∧ j = 2 * i :=
    ⟨j / 2, by omega, by omega, by omega⟩
  rw [hiEq]
  interval_cases i
  · exact one_parent_prime_seed_row_06
  · exact one_parent_prime_seed_row_08
  · exact one_parent_prime_seed_row_10
  · exact one_parent_prime_seed_row_12
  · exact one_parent_prime_seed_row_14
  · exact one_parent_prime_seed_row_16
  · exact one_parent_prime_seed_row_18
  · exact one_parent_prime_seed_row_20
  · exact one_parent_prime_seed_row_22
  · exact one_parent_prime_seed_row_24
  · exact one_parent_prime_seed_row_26
  · exact one_parent_prime_seed_row_28
  · exact one_parent_prime_seed_row_30
  · exact one_parent_prime_seed_row_32
  · exact one_parent_prime_seed_row_34
  · exact one_parent_prime_seed_row_36
  · exact one_parent_prime_seed_row_38
  · exact one_parent_prime_seed_row_40
  · exact one_parent_prime_seed_row_42

#print axioms one_parent_prime_seed_row_upper

end OMA.Erdos1052Z11NearOneParentPrimeSeedRows
