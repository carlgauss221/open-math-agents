import Erdos1052Z11EarlyBinarySophieComposites
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SophieBlocksAt2657And2659

open private plusBlock minusBlock row_checks not_prime_of_block_check
  from Erdos1052Z11EarlyBinarySophieComposites

set_option exponentiation.threshold 6800

/-- At either half-index both normalized Sophie Germain factors are
composite and exceed the stronger size bound. -/
theorem sophie_normalized_blocks_at_2657_and_2659 {i : ℕ}
    (hi : i = 2657 ∨ i = 2659) :
    plusBlock i * minusBlock i = (2 ^ (2 * i) + 1) / 5 ∧
      10 ^ 799 < plusBlock i ∧ 10 ^ 799 < minusBlock i ∧
        ¬ (plusBlock i).Prime ∧ ¬ (minusBlock i).Prime := by
  have hSizes : 10 ^ 799 < plusBlock i ∧ 10 ^ 799 < minusBlock i := by
    rcases hi with rfl | rfl <;> decide +kernel
  have hEarly : i ∈ ({2557, 2591, 2657, 2659, 2897, 2971, 3011, 3041, 3083, 3217, 3251} : Finset ℕ) ∧
      i ≠ 3041 := by
    rcases hi with rfl | rfl <;> decide +kernel
  obtain ⟨hProd, hPlus, hMinus⟩ := row_checks hEarly.1 hEarly.2
  exact ⟨hProd, hSizes.1, hSizes.2, not_prime_of_block_check hPlus, not_prime_of_block_check hMinus⟩

#print axioms sophie_normalized_blocks_at_2657_and_2659

end OMA.Erdos1052Z11SophieBlocksAt2657And2659
