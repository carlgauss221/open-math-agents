import Erdos1052Z11SophieSourceBudget
import Erdos1052Z11SophieBlocksAt2657And2659
import Erdos1052Z11Binary7522Blocks

namespace OMA.Erdos1052Z11SophieSourceBudget

open OMA.Erdos1052Z11SophieBlocksAt2657And2659 (sophie_normalized_blocks_at_2657_and_2659)
open OMA.Erdos1052Z11Binary7522Blocks (binary7522Plus binary7522Minus binary7522_sophie_blocks)

set_option exponentiation.threshold 9000

/-- Both normalized blocks are composite and large at the three binary exponents. -/
theorem normalized_blocks_at_three_exponents {m : ℕ}
    (hm : m = 5314 ∨ m = 5318 ∨ m = 7522) :
    block m false * block m true = (2 ^ m + 1) / 5 ∧
      10 ^ 799 < block m false ∧ 10 ^ 799 < block m true ∧
      ¬ (block m false).Prime ∧ ¬ (block m true).Prime := by
  rcases or_assoc.mpr hm with hm | rfl
  · have hHalf : m / 2 = 2657 ∨ m / 2 = 2659 := by omega
    obtain ⟨hProduct, hPlus, hMinus, hNotPlus, hNotMinus⟩ :=
      sophie_normalized_blocks_at_2657_and_2659 hHalf
    change block m false * block m true = (2 ^ (2 * (m / 2)) + 1) / 5 at hProduct
    rw [show 2 * (m / 2) = m by omega] at hProduct
    exact ⟨hProduct, hPlus, hMinus, hNotPlus, hNotMinus⟩
  · have hPlus : block 7522 false = binary7522Plus := by decide +kernel
    have hMinus : block 7522 true = binary7522Minus := by decide +kernel
    obtain ⟨hProduct, _, _, hNotPlus, hNotMinus⟩ := binary7522_sophie_blocks
    exact ⟨by rw [hPlus, hMinus, hProduct], by decide +kernel, by decide +kernel,
      hPlus.symm ▸ hNotPlus, hMinus.symm ▸ hNotMinus⟩

#print axioms normalized_blocks_at_three_exponents

end OMA.Erdos1052Z11SophieSourceBudget
