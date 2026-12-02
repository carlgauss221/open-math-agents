import Erdos1052Z11CompositeSeedBlocksThrough1294
import Batteries.Tactic.OpenPrivate

/-! The two normalized Sophie Germain factors of the binary seed at exponent 7522. -/

namespace OMA.Erdos1052Z11Binary7522Blocks

open private plusBlock minusBlock from Erdos1052Z11EarlyBinarySophieComposites
open private additional_binary_rows not_prime_of_fermat_check
  from Erdos1052Z11CompositeSeedBlocksThrough1294

set_option exponentiation.threshold 10000

def binary7522Plus : ℕ := (2 ^ 3761 + 2 ^ 1881 + 1) / 5

def binary7522Minus : ℕ := 2 ^ 3761 - 2 ^ 1881 + 1

private theorem plusBlock_eq : plusBlock 3761 = binary7522Plus := by
  decide +kernel

private theorem minusBlock_eq : minusBlock 3761 = binary7522Minus := by
  decide +kernel

/-- The normalized binary seed is the product of two composite Sophie factors,
each larger than the product bound for fourteen small exterior primes. -/
theorem binary7522_sophie_blocks :
    binary7522Plus * binary7522Minus = (2 ^ 7522 + 1) / 5 ∧
      10 ^ 630 < binary7522Plus ∧ 10 ^ 630 < binary7522Minus ∧
      ¬ binary7522Plus.Prime ∧ ¬ binary7522Minus.Prime := by
  obtain ⟨hProduct, ⟨hPlusSize, hPlusCheck⟩, ⟨hMinusSize, hMinusCheck⟩⟩ :=
    additional_binary_rows (s := 3761) (by decide +kernel)
  have hThree : (3 : ℕ) ≤ 10 ^ 361 := by decide +kernel
  refine ⟨?_, by decide +kernel, by decide +kernel, ?_, ?_⟩
  · rw [← plusBlock_eq, ← minusBlock_eq]
    exact hProduct
  · rw [← plusBlock_eq]
    exact not_prime_of_fermat_check (by decide) (hThree.trans_lt hPlusSize) hPlusCheck
  · rw [← minusBlock_eq]
    exact not_prime_of_fermat_check (by decide) (hThree.trans_lt hMinusSize) hMinusCheck

#print axioms binary7522_sophie_blocks

end OMA.Erdos1052Z11Binary7522Blocks
