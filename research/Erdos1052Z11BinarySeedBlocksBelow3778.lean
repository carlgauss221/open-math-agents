import Erdos1052Z11BinarySeedBlocksBelow3778Part1
import Erdos1052Z11BinarySeedBlocksBelow3778Part2
import Erdos1052Z11BinarySeedBlocksBelow3778Part3
import Erdos1052Z11BinarySeedBlocksBelow3778Part4
import Erdos1052Z11BinarySeedBlocksBelow3778Part5
import Erdos1052Z11BinarySeedBlocksBelow3242
import Erdos1052Z11BinarySeedAt5147Obstruction
import Erdos1052Z11SeedIndexDataBelow3778
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11BinarySeedBlocksBelow3778

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11BinarySeedAt5147Obstruction (core45_binary_blocks_composite_at_5147)
open OMA.Erdos1052Z11BinarySeedBlocksBelow3242 (binary_seed_blocks_below_3242)
open OMA.Erdos1052Z11SeedIndexDataBelow3242 (binaryHalvesBelow3242)
open OMA.Erdos1052Z11SeedIndexDataBelow3778 (additionalBinaryHalvesBelow3778 binaryHalvesBelow3778)
open OMA.Erdos1052Z11BinarySeedBlocksBelow3778Data
open private plusBlock minusBlock from Erdos1052Z11EarlyBinarySophieComposites
open private FermatCheck not_prime_of_fermat_check from Erdos1052Z11CompositeSeedBlocksThrough1294

set_option maxRecDepth 34000
set_option maxHeartbeats 23000000
set_option exponentiation.threshold 20000

private theorem additional_binary_rows {s : ℕ} (hs : s ∈ additionalBinaryHalvesBelow3778) :
    BinarySeedBlockCheck s := by
  simp only [additionalBinaryHalvesBelow3778, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [binary_row_9403, binary_row_9419, binary_row_9473, binary_row_9497,
    binary_row_9539, binary_row_9697, binary_row_9769, binary_row_9817, binary_row_9851,
    binary_row_9859, binary_row_9907, binary_row_10193, binary_row_10513]

/-- Only half-indices 3041 and 5323 remain exceptions to the
two-composite-block bound under the two core hypotheses. -/
theorem binary_seed_blocks_below_3778 {n b s : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hm : padicValNat 2 n = 2 * s) (hs : s ∈ binaryHalvesBelow3778) :
    ∃ A D : ℕ, A * D = (2 ^ (2 * s) + 1) / 5 ∧ 1 < A ∧ 1 < D ∧
      (¬ A.Prime ∨ ¬ D.Prime) ∧
      ((s ≠ 3041 ∧ s ≠ 5323) → ¬ A.Prime ∧ ¬ D.Prime) := by
  by_cases h5147 : s = 5147
  · subst s
    obtain ⟨A, D, hProd, hA, hD, hNA, hND⟩ :=
      core45_binary_blocks_composite_at_5147 h hS hm4 he4 hb hCore hm
    exact ⟨A, D, hProd, hA, hD, Or.inl hNA, fun _ => ⟨hNA, hND⟩⟩
  change s ∈ binaryHalvesBelow3242 ++ additionalBinaryHalvesBelow3778 at hs
  rcases List.mem_append.mp hs with hOld | hNew
  · have hHalf : padicValNat 2 n / 2 = s := by omega
    obtain ⟨A, D, hProd, hA, hD, hOne, hBoth⟩ :=
      binary_seed_blocks_below_3242 hm4 (hHalf.symm ▸ hOld)
    rw [hm] at hProd
    rw [hHalf] at hBoth
    exact ⟨A, D, hProd, hA, hD, hOne, fun hGood => hBoth ⟨hGood.1, h5147, hGood.2⟩⟩
  · obtain ⟨hProd, ⟨hA, hACheck⟩, hD, hDCheck⟩ := additional_binary_rows hNew
    have hAComposite := not_prime_of_fermat_check (by decide) hA hACheck
    have hDComposite := not_prime_of_fermat_check (by decide) hD hDCheck
    have hOne : (1 : ℕ) ≤ 3 := by decide
    exact ⟨plusBlock s, minusBlock s, hProd, hOne.trans_lt hA, hOne.trans_lt hD,
      Or.inl hAComposite, fun _ => ⟨hAComposite, hDComposite⟩⟩

#print axioms binary_seed_blocks_below_3778

end OMA.Erdos1052Z11BinarySeedBlocksBelow3778
