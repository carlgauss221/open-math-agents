import Erdos1052Z11FarLowerBinaryCatalog
import Erdos1052Z11FullBinarySophieBlocks
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarLowerBinarySophieBlocks

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarLowerBinaryCatalog
  (farLowerBinaryHalfIndices core45_far_lower_binary_catalog_and_bound)
open OMA.Erdos1052Z11SeedIndexDataBelow3778 (binaryHalvesBelow3778)
open OMA.Erdos1052Z11FullBinarySophieBlocks (newBinaryHalvesAtMostSixLarge)
open OMA.Erdos1052Z11BinarySeedBlocksBelow3778 (binary_seed_blocks_below_3778)
open OMA.Erdos1052Z11BinarySeedRemainingObstructions (core45_binary_blocks_composite_at_remaining_exception)
open private new_binary_rows from Erdos1052Z11FullBinarySophieBlocks
open private plusBlock minusBlock from Erdos1052Z11EarlyBinarySophieComposites
open private not_prime_of_fermat_check from Erdos1052Z11CompositeSeedBlocksThrough1294

set_option maxRecDepth 14000
set_option maxHeartbeats 5000000

private theorem lower_catalog_covered :
    farLowerBinaryHalfIndices.all
      (fun s => decide (s ∈ binaryHalvesBelow3778 ∨ s ∈ newBinaryHalvesAtMostSixLarge)) = true := by
  decide +kernel

/-- The normalized binary seed has two composite blocks at every retained
lower half-index in the far profiles. -/
theorem core45_binary_blocks_composite_of_far_lower_index {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hs : padicValNat 2 n / 2 ∈ farLowerBinaryHalfIndices) :
    ∃ A D : ℕ, A * D = (2 ^ padicValNat 2 n + 1) / 5 ∧
      1 < A ∧ 1 < D ∧ ¬ A.Prime ∧ ¬ D.Prime := by
  let s := padicValNat 2 n / 2
  have hm : padicValNat 2 n = 2 * s := by dsimp only [s]; omega
  rw [hm]
  have hIndex : s ∈ binaryHalvesBelow3778 ∨ s ∈ newBinaryHalvesAtMostSixLarge :=
    of_decide_eq_true (List.all_eq_true.mp lower_catalog_covered s hs)
  rcases hIndex with hOld | hNew
  · by_cases hExceptional : s = 3041 ∨ s = 5323
    · exact core45_binary_blocks_composite_at_remaining_exception h hS hm4 he4 hb hCore hm hExceptional
    obtain ⟨A, D, hProduct, hA, hD, _, hBoth⟩ :=
      binary_seed_blocks_below_3778 h hS hm4 he4 hb hCore hm hOld
    have hGood : s ≠ 3041 ∧ s ≠ 5323 :=
      ⟨fun hs => hExceptional (Or.inl hs), fun hs => hExceptional (Or.inr hs)⟩
    exact ⟨A, D, hProduct, hA, hD, hBoth hGood⟩
  · obtain ⟨hProduct, ⟨hA, hFermatA⟩, hD, hFermatD⟩ := new_binary_rows hNew
    have hNA := not_prime_of_fermat_check (by decide) hA hFermatA
    have hND := not_prime_of_fermat_check (by decide) hD hFermatD
    have hOne : (1 : ℕ) ≤ 3 := by decide
    exact ⟨plusBlock s, minusBlock s, hProduct, hOne.trans_lt hA, hOne.trans_lt hD, hNA, hND⟩

/-- At most eighteen exteriors in either far profile give two composite
normalized Sophie Germain blocks. -/
theorem core45_far_lower_binary_blocks_composite {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 18 → ∃ A D : ℕ, A * D = (2 ^ padicValNat 2 n + 1) / 5 ∧
      1 < A ∧ 1 < D ∧ ¬ A.Prime ∧ ¬ D.Prime := by
  intro P T hCount
  have hs := (core45_far_lower_binary_catalog_and_bound h hS hm4 he4 hb hCore hAbsent hCount).1
  exact core45_binary_blocks_composite_of_far_lower_index h hS hm4 he4 hb hCore hs

#print axioms core45_binary_blocks_composite_of_far_lower_index
#print axioms core45_far_lower_binary_blocks_composite

end OMA.Erdos1052Z11FarLowerBinarySophieBlocks
