import Erdos1052Z11NearEighteenBinaryHalfCatalog
import Erdos1052Z11FarLowerBinarySophieBlocks
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearEarlySophieBlocks

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11FarLowerBinaryCatalog (farLowerBinaryHalfIndices)
open OMA.Erdos1052Z11FullBinarySophieBlocks (newBinaryHalvesAtMostSixLarge)
open OMA.Erdos1052Z11FarLowerBinarySophieBlocks (core45_binary_blocks_composite_of_far_lower_index)
open private earlyBinaryHalfIndices from Erdos1052Z11NearEighteenBinaryHalfCatalog
open private new_binary_rows from Erdos1052Z11FullBinarySophieBlocks
open private plusBlock minusBlock from Erdos1052Z11EarlyBinarySophieComposites
open private not_prime_of_fermat_check from Erdos1052Z11CompositeSeedBlocksThrough1294

set_option maxRecDepth 17000
set_option maxHeartbeats 4500000

private theorem early_covered : earlyBinaryHalfIndices.all
    (fun s => decide (s ∈ farLowerBinaryHalfIndices ∨ s ∈ newBinaryHalvesAtMostSixLarge)) = true := by
  decide +kernel

/-- The earlier binary half-indices reuse the certified composite Sophie blocks. -/
theorem core45_binary_blocks_composite_of_near_early_index {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hs : padicValNat 2 n / 2 ∈ earlyBinaryHalfIndices) :
    ∃ A D : ℕ, A * D = (2 ^ padicValNat 2 n + 1) / 5 ∧
      1 < A ∧ 1 < D ∧ ¬ A.Prime ∧ ¬ D.Prime := by
  rcases of_decide_eq_true (List.all_eq_true.mp early_covered _ hs) with hFar | hNew
  · exact core45_binary_blocks_composite_of_far_lower_index h hS hm4 he4 hb hCore hFar
  let s := padicValNat 2 n / 2
  have hm : padicValNat 2 n = 2 * s := by dsimp only [s]; omega
  rw [hm]
  obtain ⟨hProduct, ⟨hA, hFermatA⟩, hD, hFermatD⟩ := new_binary_rows hNew
  have hNA := not_prime_of_fermat_check (by decide) hA hFermatA
  have hND := not_prime_of_fermat_check (by decide) hD hFermatD
  have hOne : (1 : ℕ) ≤ 3 := by decide
  exact ⟨plusBlock s, minusBlock s, hProduct, hOne.trans_lt hA, hOne.trans_lt hD, hNA, hND⟩

#print axioms core45_binary_blocks_composite_of_near_early_index

end OMA.Erdos1052Z11NearEarlySophieBlocks
