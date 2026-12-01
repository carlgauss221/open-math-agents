import Erdos1052Z11NearNoSmallSeedAtEighteen
import Erdos1052Z11NearEighteenNonseedWeight
import Erdos1052Z11NearEighteenLargeSeedProducts

namespace OMA.Erdos1052Z11NearEighteenSeedPartition

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NearSevenLargeAtEighteen (core45_near_seven_large_at_eighteen)
open OMA.Erdos1052Z11NearNoSmallSeedAtEighteen (core45_near_small_avoid_both_seeds_at_eighteen)
open OMA.Erdos1052Z11NearEighteenSeedSupport (core45_near_support_and_binary_budget_at_eighteen)
open OMA.Erdos1052Z11NearEighteenNonseedWeight
  (core45_near_small_successor_weight_le_725 core45_near_nonseed_budget_at_seven_large
    core45_near_nonseed_weight_ge_975)
open OMA.Erdos1052Z11NearEighteenLargeSeedProducts
  (core45_large_seed_products_of_small_avoid core45_near_four_nonseeds_seed_counts
    core45_near_eleven_seed_prime_of_four_nonseeds)

/-- Exact seed products and a binary valuation budget for the four close profiles. -/
theorem core45_near_seed_partition_at_eighteen {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let X := (2 ^ m + 1) / 5
    let Y := (1 + 11 ^ e) / 122
    let B := G.filter (fun p => p ∣ X)
    let E := G.filter (fun p => p ∣ Y)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    let w (p : ℕ) := padicValNat 2 (p + 1)
    T.card ≤ 18 →
      S.card = 11 ∧ G.card = 7 ∧ (∑ p ∈ S, w p) ≤ 725 ∧
      (∏ p ∈ B,p) = X ∧ (∏ p ∈ E,p) = Y ∧
      2 ≤ B.card ∧ 1 ≤ E.card ∧ B.card + E.card + N.card = 7 ∧
      N.Nonempty ∧ N.card ≤ 4 ∧ m + N.card ≤ 1111 + ∑ p ∈ N, w p ∧
      (∃ r ∈ N, 975 ≤ w r) ∧
      (N.card = 4 → B.card = 2 ∧ E.card = 1 ∧ Y.Prime ∧ (e / 2).Prime) := by
  intro P T S G m e X Y B E N w hCount
  have hG : G.card = 7 := core45_near_seven_large_at_eighteen h hS hm4 he4 hb hCore hc hcD hCount
  have hNoSmall := core45_near_small_avoid_both_seeds_at_eighteen h hS hm4 he4 hb hCore hc hcD hCount
  obtain ⟨hSCard,hSW⟩ := core45_near_small_successor_weight_le_725 h hS hm4 he4 hb hCore hc hcD hCount hG
  obtain ⟨hX,hY⟩ := core45_large_seed_products_of_small_avoid h hS hm4 he4 hb hCore hNoSmall
  obtain ⟨hPart,hBE,hBN,hEN,hBCard,hECard,_,_,_,_,_,_,_⟩ :=
    core45_near_support_and_binary_budget_at_eighteen h hS hm4 he4 hb hCore hc hcD hCount
  change G = (B ∪ E) ∪ N at hPart
  have hCard : B.card + E.card + N.card = 7 := by
    rw [← Finset.card_union_of_disjoint hBE,
      ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hBN,hEN⟩), ← hPart]
    exact hG
  obtain ⟨hN,hNCard,hBudget⟩ := core45_near_nonseed_budget_at_seven_large h hS hm4 he4 hb hCore hc hcD hCount hG
  have hHeavy := core45_near_nonseed_weight_ge_975 h hS hm4 he4 hb hCore hc hcD hCount hG
  refine ⟨hSCard,hG,hSW,hX,hY,hBCard,hECard,hCard,hN,hNCard,hBudget,hHeavy,?_⟩
  intro hFour
  obtain ⟨hBB,hEE⟩ := core45_near_four_nonseeds_seed_counts h hS hm4 he4 hb hCore hc hcD hCount hG hFour
  obtain ⟨hYPrime,htPrime⟩ :=
    core45_near_eleven_seed_prime_of_four_nonseeds h hS hm4 he4 hb hCore hc hcD hCount hG hFour hNoSmall
  exact ⟨hBB,hEE,hYPrime,htPrime⟩

#print axioms core45_near_seed_partition_at_eighteen

end OMA.Erdos1052Z11NearEighteenSeedPartition
