import Erdos1052Z11FarBinarySupportAt2362
import Erdos1052Z11SophieBlocksAt2657And2659
import Erdos1052Z11SophieBlockPairs
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarBinarySophiePairsAt2362

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarBinarySupportAt2362 (core45_far_binary_support_counts_at_2362)
open OMA.Erdos1052Z11SingleNonseedSeedCountsAt2362 (core45_single_large_nonseed_binary_halves_at_2362)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11SophieBlocksAt2657And2659 (sophie_normalized_blocks_at_2657_and_2659)
open OMA.Erdos1052Z11SophieBlockPairs (sophie_block_pairs_of_one_small)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private plusBlock minusBlock from Erdos1052Z11EarlyBinarySophieComposites

set_option maxRecDepth 16000

/-- The two normalized binary blocks are both semiprime. The partner of the
unique small binary seed prime exceeds 10^754. -/
theorem core45_far_binary_sophie_pairs_at_2362 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) (he : n.factorization 11 = 2362) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    let X := (2 ^ m + 1) / 5
    let A := plusBlock (m / 2)
    let D := minusBlock (m / 2)
    T.card ≤ 20 → G.card = 6 → N.card = 1 →
      ∃ x ∈ T, ∃ u ∈ T, ∃ v ∈ T, ∃ z ∈ T,
        x ≤ 10 ^ 45 ∧ x ∣ X ∧ 10 ^ 754 < u ∧ 10 ^ 45 < v ∧ v < z ∧ 10 ^ 399 < z ∧
        ({x, u, v, z} : Finset ℕ).card = 4 ∧ T.filter (fun p => p ∣ X) = {x, u, v, z} ∧
        ((A = x * u ∧ D = v * z) ∨ (D = x * u ∧ A = v * z)) := by
  intro P T G m e N X A D hCount hG hN
  change m % 4 = 2 at hm4
  have hm : 2 * (m / 2) = m := by omega
  have hHalf : m / 2 = 2657 ∨ m / 2 = 2659 :=
    core45_single_large_nonseed_binary_halves_at_2362 h hS hm4 he4 hb hCore he hCount hG hN
  obtain ⟨hProd, hA, hD, hANonprime, hDNonprime⟩ :=
    sophie_normalized_blocks_at_2657_and_2659 hHalf
  change A * D = (2 ^ (2 * (m / 2)) + 1) / 5 at hProd
  rw [hm] at hProd
  obtain ⟨hP, _, _⟩ := balance_of_n_with_core h hS hb hCore
  have hPrime (p : ℕ) (hp : p ∈ T) : p.Prime := (hP p (Finset.mem_sdiff.mp hp).1).1
  have hDvd : X ∣ ∏ p ∈ T, p :=
    (dvd_mul_right X ((1 + 11 ^ e) / 122)).trans
      (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).1
  obtain ⟨hSupport, hSmall⟩ :=
    core45_far_binary_support_counts_at_2362 h hS hm4 he4 hb hCore hAbsent he hCount hG hN
  exact sophie_block_pairs_of_one_small hPrime hDvd hProd hANonprime hDNonprime hA hD hSupport hSmall

#print axioms core45_far_binary_sophie_pairs_at_2362

end OMA.Erdos1052Z11FarBinarySophiePairsAt2362
