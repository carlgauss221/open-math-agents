import Erdos1052Z11NineNearSixSmallWeight
import Erdos1052Z11NineNearCatalogSmallWeights
import Erdos1052Z11NineNearSmallWeightSum
import Erdos1052Z11SmallSuccessorWeight141
import Erdos1052Z11BinaryHalfModEight

namespace OMA.Erdos1052Z11NineNearSmallWeight725

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991 closePrimes)
open OMA.Erdos1052Z11NineNearSixSmallWeight (core45_near_nine_six_small_successor_weight_le_285)
open OMA.Erdos1052Z11NineNearCatalogSmallWeights (core45_near_nine_catalog_small_weights)
open OMA.Erdos1052Z11NineNearSmallWeightSum (nine_near_small_weight_sum)
open OMA.Erdos1052Z11SmallSuccessorWeight141 (small_successor_weight_le_141)
open OMA.Erdos1052Z11BinaryHalfModEight (core45_exterior_mod_three)

set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000

/-- The seven-prime and ten-prime certificates together bound the small
successor weights in the near nine-large profile. -/
theorem core45_near_nine_small_successor_weight_le_725 {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 20 → G.card = 9 → (∑ p ∈ S, padicValNat 2 (p + 1)) ≤ 725 := by
  intro P T S G hCount hNine
  let w (p : ℕ) := padicValNat 2 (p + 1)
  have hPart : S.card + G.card = T.card := by
    simpa only [S, G, not_le] using Finset.card_filter_add_card_filter_not (s := T)
      (fun p => p ≤ (10 : ℕ) ^ 45)
  have hSCard : S.card ≤ 11 := by omega
  obtain ⟨V, hVS, hVCard, hVSum⟩ := core45_near_nine_six_small_successor_weight_le_285
    h hS hm4 he4 hb hCore hc hcD hCount hNine
  obtain ⟨U, W, hUS, hWU, hUCard, hWCard, hWWeight, hUWeight⟩ :=
    core45_near_nine_catalog_small_weights h hS hm4 he4 hb hCore hc hcD hCount hNine
  have hSWeight (p : ℕ) (hp : p ∈ S) : w p ≤ 141 := by
    obtain ⟨hpT, hpHi⟩ := Finset.mem_filter.mp hp
    have hpP := (Finset.mem_sdiff.mp hpT).1
    have hpPrime := Nat.prime_of_mem_primeFactors
      (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ hpP))
    exact small_successor_weight_le_141 hpPrime (core45_exterior_mod_three h hS hm4 hb hCore p hpT) hpHi
  exact nine_near_small_weight_sum hSCard hVS hVCard hVSum hUS hUCard hWU hWCard
    hWWeight hUWeight hSWeight

#print axioms core45_near_nine_small_successor_weight_le_725

end OMA.Erdos1052Z11NineNearSmallWeight725
