import Erdos1052Z11AtMostTenLargeAtTwenty
import Erdos1052Z11AtTwentyMixedExponentBounds
import Erdos1052Z11Core45SixLargeTwoNonseedPrefixBounds
import Erdos1052Z11Core45BinaryAtTwenty
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineNonseedWeightBudget

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11AtMostTenLargeAtTwenty (core45_nine_or_ten_large_profiles_at_twenty)
open OMA.Erdos1052Z11Core45SixLargeTwoNonseedPrefixBounds (core45_exterior_binary_weight_split)
open OMA.Erdos1052Z11Core45BinaryAtTwenty (core45_binary_half_ge_2657)
open private small_successor_sum_le from Erdos1052Z11AtTwentyMixedExponentBounds

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 13000000
set_option exponentiation.threshold 2200

/-- With nine large exteriors the ordinary binary weight outside the large
nonseed successors is bounded by (1448-|N|). -/
theorem core45_nine_nonseed_weight_budget {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ n.factorization 11)
    let w (p : ℕ) := padicValNat 2 (p + 1)
    T.card ≤ 20 → G.card = 9 →
      5314 ≤ m ∧ m + N.card ≤ 1448 + ∑ p ∈ N, w p := by
  intro P T G m N w hCount hNine
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  have hPrimeT (p : ℕ) (hp : p ∈ T) : p.Prime :=
    Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase
      (Finset.mem_of_mem_filter _ (Finset.mem_sdiff.mp hp).1))
  obtain ⟨_, _, hSCard, hSmall, _⟩ :=
    core45_nine_or_ten_large_profiles_at_twenty h hS hm4 he4 hb hCore hCount hNine.ge
  change S.card = 20 - G.card at hSCard
  change (∏ p ∈ S, p) ≤ 10 ^ (45 * (10 - G.card) + 271) at hSmall
  rw [hNine] at hSCard hSmall
  have hSmallWeight : (∑ p ∈ S, w p) ≤ 1060 :=
    small_successor_sum_le (size := 11) (by omega)
      (fun p hp => (hPrimeT p (Finset.mem_of_mem_filter _ hp)).pos) hSmall (by decide +kernel)
  have hBalance := core45_exterior_binary_weight_split h hS hm4 he4 hb hCore
  change m = (∑ p ∈ S, w p) + (G.card - N.card) + (∑ p ∈ N, w p) + 379 at hBalance
  have hNG : N ⊆ G := Finset.filter_subset _ _
  have hNCard := Finset.card_le_card hNG
  have hmHalf : 2657 ≤ m / 2 := core45_binary_half_ge_2657 h hS hm4 he4 hb hCore
  exact ⟨by omega, by omega⟩

#print axioms core45_nine_nonseed_weight_budget

end OMA.Erdos1052Z11NineNonseedWeightBudget
