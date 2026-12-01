import Erdos1052Z11ExcludeAtMostSixLarge
import Erdos1052Z11FarTenSmallOfSevenLarge
import Erdos1052Z11NearTenPrefixValuationBounds

namespace OMA.Erdos1052Z11SevenOrEightLarge

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991
  (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11ExcludeAtMostSixLarge (core45_at_least_seven_large_at_eighteen)
open OMA.Erdos1052Z11FarTenSmallOfSevenLarge (core45_far_ten_small_of_seven_large)
open OMA.Erdos1052Z11NearTenPrefixValuationBounds (core45_near_ten_small_prefix_weight_le_584)

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

/-- At most eighteen exteriors leave seven or eight large primes. With
eight, the ten-prime small prefix accounts for the entire small support. -/
theorem core45_seven_or_eight_large_at_eighteen {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 18 → 7 ≤ G.card ∧ G.card ≤ 8 ∧
      (G.card = 8 → S.card = 10 ∧ (∑ p ∈ S, padicValNat 2 (p + 1)) ≤ 806) := by
  intro P T S G hCount
  have hSeven := core45_at_least_seven_large_at_eighteen h hS hm4 he4 hb hCore hCount
  change 7 ≤ G.card at hSeven
  have hSplit : S.card + G.card = T.card := by
    simpa only [S, G, not_le] using
      Finset.card_filter_add_card_filter_not (s := T) (fun p => p ≤ (10 : ℕ) ^ 45)
  have hPrefix : ∃ U ⊆ S, U.card = 10 ∧ (∑ p ∈ U, padicValNat 2 (p + 1)) ≤ 806 := by
    by_cases hClose : ∃ c ∈ closePrimes, c ∣ n
    · obtain ⟨c, hc, hcDvd⟩ := hClose
      obtain ⟨U, hU, hCard, hWeight, _⟩ :=
        core45_near_ten_small_prefix_weight_le_584 h hS hm4 he4 hb hCore hc hcDvd hCount
      exact ⟨U, hU, hCard, hWeight.trans (by decide)⟩
    · have hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n :=
        fun c hc hcDvd => hClose ⟨c, hc, hcDvd⟩
      obtain ⟨_, U, hU, hCard, hShort, hWeight⟩ :=
        core45_far_ten_small_of_seven_large h hS hm4 he4 hb hCore hAbsent hCount hSeven
      refine ⟨U, ?_, hCard, hWeight⟩
      intro p hp
      exact Finset.mem_filter.mpr ⟨hU hp, (hShort p hp).le.trans (by decide)⟩
  obtain ⟨U, hU, hCard, hWeight⟩ := hPrefix
  have hCardLe := Finset.card_le_card hU
  refine ⟨hSeven, by omega, fun hEight => ?_⟩
  have hSmallCard : S.card = 10 := by omega
  have hSmall : U = S := Finset.eq_of_subset_of_card_le hU (by omega)
  exact ⟨hSmallCard, hSmall ▸ hWeight⟩

#print axioms core45_seven_or_eight_large_at_eighteen

end OMA.Erdos1052Z11SevenOrEightLarge
