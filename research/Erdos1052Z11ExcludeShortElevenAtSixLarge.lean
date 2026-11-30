import Erdos1052Z11ShortElevenSmallWeightClosure
import Erdos1052Z11ShortElevenPrefixNondivisibility
import Erdos1052Z11FarNineSmallPrefixWeight
import Erdos1052Z11NearTenPrefixValuationBounds

namespace OMA.Erdos1052Z11ExcludeShortElevenAtSixLarge

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45ElevenExponentCases (fourteen_exterior_and_eleven_cases)
open OMA.Erdos1052Z11FarNineSmallPrefixWeight (core45_far_nine_small_prefix_weight)
open OMA.Erdos1052Z11NearTenPrefixValuationBounds (core45_near_ten_small_prefix_weight_le_726)
open OMA.Erdos1052Z11ShortElevenPrefixNondivisibility
  (far_nine_prime_not_dvd_short_eleven near_nine_prime_not_dvd_short_eleven
    close_prime_not_dvd_short_eleven)
open OMA.Erdos1052Z11ShortElevenSmallWeightClosure (core45_short_eleven_impossible_of_prefix_weight)

set_option maxRecDepth 14000
set_option maxHeartbeats 5000000

/-- In either 45-prime core, a short eleven exponent and at most eighteen
exterior primes require seven prime divisors above `10 ^ 45`. -/
theorem core45_seven_large_of_short_eleven {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (heShort : n.factorization 11 = 382 ∨ n.factorization 11 = 386) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 18 → 7 ≤ G.card := by
  dsimp only
  intro hCount
  by_contra! hFew
  have hG : ({p ∈ (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ)) \
    coreWith2179742219647188991 b | 10 ^ 45 < p}).card ≤ 6 := by omega
  apply core45_short_eleven_impossible_of_prefix_weight h hS hm4 he4 hb hCore heShort hCount hG
  by_cases hClose : ∃ c ∈ closePrimes, c ∣ n
  · obtain ⟨c, hc, hcD⟩ := hClose
    obtain ⟨U, hU, hCard, hWeight, hCatalog⟩ :=
      core45_near_ten_small_prefix_weight_le_726 h hS hm4 he4 hb hCore hc hcD hCount
    refine ⟨U, hU, ?_, ?_⟩
    · intro p hp
      exact (hCatalog p hp).elim (fun h => close_prime_not_dvd_short_eleven h heShort)
        (fun h => near_nine_prime_not_dvd_short_eleven h heShort)
    · rw [hCard]
      omega
  · have hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n := fun c hc hcD => hClose ⟨c, hc, hcD⟩
    obtain ⟨U, hU, hCard, hWeight, hCatalog⟩ :=
      core45_far_nine_small_prefix_weight h hS hm4 he4 hb hCore hAbsent
    refine ⟨U, hU, ?_, ?_⟩
    · exact fun p hp => far_nine_prime_not_dvd_short_eleven (hCatalog p hp) heShort
    · rw [hCard]
      omega

/-- If the core has at most eighteen exterior primes and at most six above
`10 ^ 45`, the eleven exponent is at least 838. -/
theorem core45_eleven_ge_838_at_six_large {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 18 → G.card ≤ 6 → 838 ≤ n.factorization 11 := by
  dsimp only
  intro hCount hG
  rcases (fourteen_exterior_and_eleven_cases h hS hm4 he4 hb hCore).2.2 with he | he | he
  · have hSeven := core45_seven_large_of_short_eleven h hS hm4 he4 hb hCore (Or.inl he) hCount
    omega
  · have hSeven := core45_seven_large_of_short_eleven h hS hm4 he4 hb hCore (Or.inr he) hCount
    omega
  · exact he

#print axioms core45_seven_large_of_short_eleven
#print axioms core45_eleven_ge_838_at_six_large

end OMA.Erdos1052Z11ExcludeShortElevenAtSixLarge
