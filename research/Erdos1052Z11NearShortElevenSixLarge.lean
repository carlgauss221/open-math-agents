import Erdos1052Z11NearLowElevenShortPrefix
import Erdos1052Z11ThreeLargeNonseedsAtEighteen
import Erdos1052Z11SixLargeOfShortSeed
import Erdos1052Z11EighteenSixGroupedTail
import Erdos1052Z11LeastPrimeCandidatesAfterCore45
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearShortElevenSixLarge

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NearLowElevenShortPrefix (core45_near_six_short_nondivisors_of_low_eleven)
open OMA.Erdos1052Z11ThreeLargeNonseedsAtEighteen (core45_short_eleven_three_large_nonseeds)
open OMA.Erdos1052Z11SixLargeOfShortSeed (core45_six_large_of_short_seed_prefix)
open OMA.Erdos1052Z11EighteenSixGroupedTail (near_eighteen_six_grouped_tail_cap)
open OMA.Erdos1052Z11LeastPrimeCandidatesAfterCore45 (least_prime_cases)
open private W from Erdos1052Z11Without240283

/-- At the short eleven exponents, a close profile with at most eighteen
exteriors must contain six exterior primes greater than `10^47`. -/
theorem core45_near_six_large_short_eleven {n b c : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n)
    (heShort : n.factorization 11 = 382 ∨ n.factorization 11 = 386) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 18 → ∃ H ⊆ T, H.card = 6 ∧ ∀ p ∈ H, 10 ^ 47 < p := by
  dsimp only
  intro hCount
  obtain ⟨U, hU, hUCard, hUSmall, hUSum, hUNo⟩ :=
    core45_near_six_short_nondivisors_of_low_eleven h hS hm4 he4 hb hCore hc hcD heShort
  obtain ⟨N, hN, hNCard, hNInfo⟩ :=
    core45_short_eleven_three_large_nonseeds h hS hm4 he4 hb hCore heShort hCount
      hU hUCard hUSmall hUSum
  exact core45_six_large_of_short_seed_prefix h hS hm4 he4 hb hCore heShort hCount
    hU hUCard hUSmall hUNo hN hNCard hNInfo

/-- Six large factors in the short eleven case give twelve effective weights
before adjoining any further exterior primes. -/
theorem core45_near_eighteen_short_eleven_tail_cap {n b c j L : ℕ} {A : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n)
    (heShort : n.factorization 11 = 382 ∨ n.factorization 11 = 386) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let C := coreWith2179742219647188991 b
    let D := insert c C
    (P \ C).card ≤ 18 → D ⊆ A → A ⊆ P → A.card = D.card + j →
    (∀ p ∈ A \ D, p < 10 ^ 47) → 0 < L → L ≤ 10 ^ 46 →
    (∀ p ∈ P \ A, L ≤ p) → (∏ p ∈ P \ A, W p) ≤ W L ^ (12 - j) := by
  dsimp only
  intro hCount hDA hAP hACard hShort hL hLHi hFloor
  obtain ⟨p, hp, _, _, hClose⟩ := least_prime_cases h hS hm4 he4 hb hCore
  have hcT := hClose c hc hcD ▸ hp
  have hcSmall := (by decide +kernel : ∀ q ∈ closePrimes, q < 10 ^ 47) c hc
  obtain ⟨H, hH, hHCard, hBig⟩ := core45_near_six_large_short_eleven
    h hS hm4 he4 hb hCore hc hcD heShort hCount
  exact near_eighteen_six_grouped_tail_cap hCount hH hHCard hBig hcT hcSmall hDA hAP hACard
    hShort hL hLHi hFloor

#print axioms core45_near_six_large_short_eleven
#print axioms core45_near_eighteen_short_eleven_tail_cap

end OMA.Erdos1052Z11NearShortElevenSixLarge
