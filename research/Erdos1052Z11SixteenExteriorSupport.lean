import Erdos1052Z11NearFourteenElevenSmall
import Erdos1052Z11FarSixteenWithCertifiedElevenExponents
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SixteenExteriorSupport

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45ElevenExponentCases (fourteen_exterior_and_eleven_cases)
open OMA.Erdos1052Z11FarSixteenWithCertifiedElevenExponents (far_core_requires_sixteen_exteriors)
open OMA.Erdos1052Z11NearFourteenElevenSmall
  (NearOrderedNinthGap near_ordered_ninth_gap_of_profile_check near_fourteen_impossible_of_ordered_gap)
open OMA.Erdos1052Z11NearSquareTraversal (squareProfileCheck)
open OMA.Erdos1052Z11OddSupportAndSecondExterior (card_odd_of_balance)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 14000

/-- Once the ordered-window gaps hold, both original cores require at least sixteen exterior primes. -/
theorem core45_sixteen_exterior_primes_of_ordered_gaps {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hGaps : ∀ c ∈ closePrimes, NearOrderedNinthGap n b c) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    16 ≤ (P \ coreWith2179742219647188991 b).card := by
  let C := coreWith2179742219647188991 b
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  change 16 ≤ (P \ C).card
  by_cases hClose : ∃ c ∈ closePrimes, c ∣ n
  · obtain ⟨c,hc,hcD⟩ := hClose
    obtain ⟨_,_,hCases⟩ := fourteen_exterior_and_eleven_cases h hS hm4 he4 hb hCore
    have he382 : 382 ≤ n.factorization 11 := by
      rcases hCases with hSmall | hSmall | hLarge <;> omega
    have hLarge : 14 < (P \ C).card := by
      by_contra! hCount
      exact near_fourteen_impossible_of_ordered_gap h hS hm4 he4 hb hCore hc hcD he382
        (hGaps c hc) hCount
    obtain ⟨hP,E,hCP⟩ := balance_of_n_with_core h hS hb hCore
    have hCoreCard : ∀ b ∈ partners, (coreWith2179742219647188991 b).card = 45 := by
      decide +kernel
    have hCard : C.card = 45 := hCoreCard b hb
    have hSum := Finset.card_sdiff_add_card_eq_card hCP
    change (P \ C).card + C.card = P.card at hSum
    have hOdd : P.card % 2 = 1 := card_odd_of_balance hP E hm4 he4
    omega
  · exact far_core_requires_sixteen_exteriors h hS hm4 he4 hb hCore
      (fun c hc hcD => hClose ⟨c,hc,hcD⟩)


theorem core45_sixteen_exterior_primes_of_profile_checks {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hChecks : ∀ c ∈ closePrimes, squareProfileCheck b c = true) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    16 ≤ (P \ coreWith2179742219647188991 b).card :=
  core45_sixteen_exterior_primes_of_ordered_gaps h hS hm4 he4 hb hCore
    (fun c hc => near_ordered_ninth_gap_of_profile_check (hChecks c hc))

end OMA.Erdos1052Z11SixteenExteriorSupport
