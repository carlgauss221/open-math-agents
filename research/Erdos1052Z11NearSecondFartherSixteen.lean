import Erdos1052Z11SixteenExteriorSupport
import Erdos1052Z11NearSquareSecondFartherVerified
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearSecondFartherSixteen

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45ElevenExponentCases (fourteen_exterior_and_eleven_cases)
open OMA.Erdos1052Z11NearFourteenElevenSmall (near_fourteen_impossible_of_profile_check)
open OMA.Erdos1052Z11NearSquareNumerics (squareSecondFarther_verified)
open OMA.Erdos1052Z11OddSupportAndSecondExterior (card_odd_of_balance)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 15000

/-- The second core with close divisor 40509232342592651263 requires at
least sixteen simple exterior primes. -/
theorem second_core_with_40509232342592651263_requires_sixteen {n : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hCore : coreWith2179742219647188991 57541523968855453 ⊆ n.primeFactors)
    (hcD : 40509232342592651263 ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    16 ≤ (P \ coreWith2179742219647188991 57541523968855453).card := by
  let C := coreWith2179742219647188991 57541523968855453
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  change 16 ≤ (P \ C).card
  have hb : 57541523968855453 ∈ partners := by decide +kernel
  have hc : 40509232342592651263 ∈ closePrimes := by decide +kernel
  obtain ⟨_,_,hCases⟩ := fourteen_exterior_and_eleven_cases h hS hm4 he4 hb hCore
  have he382 : 382 ≤ n.factorization 11 := by
    rcases hCases with hSmall | hSmall | hLarge <;> omega
  have hLarge : 14 < (P \ C).card := by
    by_contra! hCount
    exact near_fourteen_impossible_of_profile_check h hS hm4 he4 hb hCore hc hcD he382
      squareSecondFarther_verified hCount
  obtain ⟨hP,E,hCP⟩ := balance_of_n_with_core h hS hb hCore
  have hCard : C.card = 45 := by decide +kernel
  have hSum := Finset.card_sdiff_add_card_eq_card hCP
  change (P \ C).card + C.card = P.card at hSum
  have hOdd : P.card % 2 = 1 := card_odd_of_balance hP E hm4 he4
  omega

end OMA.Erdos1052Z11NearSecondFartherSixteen
