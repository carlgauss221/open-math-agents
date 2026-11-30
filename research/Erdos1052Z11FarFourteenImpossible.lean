import Erdos1052Z11FarFourteenAbundanceClosure
import Erdos1052Z11FarFourteenElevenExteriorBound
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarFourteenImpossible

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarFourteenAbundanceClosure (far_tail_with_eleven_impossible)
open OMA.Erdos1052Z11FarFourteenElevenExteriorBound (far_fourteen_eleven_small_exteriors)
open OMA.Erdos1052Z11OddSupportAndSecondExterior (card_odd_of_balance)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

/-- The far profiles with e at least 382 require at least sixteen exterior primes. -/
theorem far_sixteen_exterior_primes {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) (he382 : 382 ≤ n.factorization 11) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let C := coreWith2179742219647188991 b
    16 ≤ (P \ C).card := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let C := coreWith2179742219647188991 b
  change 16 ≤ (P \ C).card
  have hLarge : 14 < (P \ C).card := by
    by_contra! hCount
    exact far_tail_with_eleven_impossible h hS hm4 he4 hb hCore hAbsent he382 hCount
      (far_fourteen_eleven_small_exteriors h hS hm4 he4 hb hCore hAbsent he382 hCount)
  obtain ⟨hP, E, hCP⟩ := balance_of_n_with_core h hS hb hCore
  have hCoreCard : ∀ b ∈ partners, (coreWith2179742219647188991 b).card = 45 := by decide +kernel
  have hCard : C.card = 45 := hCoreCard b hb
  have hSum := Finset.card_sdiff_add_card_eq_card hCP
  change (P \ C).card + C.card = P.card at hSum
  have hOdd : P.card % 2 = 1 := card_odd_of_balance hP E hm4 he4
  omega

end OMA.Erdos1052Z11FarFourteenImpossible
