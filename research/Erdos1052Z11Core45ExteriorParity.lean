import Erdos1052Z11OddSupportAndSecondExterior
import Erdos1052Z11WeightedExteriorAfterCore45
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11Core45ExteriorParity

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11OddSupportAndSecondExterior (card_odd_of_balance)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 16000

/-- Each 45-prime core leaves an even number of exterior primes. -/
theorem core45_even_exterior_card {n b : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let C := coreWith2179742219647188991 b
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    (P \ C).card % 2 = 0 := by
  let C := coreWith2179742219647188991 b
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  change (P \ C).card % 2 = 0
  obtain ⟨hP, E, hCP⟩ := balance_of_n_with_core h hS hb hCore
  have hCoreCard : ∀ b ∈ partners, (coreWith2179742219647188991 b).card = 45 := by
    decide +kernel
  have hC : C.card = 45 := hCoreCard b hb
  have hOdd : P.card % 2 = 1 := card_odd_of_balance hP E hm4 he4
  have hSum : (P \ C).card + C.card = P.card := Finset.card_sdiff_add_card_eq_card hCP
  omega

/-- An exterior count above sixteen is therefore at least eighteen. -/
theorem core45_eighteen_exteriors_of_gt_sixteen {n b : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let C := coreWith2179742219647188991 b
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    16 < (P \ C).card → 18 ≤ (P \ C).card := by
  let C := coreWith2179742219647188991 b
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  change 16 < (P \ C).card → 18 ≤ (P \ C).card
  intro hGt
  have hEven : (P \ C).card % 2 = 0 := core45_even_exterior_card h hS hm4 he4 hb hCore
  omega

end OMA.Erdos1052Z11Core45ExteriorParity
