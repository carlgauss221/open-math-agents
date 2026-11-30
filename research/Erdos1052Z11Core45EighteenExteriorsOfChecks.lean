import Erdos1052Z11NearFifthRationalSeparation
import Erdos1052Z11NearFifthDenominatorTraversal
import Erdos1052Z11FarExcludeSixteenExterior

namespace OMA.Erdos1052Z11Core45EighteenExteriorsOfChecks

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991 closePrimes)
open OMA.Erdos1052Z11Core45ExteriorParity (core45_eighteen_exteriors_of_gt_sixteen)
open OMA.Erdos1052Z11FarExcludeSixteenExterior (core45_far_eighteen_exteriors)
open OMA.Erdos1052Z11NearFifthDenominatorTraversal
  (NearFifthDenominatorProfileCheck near_fifth_denominator_witness_of_profile_check)
open OMA.Erdos1052Z11NearFifthRationalSeparation (core45_near_sixteen_false_of_fifth_denominators)

/-- Close-profile denominator checks extend the eighteen-exterior bound to both cores. -/
theorem core45_eighteen_exteriors_of_profiles {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hProfiles : ∀ c ∈ closePrimes, NearFifthDenominatorProfileCheck b c) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    18 ≤ (P \ coreWith2179742219647188991 b).card := by
  classical
  by_cases hNear : ∃ c ∈ closePrimes, c ∣ n
  · obtain ⟨c,hc,hcD⟩ := hNear
    apply core45_eighteen_exteriors_of_gt_sixteen h hS hm4 he4 hb hCore
    exact lt_of_not_ge (core45_near_sixteen_false_of_fifth_denominators h hS hm4 he4 hb hCore hc hcD
      (fun hCat => near_fifth_denominator_witness_of_profile_check hb hc (hProfiles c hc) hCat))
  · exact core45_far_eighteen_exteriors h hS hm4 he4 hb hCore
      (fun c hc hcD => hNear ⟨c,hc,hcD⟩)

#print axioms core45_eighteen_exteriors_of_profiles

end OMA.Erdos1052Z11Core45EighteenExteriorsOfChecks
