import Erdos1052Z11Core45ExteriorParity
import Erdos1052Z11FarFourLargeBinarySupport
import Erdos1052Z11FarSingleNonseedNoBinarySupplier
import Erdos1052Z11FarExcludeLowerOneNonseedOneEleven
import Erdos1052Z11FarLowerTwoNonseedOneEleven
import Erdos1052Z11FarFourBinaryNonseedSupplier

namespace OMA.Erdos1052Z11FarTwentyExteriors

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45ExteriorParity (core45_even_exterior_card)
open OMA.Erdos1052Z11FarFourLargeBinarySupport
  (core45_far_binary_seed_has_no_small_factor core45_far_large_support_cases_at_eighteen)
open OMA.Erdos1052Z11FarSingleNonseedNoBinarySupplier (core45_far_single_nonseed_has_no_binary_supplier)
open OMA.Erdos1052Z11FarExcludeLowerOneNonseedOneEleven (core45_far_exclude_one_nonseed_one_eleven)
open OMA.Erdos1052Z11FarLowerTwoNonseedOneEleven (core45_far_exclude_binary_supplied_nonseed)
open OMA.Erdos1052Z11FarFourBinaryNonseedSupplier (core45_far_four_binary_has_nonseed_supplier)

set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

/-- In either far 45-prime core for z = 11, twenty simple primes outside
the core are necessary. -/
theorem core45_far_twenty_exteriors {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    20 ≤ T.card := by
  intro P T
  have hEven : T.card % 2 = 0 := core45_even_exterior_card h hS hm4 he4 hb hCore
  by_contra! hSmall
  have hCount : T.card ≤ 18 := by omega
  have hNoSmall := core45_far_binary_seed_has_no_small_factor h hS hm4 he4 hb hCore hAbsent hCount
  have hCases := core45_far_large_support_cases_at_eighteen h hS hm4 he4 hb hCore hAbsent hCount
  rcases hCases with ⟨hB, hE, hN⟩ | ⟨hB, _, hN⟩ | ⟨_, hE, hN⟩
  · obtain ⟨p, hpB, r, hrN, hDvd⟩ :=
      core45_far_four_binary_has_nonseed_supplier h hS hm4 he4 hb hCore hAbsent hCount hB hNoSmall
    exact core45_far_exclude_binary_supplied_nonseed h hS hm4 he4 hb hCore hAbsent
      hCount hE hN ⟨r, hrN, p, hpB, hDvd⟩
  · obtain ⟨p, hpB, r, hrN, hDvd⟩ :=
      core45_far_four_binary_has_nonseed_supplier h hS hm4 he4 hb hCore hAbsent hCount hB hNoSmall
    exact core45_far_single_nonseed_has_no_binary_supplier h hS hm4 he4 hb hCore hAbsent
      hCount hN r hrN p hpB hDvd
  · exact core45_far_exclude_one_nonseed_one_eleven h hS hm4 he4 hb hCore hAbsent hCount hE hN

#print axioms core45_far_twenty_exteriors

end OMA.Erdos1052Z11FarTwentyExteriors
