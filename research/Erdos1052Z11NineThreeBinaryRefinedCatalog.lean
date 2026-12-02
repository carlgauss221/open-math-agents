import Erdos1052Z11NineThreeBinaryHigherCatalog
import Erdos1052Z11NineExtendedBinaryRemainingWindow
import Erdos1052Z11NineExtendedThreeBinaryCount

namespace OMA.Erdos1052Z11NineThreeBinaryRefinedCatalog

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11NineThreeBinaryHigherCatalog (core45_nine_three_binary_half_in_higher_catalog)
open OMA.Erdos1052Z11NineExtendedBinaryRemainingWindow (core45_nine_binary_half_in_extended_window)
open OMA.Erdos1052Z11NineExtendedThreeBinaryCount (threeBinaryRefinedCandidates)

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 13000000

/-- Both the signed compositeness certificates and the new direct divisors
apply when three large factors divide the normalized binary seed. -/
theorem core45_nine_three_binary_half_in_refined_catalog {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
    T.card ≤ 20 → G.card = 9 → B.card = 3 →
      m / 2 ∈ threeBinaryRefinedCandidates ∧ 101666 ≤ m := by
  intro P T G m B hCount hNine hThree
  obtain ⟨hHigher,hLower⟩ := core45_nine_three_binary_half_in_higher_catalog
    h hS hm4 he4 hb hCore hCount hNine hThree
  have hExtended := core45_nine_binary_half_in_extended_window h hS hm4 he4 hb hCore hCount hNine
  exact ⟨Finset.mem_sdiff.mpr ⟨hHigher,(Finset.mem_sdiff.mp hExtended).2⟩,hLower⟩

#print axioms core45_nine_three_binary_half_in_refined_catalog

end OMA.Erdos1052Z11NineThreeBinaryRefinedCatalog
