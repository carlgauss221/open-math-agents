import Erdos1052Z11FarThreeHeavySmallExteriorsAt2362
import Erdos1052Z11HighSmallExteriorShape
import Erdos1052Z11HighSmallExteriorCatalog

namespace OMA.Erdos1052Z11FarThreeHeavyCatalogAt2362

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11BinaryHalfModEight (core45_exterior_mod_three)
open OMA.Erdos1052Z11FarNineCatalogData (farNinePrimeList)
open OMA.Erdos1052Z11FarThreeHeavySmallExteriorsAt2362 (core45_far_two_small_seeds_three_heavy_at_2362)
open OMA.Erdos1052Z11HighSmallExteriorShape (core45_small_exterior_weight_ninety_shape)
open OMA.Erdos1052Z11HighSmallExteriorCatalog
  (highSmallExteriorCatalog highSmallExteriorCatalogAtLeast94
    small_high_exterior_mem_catalog small_high_exterior_mem_catalog_at_least_94)

/-- The two weight thresholds give explicit finite catalogues for any
small exterior in either core profile. -/
theorem core45_small_exterior_weight_catalog_cases {n b p : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n ↔ q = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun q => ¬ q ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun q => q ≤ 10 ^ 45)
    let a := padicValNat 2 (p + 1)
    p ∈ S → 90 ≤ a → p ∈ highSmallExteriorCatalog ∧
      (94 ≤ a → p ∈ highSmallExteriorCatalogAtLeast94) := by
  intro P T S a hp ha
  obtain ⟨hpT, hpHi⟩ := Finset.mem_filter.mp hp
  have hpP := (Finset.mem_sdiff.mp hpT).1
  have hpPrime := Nat.prime_of_mem_primeFactors
    (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ hpP))
  have hpMod := core45_exterior_mod_three h hS hm4 hb hCore p hpT
  obtain ⟨haHi, j, A, hj, hA, hEq⟩ :=
    core45_small_exterior_weight_ninety_shape h hS hm4 he4 hb hCore hp ha
  exact ⟨small_high_exterior_mem_catalog hpPrime hpHi hpMod ha haHi hj hA hEq,
    fun h94 => small_high_exterior_mem_catalog_at_least_94 hpPrime hpHi hpMod h94 haHi hj hA hEq⟩

/-- In the distant case the three small non-seed exteriors outside the
nine-prime prefix all belong to the 37-element list, or its 23-element
sublist when the binary valuation is 5318. -/
theorem core45_far_three_heavy_small_exterior_catalog_at_2362 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) (he : n.factorization 11 = 2362) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    let X := (2 ^ m + 1) / 5
    let Y := (1 + 11 ^ e) / 122
    let K := S.filter (fun p => p ∣ X ∨ p ∣ Y)
    T.card ≤ 20 → G.card = 6 → N.card = 1 → K.card = 2 →
      ∃ U ⊆ S, U.card = 9 ∧ (∀ p ∈ U, p ∈ farNinePrimeList) ∧ Disjoint U K ∧
        let R := S \ (U ∪ K)
        R.card = 3 ∧ ∀ p ∈ R, 90 ≤ padicValNat 2 (p + 1) ∧
          p ∈ highSmallExteriorCatalog ∧ (m / 2 = 2659 → p ∈ highSmallExteriorCatalogAtLeast94) := by
  intro P T G S m e N X Y K hCount hG hOne hK
  obtain ⟨_, _, _, U, hUS, hUCount, _, hPrefix, hDisjoint, hR, _, _, _, hWeights⟩ :=
    core45_far_two_small_seeds_three_heavy_at_2362 h hS hm4 he4 hb hCore hAbsent he hCount hG hOne hK
  refine ⟨U, hUS, hUCount, hPrefix, hDisjoint, hR, fun p hp => ?_⟩
  have hW := hWeights p hp
  have hpS : p ∈ S := (Finset.mem_sdiff.mp hp).1
  obtain ⟨hMember, hMember94⟩ := core45_small_exterior_weight_catalog_cases h hS hm4 he4 hb hCore hpS hW.1
  exact ⟨hW.1, hMember, fun hm => hMember94 (hW.2 hm)⟩

#print axioms core45_small_exterior_weight_catalog_cases
#print axioms core45_far_three_heavy_small_exterior_catalog_at_2362

end OMA.Erdos1052Z11FarThreeHeavyCatalogAt2362
