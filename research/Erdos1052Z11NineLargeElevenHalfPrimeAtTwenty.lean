import Erdos1052Z11FarOneParentShortBlock
import Erdos1052Z11FarNineCompositeLastSmallOneExterior
import Erdos1052Z11NearNineLargePrimeElevenAtTwenty

namespace OMA.Erdos1052Z11NineLargeElevenHalfPrimeAtTwenty

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarNineCompositeLastSmallOneExterior (core45_far_nine_composite_last_small_one_exterior)
open OMA.Erdos1052Z11FarTenthPrimeCandidates (far_tenth_prime_candidate_mem)
open OMA.Erdos1052Z11FarTenthShapeCatalog (far_tenth_shape_tree_valid)
open OMA.Erdos1052Z11NearExactTenSeedCore (CoreTree)
open OMA.Erdos1052Z11FarOneParentShortBlock (far_one_parent_short_block_not_dvd)
open OMA.Erdos1052Z11NearNineLargePrimeElevenAtTwenty (core45_near_nine_large_eleven_half_prime_at_twenty)

set_option Elab.async false
set_option maxRecDepth 17000
set_option maxHeartbeats 11000000

/-- In the far nine-large profile the eleven half-index is prime. -/
theorem core45_far_nine_large_eleven_half_prime_at_twenty {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 20 → G.card = 9 → (n.factorization 11 / 2).Prime := by
  intro P T G hCount hNine
  by_contra hComp
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  obtain ⟨U,hUS,_,_,x,hxS,_,_,p,hpS,hpPrime,_,hLast,i,hi,_,hpI,
    a,haV,haShape,j,R,hjEven,hR,hRCard,hj,hjOne,hjTwo,_,hEq⟩ :=
    core45_far_nine_composite_last_small_one_exterior h hS hm4 he4 hb hCore hAbsent
      hCount hNine hComp
  have hVS : insert x U ⊆ S := Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp hxS).1,hUS⟩
  have haT : a ∈ T := Finset.mem_of_mem_filter _ (hVS haV)
  have haPrime : a.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase
    (Finset.mem_of_mem_filter _ (Finset.mem_sdiff.mp haT).1))
  have haLo : 58922351164924629223 ≤ a :=
    ((CoreTree.valid_spec far_tenth_shape_tree_valid).2.2 a haShape).1
  have hpLo := haLo.trans (hLast a haV).le
  have hpHi : p ≤ 10 ^ 45 := (Finset.mem_filter.mp hpS).2
  exact far_one_parent_short_block_not_dvd hb hpPrime hpLo hpHi
    (far_tenth_prime_candidate_mem haPrime haShape) haLo hR hRCard hjEven hj hjOne hjTwo hEq hi hpI

/-- With or without a close prime in the support, exactly nine large exteriors
among at most twenty force a prime eleven half-index. -/
theorem core45_nine_large_eleven_half_prime_at_twenty {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 20 → G.card = 9 → (n.factorization 11 / 2).Prime := by
  intro P T G hCount hNine
  by_cases hClose : ∃ c ∈ closePrimes, c ∣ n
  · obtain ⟨c,hc,hcD⟩ := hClose
    exact core45_near_nine_large_eleven_half_prime_at_twenty h hS hm4 he4 hb hCore hc hcD hCount hNine
  · exact core45_far_nine_large_eleven_half_prime_at_twenty h hS hm4 he4 hb hCore
      (fun c hc hcD => hClose ⟨c,hc,hcD⟩) hCount hNine

#print axioms core45_far_nine_large_eleven_half_prime_at_twenty
#print axioms core45_nine_large_eleven_half_prime_at_twenty

end OMA.Erdos1052Z11NineLargeElevenHalfPrimeAtTwenty
