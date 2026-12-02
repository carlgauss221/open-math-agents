import Erdos1052Z11NearCoreOnlyPrimeSeeds
import Erdos1052Z11NearNineLargeLastSmallSuccessor
import Erdos1052Z11NearNineLargePrimeElevenAtTwenty
import Erdos1052Z11Core45BetterBoundsAtTwenty
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearLastSmallPrimeSeedParent

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991
  (closePrimes coreWith2179742219647188991 floor_and_cases_of_balance)
open OMA.Erdos1052Z11NearNineLargePrimeElevenAtTwenty (core45_near_nine_large_eleven_half_prime_at_twenty)
open OMA.Erdos1052Z11Core45BetterBoundsAtTwenty
  (core45_binary_half_index_at_twenty core45_bounds_at_twenty_refined)
open OMA.Erdos1052Z11Core45ElevenExponentCases (core45_thirteen_not_dvd)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul)
open Erdos1052ElevenExponentExclusions (ProductPerfect eleven_half_prime_dvd_ge_191)
open OMA.Erdos1052Z11NearMinimumSupport (availableFactors)
open OMA.Erdos1052Z11NearNineCatalogData (nearNinePrimeList)
open OMA.Erdos1052Z11NearLastSmallSeedSuccessor (nearLastSmallAvailableFactors)
open OMA.Erdos1052Z11NearLastSmallCoefficientPairs
  (nearLastSmallCoefficientPairs nearLastSmallParityCoefficientPairs)
open OMA.Erdos1052Z11NearLastSmallCoreMultipliers
  (lastSmallSuccessorCap nearLastSmallMultipliersAtPower near_last_small_multiplier_mem)
open OMA.Erdos1052Z11NearNineLargeLastSmallSuccessor
  (core45_near_remaining_small_successor_at_twenty_of_nine_large)
open OMA.Erdos1052Z11NearCoreOnlyPrimeSeeds (near_core_only_last_small_not_dvd_prime_seed)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 22000
set_option maxHeartbeats 12000000

/-- A residue certificate covering both prime half-indices excludes a divisor
from both seeds in the close nine-large profile. -/
theorem core45_near_prime_seed_not_dvd_of_checks {n b c x : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    T.card ≤ 20 → G.card = 9 →
    (∀ a t : ℕ, a = 2 ∨ a = 11 → t.Prime → 191 ≤ t → t ≤ 245817 → ¬ x ∣ a ^ (2 * t) + 1) →
    ¬ (x ∣ 2 ^ m + 1 ∨ x ∣ 1 + 11 ^ e) := by
  intro P T G m e hCount hNine hCheck hSeed
  rcases hSeed with hBinary | hEleven
  · obtain ⟨hs,hsLo,hsHi⟩ := core45_binary_half_index_at_twenty h hS hm4 he4 hb hCore hCount
    change (m / 2).Prime at hs
    have hm : 2 * (m / 2) = m := by change m % 4 = 2 at hm4; omega
    exact hCheck 2 (m / 2) (Or.inl rfl) hs (by omega) (by omega) (hm.symm ▸ hBinary)
  · have ht : (e / 2).Prime :=
      core45_near_nine_large_eleven_half_prime_at_twenty h hS hm4 he4 hb hCore hc hcD hCount hNine
    have hProduct : ProductPerfect n := ⟨prod_eq_two_mul h,h.2⟩
    have hThirteen := core45_thirteen_not_dvd h hS hm4 he4 hb hCore
    have htLo : 191 ≤ e / 2 := eleven_half_prime_dvd_ge_191 hProduct hS he4 hm4 hThirteen ht (dvd_refl _)
    have htHi : e / 2 ≤ 245817 := by
      have heHi : e ≤ 491634 := (core45_bounds_at_twenty_refined h hS hm4 he4 hb hCore hCount).2.1
      omega
    have he : 2 * (e / 2) = e := by change e % 4 = 2 at he4; omega
    apply hCheck 11 (e / 2) (Or.inr rfl) ht htLo htHi
    simpa only [he,Nat.add_comm] using hEleven

/-- If the remaining small prime divides either seed in the close
nine-large profile, its successor uses an earlier non-close exterior. -/
theorem core45_near_last_small_seed_requires_parent_at_twenty {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let C := coreWith2179742219647188991 b
    let T := P \ C
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    T.card ≤ 20 → G.card = 9 →
      ∃ U ⊆ S, U.card = 10 ∧ c ∈ U ∧
        (∀ d ∈ U, d ∈ closePrimes ∨ d ∈ nearNinePrimeList) ∧
        ∃ x ∈ T \ U, S \ U = {x} ∧ x.Prime ∧ x ≤ 10 ^ 45 - 36 ∧
          ∃ a j : ℕ, ∃ F ⊆ nearLastSmallAvailableFactors b c U,
            (F ∩ U.erase c).card ≤ 2 ∧
            (a, j) ∈ nearLastSmallParityCoefficientPairs (F ∩ U.erase c).card ∧
            x + 1 = 2 ^ a * 11 ^ j * ∏ d ∈ F, d ∧
            ((x ∣ 2 ^ m + 1 ∨ x ∣ 1 + 11 ^ e) → a = 1 ∧ 1 ≤ (F ∩ U.erase c).card) := by
  intro P C T S G m e hCount hNine
  obtain ⟨p,q,r,s,t,u,v,w,z,x,_,hUS,hUCard,hcU,hCatalog,hOnly,hPrime,hOut,_,_,hCut,_,_,
    a,j,F,hF,hFew,hPair,hShape,_,hSeedA⟩ :=
    core45_near_remaining_small_successor_at_twenty_of_nine_large h hS hm4 he4 hb hCore hc hcD hCount hNine
  let U := ([c,p,q,r,s,t,u,v,w,z] : List ℕ).toFinset
  refine ⟨U,hUS,hUCard,hcU,hCatalog,x,hOut,hOnly,hPrime,hCut,a,j,F,hF,hFew,hPair,hShape,?_⟩
  intro hSeed
  refine ⟨hSeedA hSeed, ?_⟩
  by_contra! hNone
  have hEmpty : F ∩ U.erase c = ∅ := Finset.card_eq_zero.mp (by omega)
  have hFCore : F ⊆ availableFactors b c := by
    intro d hd
    rcases Finset.mem_union.mp (Finset.mem_filter.mp (hF hd)).1 with hCoreFact | hUFact
    · exact hCoreFact
    · have hInter := Finset.mem_inter.mpr ⟨hd,hUFact⟩
      rw [hEmpty] at hInter
      exact (Finset.notMem_empty d hInter).elim
  have ha : a = 1 := hSeedA hSeed
  obtain ⟨hPairRaw,hParity⟩ := Finset.mem_filter.mp hPair
  change (a + j) % 2 = 1 at hParity
  have hEven : j % 2 = 0 := by omega
  have hjMem := (Finset.mem_product.mp (Finset.mem_filter.mp hPairRaw).1).2
  change j ∈ Finset.range 43 at hjMem
  have hj : j ≤ 42 := Nat.le_of_lt_succ (Finset.mem_range.mp hjMem)
  have hWeighted : x + 1 = 2 * 11 ^ j * ∏ d ∈ F, d := by
    simpa only [ha,pow_one] using hShape
  have hFit : x + 1 ≤ lastSmallSuccessorCap :=
    Nat.add_le_add_right (hCut.trans (Nat.sub_le _ _)) 1
  have hMultiplier : x + 1 ∈ nearLastSmallMultipliersAtPower b c j :=
    hWeighted.symm ▸ near_last_small_multiplier_mem hb hc hFCore (hWeighted ▸ hFit)
  obtain ⟨hP,hBalance,hCP⟩ := balance_of_n_with_core h hS hb hCore
  obtain ⟨hxP,hxC⟩ := Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hOut).1
  have hxFloor : 25364273089539473407 ≤ x :=
    (floor_and_cases_of_balance hP hBalance hm4 he4 hb hCP x hxP hxC).1
  exact (core45_near_prime_seed_not_dvd_of_checks h hS hm4 he4 hb hCore hc hcD hCount hNine
    (fun _ _ ha ht htLo htHi => near_core_only_last_small_not_dvd_prime_seed hb hc hj hEven
      hPrime hxFloor hCut ht htLo htHi ha hMultiplier)) hSeed

#print axioms core45_near_prime_seed_not_dvd_of_checks
#print axioms core45_near_last_small_seed_requires_parent_at_twenty

end OMA.Erdos1052Z11NearLastSmallPrimeSeedParent
