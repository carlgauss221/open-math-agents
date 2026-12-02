import Erdos1052Z11NearCoreOnlyCompositeElevenSoundness
import Erdos1052Z11NearNineLargeLastSmallSuccessor
import Erdos1052Z11CompositeElevenHalfAtTwenty
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearCoreOnlyCompositeEleven

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991
  (closePrimes coreWith2179742219647188991 floor_and_cases_of_balance)
open OMA.Erdos1052Z11CompositeElevenHalfAtTwenty (core45_eleven_half_cases_at_twenty)
open OMA.Erdos1052Z11NearMinimumSupport (availableFactors)
open OMA.Erdos1052Z11NearLastSmallSeedSuccessor (nearLastSmallAvailableFactors)
open OMA.Erdos1052Z11NearLastSmallCoefficientPairs
  (nearLastSmallCoefficientPairs nearLastSmallParityCoefficientPairs)
open OMA.Erdos1052Z11NearLastSmallCoreMultipliers
  (lastSmallSuccessorCap nearLastSmallMultipliersAtPower near_last_small_multiplier_mem)
open OMA.Erdos1052Z11NearNineLargeLastSmallSuccessor
  (core45_near_remaining_small_successor_at_twenty_of_nine_large)
open OMA.Erdos1052Z11NearCoreOnlyCompositeElevenSoundness
  (near_core_only_last_small_not_dvd_composite_eleven)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 22000
set_option maxHeartbeats 12000000

/-- If the remaining small prime divides the eleven seed at a composite
half-index, its successor uses an earlier non-close exterior. -/
theorem core45_near_last_small_composite_eleven_seed_requires_parent_at_twenty {n b c : ℕ}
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
    let e := n.factorization 11
    T.card ≤ 20 → G.card = 9 → ¬ (e / 2).Prime →
      ∃ U ⊆ S, U.card = 10 ∧ c ∈ U ∧
        ∃ x ∈ T \ U, S \ U = {x} ∧ x.Prime ∧ x ≤ 10 ^ 45 - 36 ∧
          ∃ a j : ℕ, ∃ F ⊆ nearLastSmallAvailableFactors b c U,
            (F ∩ U.erase c).card ≤ 2 ∧
            (a, j) ∈ nearLastSmallParityCoefficientPairs (F ∩ U.erase c).card ∧
            x + 1 = 2 ^ a * 11 ^ j * ∏ d ∈ F, d ∧
            (x ∣ 1 + 11 ^ e → 1 ≤ (F ∩ U.erase c).card) := by
  intro P C T S G e hCount hNine hComp
  obtain ⟨p,q,r,s,t,u,v,w,z,x,_,hUS,hUCard,hcU,_,hOnly,hPrime,hOut,_,_,hCut,_,_,
    a,j,F,hF,hFew,hPair,hShape,_,hSeedA⟩ :=
    core45_near_remaining_small_successor_at_twenty_of_nine_large h hS hm4 he4 hb hCore hc hcD hCount hNine
  let U := ([c,p,q,r,s,t,u,v,w,z] : List ℕ).toFinset
  refine ⟨U,hUS,hUCard,hcU,x,hOut,hOnly,hPrime,hCut,a,j,F,hF,hFew,hPair,hShape,?_⟩
  intro hSeed
  by_contra! hNone
  have hEmpty : F ∩ U.erase c = ∅ := Finset.card_eq_zero.mp (by omega)
  have hFCore : F ⊆ availableFactors b c := by
    intro d hd
    rcases Finset.mem_union.mp (Finset.mem_filter.mp (hF hd)).1 with hCoreFact | hUFact
    · exact hCoreFact
    · have hInter := Finset.mem_inter.mpr ⟨hd,hUFact⟩
      rw [hEmpty] at hInter
      exact (Finset.notMem_empty d hInter).elim
  have ha : a = 1 := hSeedA (Or.inr hSeed)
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
  have htMem :=
    (core45_eleven_half_cases_at_twenty h hS hm4 he4 hb hCore hCount).resolve_left hComp
  have he : 2 * (e / 2) = e := by change e % 4 = 2 at he4; omega
  have hExcluded := near_core_only_last_small_not_dvd_composite_eleven
    hb hc hj hEven hPrime hxFloor hCut htMem hMultiplier
  exact hExcluded (he.symm ▸ hSeed)

#print axioms core45_near_last_small_composite_eleven_seed_requires_parent_at_twenty

end OMA.Erdos1052Z11NearCoreOnlyCompositeEleven
