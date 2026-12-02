import Erdos1052Z11FarNineCompositeElevenLastSmall
import Erdos1052Z11FarLastSmallElevenSuccessor
import Erdos1052Z11FarLastSmallCoreOnlyCompositeEleven
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarNineCompositeLastSmallUsesExterior

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11CompositeElevenSeedPairsAtTwenty (seedAt)
open OMA.Erdos1052Z11CompositeElevenShortBlocks (compositeElevenShortBlockIndices)
open OMA.Erdos1052Z11FarNineCatalogData (farNinePrimeList)
open OMA.Erdos1052Z11FarTenthSuccessorShape (far_nine_prime_list_floor)
open OMA.Erdos1052Z11FarTenthShapeCatalog (farTenthShapeList far_tenth_shape_tree_valid)
open OMA.Erdos1052Z11NearExactTenSeedCore (CoreTree)
open OMA.Erdos1052Z11FarNineCompositeElevenLastSmall (core45_far_nine_composite_eleven_last_small)
open OMA.Erdos1052Z11FarLastSmallElevenSuccessor (far_last_small_eleven_successor)
open OMA.Erdos1052Z11FarLastSmallCoreOnlyCompositeEleven (far_core_only_last_small_not_dvd_short_block)
open OMA.Erdos1052OddIndexPowerDivisibility (pow_add_one_dvd_of_odd_index)
open private free from Erdos1052Z11Core45FarSieveData

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 10000000

/-- A short-block factor at the last small exterior has one or two earlier
exterior factors in its successor. -/
theorem core45_far_nine_composite_last_small_uses_exterior {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let C := coreWith2179742219647188991 b
    let T := P \ C
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let e := n.factorization 11
    let t := e / 2
    T.card ≤ 20 → G.card = 9 → ¬ t.Prime →
      ∃ U ⊆ S, U.card = 9 ∧ (∀ q ∈ U, q ∈ farNinePrimeList) ∧
        ∃ x ∈ S \ U, x ∈ farTenthShapeList ∧ (∀ q ∈ T \ U, x ≤ q) ∧
          ∃ p ∈ S, p.Prime ∧ S \ insert x U = {p} ∧ (∀ q ∈ insert x U, q < p) ∧
            ∃ i ∈ compositeElevenShortBlockIndices, i ∣ t ∧ p ∣ seedAt i ∧
              ∃ (j : ℕ) (D R : Finset ℕ), j ≤ 42 ∧ j % 2 = 0 ∧ D ⊆ insert x U ∧ R ⊆ free b ∧
                1 ≤ D.card ∧ D.card ≤ 2 ∧
                (D.card = 1 → R.card ≤ 2 ∧ j ≤ 22 ∧ (0 < R.card → j ≤ 14) ∧ (R.card = 2 → j ≤ 6)) ∧
                (D.card = 2 → R = ∅ ∧ j ≤ 4) ∧
                (∀ d ∈ D ∪ R, ∀ r ∈ C ∪ insert x U, ¬ d ∣ r + 1) ∧
                p + 1 = 2 * 11 ^ j * (∏ d ∈ D, d) * (∏ d ∈ R, d) := by
  intro P C T S G e t hCount hNine hComp
  obtain ⟨U,hUS,hUCard,hUCatalog,x,hxS,hxCatalog,hxMin,p,hpS,hOnly,hLast,hYSmall,_,i,hi,hiDvd,hpI⟩ :=
    core45_far_nine_composite_eleven_last_small h hS hm4 he4 hb hCore hAbsent hCount hNine hComp
  let V := insert x U
  have hVS : V ⊆ S := Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp hxS).1,hUS⟩
  have hVT : V ⊆ T := hVS.trans (Finset.filter_subset _ _)
  have hxLo : 58922351164924629223 ≤ x :=
    ((CoreTree.valid_spec far_tenth_shape_tree_valid).2.2 x hxCatalog).1
  have hVLo (q : ℕ) (hq : q ∈ V) : 58922351164924629223 ≤ q := by
    rcases Finset.mem_insert.mp hq with rfl | hqU
    · exact hxLo
    · exact far_nine_prime_list_floor (hUCatalog q hqU)
  have hpLo : 58922351164924629223 ≤ p := (hVLo x (Finset.mem_insert_self _ _)).trans
    (hLast x (Finset.mem_insert_self _ _)).le
  have hpIn : p ∈ S \ V := hOnly.symm ▸ Finset.mem_singleton_self p
  have hpT : p ∈ T := Finset.mem_of_mem_filter _ hpS
  have hpPrime : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase
    (Finset.mem_of_mem_filter _ (Finset.mem_sdiff.mp hpT).1))
  have hpHi : p ≤ 10 ^ 45 := (Finset.mem_filter.mp hpS).2
  have hOut : p ∈ T \ V := Finset.mem_sdiff.mpr ⟨hpT,(Finset.mem_sdiff.mp hpIn).2⟩
  have hpMin (q : ℕ) (hq : q ∈ T \ V) : p ≤ q := by
    by_cases hqSmall : q ≤ 10 ^ 45
    · obtain ⟨hqT,hqV⟩ := Finset.mem_sdiff.mp hq
      have hqS : q ∈ S \ V := Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hqT,hqSmall⟩,hqV⟩
      rw [hOnly] at hqS
      exact (Finset.mem_singleton.mp hqS).symm.le
    · omega
  let Y := (1 + 11 ^ e) / 122
  have hpSupport : p ∈ S.filter (fun q => q ∣ Y) :=
    hYSmall.symm ▸ Finset.mem_singleton_self p
  have hpY : p ∣ Y := (Finset.mem_filter.mp hpSupport).2
  have h122 : 122 ∣ 1 + (11 : ℕ) ^ e := by
    rw [Nat.add_comm 1]
    exact (by decide : 122 ∣ (11 : ℕ) ^ (2 * 1) + 1).trans
      (pow_add_one_dvd_of_odd_index he4 (by decide : Odd 1) (one_dvd _))
  have hpRaw : p ∣ 1 + 11 ^ e := hpY.trans (Nat.div_dvd_of_dvd h122)
  obtain ⟨j,D,R,hj,hjEven,hDV,hRC,hDHi,hOne,hTwo,hUnused,hEq⟩ :=
    far_last_small_eleven_successor h hS hm4 he4 hb hCore hVT hVLo hOut hpMin hpHi hpRaw
  have hDLo : 1 ≤ D.card := by
    by_contra! hZero
    have hD0 : D = ∅ := Finset.card_eq_zero.mp (by omega)
    simp only [hD0,Finset.prod_empty,mul_one] at hEq
    exact far_core_only_last_small_not_dvd_short_block hb hpPrime hpLo hpHi hj hjEven hRC hEq hi hpI
  exact ⟨U,hUS,hUCard,hUCatalog,x,hxS,hxCatalog,hxMin,p,hpS,hpPrime,hOnly,hLast,
    i,hi,hiDvd,hpI,j,D,R,hj,hjEven,hDV,hRC,hDLo,hDHi,hOne,hTwo,hUnused,hEq⟩

#print axioms core45_far_nine_composite_last_small_uses_exterior

end OMA.Erdos1052Z11FarNineCompositeLastSmallUsesExterior
