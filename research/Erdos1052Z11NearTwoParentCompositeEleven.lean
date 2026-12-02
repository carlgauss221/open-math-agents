import Erdos1052Z11NearTwoParentCompositeElevenRows
import Erdos1052Z11NearLastSmallCoreFactorBudget
import Erdos1052Z11NearCoreOnlyCompositeElevenSoundness
import Erdos1052Z11NearNineLargeLastSmallSuccessor
import Erdos1052Z11CompositeElevenHalfAtTwenty
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearTwoParentCompositeEleven

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991
  (closePrimes coreWith2179742219647188991 floor_and_cases_of_balance)
open OMA.Erdos1052Z11CompositeElevenHalfAtTwenty (core45_eleven_half_cases_at_twenty)
open OMA.Erdos1052Z11NearNineCatalogData (nearNinePrimeList)
open OMA.Erdos1052Z11NearMinimumSupport (availableFactors)
open OMA.Erdos1052Z11CompositeElevenHalfDataAtTwenty (compositeElevenHalfIndicesAtTwenty)
open OMA.Erdos1052Z11NearLastSmallSeedSuccessor (nearLastSmallAvailableFactors)
open OMA.Erdos1052Z11NearLastSmallCoefficientPairs
  (nearLastSmallCoefficientPairs nearLastSmallParityCoefficientPairs
    near_last_small_two_parent_parity_coefficient_maxima)
open OMA.Erdos1052Z11NearNineLargeLastSmallSuccessor
  (core45_near_remaining_small_successor_at_twenty_of_nine_large)
open OMA.Erdos1052Z11NearLastSmallCoreMultipliers
  (lastSmallSuccessorCap nearLastSmallMultipliersAtPower near_last_small_multiplier_mem)
open OMA.Erdos1052Z11NearCoreOnlyCompositeElevenRows (coreOnlyCompositeElevenCheck)
open OMA.Erdos1052Z11NearCoreOnlyCompositeElevenSoundness
  (near_core_only_last_small_not_dvd_composite_eleven not_dvd_composite_eleven_of_checked_candidate)
open OMA.Erdos1052Z11NearLastSmallCoreFactorBudget (near_last_small_core_factor_budget)
open OMA.Erdos1052Z11NearTwoParentCompositeElevenRows
  (mem_near_two_parent_composite_eleven_parents near_two_parent_composite_eleven_check_of_mem)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 22000
set_option maxHeartbeats 12000000

private theorem checked_candidate_of_two_parent_shape {x p q j : ℕ}
    (hx : x ≤ 10 ^ 45 - 36)
    (hp : p ∈ closePrimes ∨ p ∈ nearNinePrimeList) (hq : q ∈ closePrimes ∨ q ∈ nearNinePrimeList)
    (hpLo : 25364273089539473407 ≤ p) (hqLo : 25364273089539473407 ≤ q)
    (hNe : p ≠ q) (hj : j = 0 ∨ j = 2 ∨ j = 4)
    (hEq : x + 1 = 2 * 11 ^ j * p * q) : coreOnlyCompositeElevenCheck x = true := by
  have hFit : 2 * 11 ^ j * p * q ≤ 10 ^ 45 - 35 := hEq ▸ (by omega : x + 1 ≤ 10 ^ 45 - 35)
  have hTwo : 2 ≤ (2 : ℕ) * 11 ^ j := Nat.le_mul_of_pos_right _ (by positivity)
  have hProduct : 2 * p * q ≤ 10 ^ 45 - 35 :=
    (Nat.mul_le_mul_right q (Nat.mul_le_mul_right p hTwo)).trans hFit
  have hpHi : p < 2 * 10 ^ 25 := by
    by_contra! hpBig
    have hLo := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hpBig) hqLo
    exact (by decide +kernel : ¬ 2 * (2 * 10 ^ 25) * 25364273089539473407 ≤ (10 : ℕ) ^ 45 - 35)
      (hLo.trans hProduct)
  have hqHi : q < 2 * 10 ^ 25 := by
    by_contra! hqBig
    have hLo := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hpLo) hqBig
    exact (by decide +kernel : ¬ 2 * 25364273089539473407 * (2 * 10 ^ 25) ≤ (10 : ℕ) ^ 45 - 35)
      (hLo.trans hProduct)
  have hpMem := mem_near_two_parent_composite_eleven_parents hp hpHi
  have hqMem := mem_near_two_parent_composite_eleven_parents hq hqHi
  have hX : 2 * 11 ^ j * p * q - 1 = x := by omega
  rcases lt_or_gt_of_ne hNe with hOrder | hOrder
  · simpa only [hX] using near_two_parent_composite_eleven_check_of_mem hpMem hqMem hOrder hj hFit
  · have hSwap : 2 * 11 ^ j * q * p = 2 * 11 ^ j * p * q := by ac_rfl
    simpa only [hSwap,hX] using
      near_two_parent_composite_eleven_check_of_mem hqMem hpMem hOrder hj (hSwap.symm ▸ hFit)

private theorem near_last_small_seed_j_bounds {a j k : ℕ}
    (hPair : (a,j) ∈ nearLastSmallParityCoefficientPairs k) (ha : a = 1) :
    j ≤ 42 ∧ j % 2 = 0 := by
  have hParity := (Finset.mem_filter.mp hPair).2
  change (a + j) % 2 = 1 at hParity
  have hEven : j % 2 = 0 := by omega
  have hRaw := (Finset.mem_filter.mp hPair).1
  have hjMem := (Finset.mem_product.mp (Finset.mem_filter.mp hRaw).1).2
  change j ∈ Finset.range 43 at hjMem
  have hj : j ≤ 42 := Nat.le_of_lt_succ (Finset.mem_range.mp hjMem)
  exact ⟨hj,hEven⟩

/-- Once the core-only and two-parent cases are excluded, the last small
successor uses exactly one earlier exterior. -/
theorem near_last_small_one_parent_shape_of_obstructions {b c x a j : ℕ} {U F : Finset ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes) (hCut : x ≤ 10 ^ 45 - 36)
    (hUFloor : ∀ d ∈ U.erase c, 25364273089539473407 ≤ d)
    (hF : F ⊆ nearLastSmallAvailableFactors b c U)
    (hFew : (F ∩ U.erase c).card ≤ 2)
    (hPair : (a,j) ∈ nearLastSmallParityCoefficientPairs (F ∩ U.erase c).card)
    (hShape : x + 1 = 2 ^ a * 11 ^ j * ∏ d ∈ F, d)
    (ha : a = 1) (hOne : 1 ≤ (F ∩ U.erase c).card)
    (hNoPair : ∀ {p q : ℕ}, p ∈ U.erase c → q ∈ U.erase c → p ≠ q →
      (j = 0 ∨ j = 2 ∨ j = 4) → x + 1 = 2 * 11 ^ j * p * q → False) :
    ∃ j : ℕ, j ≤ 42 ∧ j % 2 = 0 ∧
      ∃ p ∈ U.erase c, 25364273089539473407 ≤ p ∧
        ∃ D ⊆ availableFactors b c, D.card ≤ 2 ∧
          x + 1 = 2 * 11 ^ j * p * ∏ d ∈ D, d := by
  let J := F ∩ U.erase c
  let D := F \ U.erase c
  obtain ⟨hj,hEven⟩ := near_last_small_seed_j_bounds hPair ha
  have hSeedShape : x + 1 = 2 * 11 ^ j * ∏ d ∈ F, d := by simpa only [ha,pow_one] using hShape
  have hAvail (d : ℕ) (hd : d ∈ F) : d ∈ availableFactors b c ∨ d ∈ U.erase c :=
    Finset.mem_union.mp (Finset.mem_filter.mp (hF hd)).1
  have hBudget := near_last_small_core_factor_budget hb hc hUFloor hF (show 0 < a by omega) hCut hShape
  have hJOne : J.card = 1 := by
    have hJHi : J.card ≤ 2 := hFew
    have hJLo : 1 ≤ J.card := hOne
    have hCases : J.card = 1 ∨ J.card = 2 := by omega
    rcases hCases with hSingle | hTwo
    · exact hSingle
    · have hFInside : F ⊆ U.erase c := hBudget.2 hTwo
      have hFCard : F.card = 2 := (show J = F from Finset.inter_eq_left.mpr hFInside) ▸ hTwo
      obtain ⟨p,q,hNe,hFPair⟩ := Finset.card_eq_two.mp hFCard
      have hpF : p ∈ F := hFPair.symm ▸ Finset.mem_insert_self _ _
      have hqF : q ∈ F := hFPair.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      have hpU := hFInside hpF
      have hqU := hFInside hqF
      have hPair2 : (a,j) ∈ nearLastSmallParityCoefficientPairs 2 := by
        change (a,j) ∈ nearLastSmallParityCoefficientPairs J.card at hPair
        simpa only [hTwo] using hPair
      have hjLo := (near_last_small_two_parent_parity_coefficient_maxima.1 (a,j) hPair2).1
      change j < 6 at hjLo
      have hjCases : j = 0 ∨ j = 2 ∨ j = 4 := by omega
      have hTwoShape : x + 1 = 2 * 11 ^ j * p * q := by
        rw [hSeedShape,hFPair,Finset.prod_insert (by simpa using hNe),Finset.prod_singleton,Nat.mul_assoc (2 * 11 ^ j) p q]
      exact (hNoPair hpU hqU hNe hjCases hTwoShape).elim
  obtain ⟨p,hSingle⟩ := Finset.card_eq_one.mp hJOne
  have hpJ : p ∈ J := hSingle.symm ▸ Finset.mem_singleton_self p
  have hpU : p ∈ U.erase c := (Finset.mem_inter.mp hpJ).2
  have hDCore : D ⊆ availableFactors b c := fun d hd =>
    (hAvail d (Finset.mem_sdiff.mp hd).1).resolve_right (Finset.mem_sdiff.mp hd).2
  have hDif : F \ J = D := by
    ext d
    simp only [J,D,Finset.mem_sdiff,Finset.mem_inter]
    exact ⟨fun ⟨hdF, hdNot⟩ => ⟨hdF, fun hdU => hdNot ⟨hdF, hdU⟩⟩,
      fun ⟨hdF, hdOut⟩ => ⟨hdF, fun hdJ => hdOut hdJ.2⟩⟩
  have hFactor : (∏ d ∈ F, d) = p * ∏ d ∈ D, d := by
    calc
      _ = (∏ d ∈ D, d) * ∏ d ∈ J, d := by
        rw [← hDif,Finset.prod_sdiff (show J ⊆ F from Finset.inter_subset_left)]
      _ = _ := by rw [hSingle,Finset.prod_singleton,mul_comm]
  exact ⟨j,hj,hEven,p,hpU,hUFloor p hpU,D,hDCore,hBudget.1 hJOne,
    by rw [hSeedShape,hFactor,Nat.mul_assoc (2 * 11 ^ j) p (∏ d ∈ D, d)]⟩

private theorem one_parent_shape_of_checked_catalogs {b c x t a j : ℕ} {U F : Finset ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes) (hxPrime : x.Prime)
    (hxFloor : 25364273089539473407 ≤ x) (hCut : x ≤ 10 ^ 45 - 36)
    (hCatalog : ∀ d ∈ U, d ∈ closePrimes ∨ d ∈ nearNinePrimeList)
    (hUFloor : ∀ d ∈ U.erase c, 25364273089539473407 ≤ d)
    (htMem : t ∈ compositeElevenHalfIndicesAtTwenty)
    (hF : F ⊆ nearLastSmallAvailableFactors b c U)
    (hFew : (F ∩ U.erase c).card ≤ 2)
    (hPair : (a,j) ∈ nearLastSmallParityCoefficientPairs (F ∩ U.erase c).card)
    (hShape : x + 1 = 2 ^ a * 11 ^ j * ∏ d ∈ F, d)
    (ha : a = 1) (hRawSeed : x ∣ 1 + 11 ^ (2 * t)) :
    ∃ j : ℕ, j ≤ 42 ∧ j % 2 = 0 ∧
      ∃ p ∈ U.erase c, 25364273089539473407 ≤ p ∧
        ∃ D ⊆ availableFactors b c, D.card ≤ 2 ∧
          x + 1 = 2 * 11 ^ j * p * ∏ d ∈ D, d := by
  let J := F ∩ U.erase c
  obtain ⟨hj,hEven⟩ := near_last_small_seed_j_bounds hPair ha
  have hSeedShape : x + 1 = 2 * 11 ^ j * ∏ d ∈ F, d := by simpa only [ha,pow_one] using hShape
  have hAvail (d : ℕ) (hd : d ∈ F) : d ∈ availableFactors b c ∨ d ∈ U.erase c :=
    Finset.mem_union.mp (Finset.mem_filter.mp (hF hd)).1
  have hOne : 1 ≤ J.card := by
    by_contra! hNone
    have hZero : J.card = 0 := by omega
    have hEmpty : J = ∅ := Finset.card_eq_zero.mp hZero
    have hFCore : F ⊆ availableFactors b c := by
      intro d hd
      refine (hAvail d hd).resolve_right fun hU => ?_
      have hInter : d ∈ J := Finset.mem_inter.mpr ⟨hd,hU⟩
      rw [hEmpty] at hInter
      exact Finset.notMem_empty d hInter
    have hFit : x + 1 ≤ lastSmallSuccessorCap :=
      Nat.add_le_add_right (hCut.trans (Nat.sub_le _ _)) 1
    have hMul : x + 1 ∈ nearLastSmallMultipliersAtPower b c j :=
      hSeedShape.symm ▸ near_last_small_multiplier_mem hb hc hFCore (hSeedShape ▸ hFit)
    exact near_core_only_last_small_not_dvd_composite_eleven hb hc hj hEven
      hxPrime hxFloor hCut htMem hMul hRawSeed
  refine near_last_small_one_parent_shape_of_obstructions hb hc hCut hUFloor hF hFew
    hPair hShape ha hOne ?_
  intro p q hpU hqU hNe hjCases hTwoShape
  have hCell := checked_candidate_of_two_parent_shape hCut
    (hCatalog p (Finset.mem_of_mem_erase hpU)) (hCatalog q (Finset.mem_of_mem_erase hqU))
    (hUFloor p hpU) (hUFloor q hqU) hNe hjCases hTwoShape
  exact not_dvd_composite_eleven_of_checked_candidate hxPrime hxFloor hCut htMem hCell hRawSeed

/-- An eleven-seed divisor in the remaining small position with a composite
half-index has a successor with exactly one earlier non-close exterior
and at most two available core factors. -/
theorem core45_near_last_small_composite_eleven_seed_one_parent_at_twenty {n b c : ℕ}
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
        (∀ d ∈ U, d ∈ closePrimes ∨ d ∈ nearNinePrimeList) ∧
        ∃ x ∈ T \ U, S \ U = {x} ∧ x.Prime ∧ x ≤ 10 ^ 45 - 36 ∧
          (x ∣ 1 + 11 ^ e →
            ∃ j : ℕ, j ≤ 42 ∧ j % 2 = 0 ∧
              ∃ p ∈ U.erase c, 25364273089539473407 ≤ p ∧
                ∃ D ⊆ availableFactors b c, D.card ≤ 2 ∧
                  x + 1 = 2 * 11 ^ j * p * ∏ d ∈ D, d) := by
  intro P C T S G e hCount hNine hComp
  obtain ⟨u₁,u₂,u₃,u₄,u₅,u₆,u₇,u₈,u₉,x,_,hUS,hUCard,hcU,hCatalog,hOnly,hxPrime,hxOut,_,_,hCut,_,_,
    a,j,F,hF,hFew,hPair,hShape,_,hSeedA⟩ :=
    core45_near_remaining_small_successor_at_twenty_of_nine_large h hS hm4 he4 hb hCore hc hcD hCount hNine
  let U := ([c,u₁,u₂,u₃,u₄,u₅,u₆,u₇,u₈,u₉] : List ℕ).toFinset
  refine ⟨U,hUS,hUCard,hcU,hCatalog,x,hxOut,hOnly,hxPrime,hCut,?_⟩
  intro hSeed
  have ha : a = 1 := hSeedA (Or.inr hSeed)
  obtain ⟨hP,hBalance,hCP⟩ := balance_of_n_with_core h hS hb hCore
  have hFloor (d : ℕ) (hd : d ∈ T) : 25364273089539473407 ≤ d :=
    (floor_and_cases_of_balance hP hBalance hm4 he4 hb hCP d
      (Finset.mem_sdiff.mp hd).1 (Finset.mem_sdiff.mp hd).2).1
  have hxFloor : 25364273089539473407 ≤ x := hFloor x (Finset.mem_sdiff.mp hxOut).1
  have hUFloor (d : ℕ) (hd : d ∈ U.erase c) : 25364273089539473407 ≤ d :=
    hFloor d (Finset.mem_of_mem_filter _ (hUS (Finset.mem_of_mem_erase hd)))
  have htMem :=
    (core45_eleven_half_cases_at_twenty h hS hm4 he4 hb hCore hCount).resolve_left hComp
  have he : 2 * (e / 2) = e := by change e % 4 = 2 at he4; omega
  have hRawSeed : x ∣ 1 + 11 ^ (2 * (e / 2)) := he.symm ▸ hSeed
  exact one_parent_shape_of_checked_catalogs hb hc hxPrime hxFloor hCut hCatalog hUFloor
    htMem hF hFew hPair hShape ha hRawSeed

#print axioms near_last_small_one_parent_shape_of_obstructions
#print axioms core45_near_last_small_composite_eleven_seed_one_parent_at_twenty

end OMA.Erdos1052Z11NearTwoParentCompositeEleven
