import Erdos1052Z11NearExactTenBaseCuts
import Erdos1052Z11NearExactTenSixthSuccessorShapes
import Erdos1052Z11NearExactTenSixthCoreCandidates
import Erdos1052Z11NearExactTenSixthSourceCandidates
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearExactTenSixthCandidateCases

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NearExteriorGapData (near_core_data)
open OMA.Erdos1052Z11ExteriorSeedBounds (abundance_eq_of_balance)
open OMA.Erdos1052Z11NearFourBounds
  (nearProducts near_products_eq near_weight_eq threshold_lt_of_balance)
open OMA.Erdos1052Z11TenPrefixRanges (lowerThreshold)
open OMA.Erdos1052Z11NearMinimumSupport (availableFactors available_factors_subset_insert excludedFactor)
open OMA.Erdos1052Z11NearMinimumCandidates (nearMinimumCandidates)
open OMA.Erdos1052Z11NearSecondCandidates (nearSecondCandidates)
open OMA.Erdos1052Z11NearThirdCandidates (nearThirdCandidates)
open OMA.Erdos1052Z11NearThirdSupport
  (third_available_factors_data excluded_factor_not_dvd_third_successor)
open OMA.Erdos1052Z11NearFourthExterior (nearFourthCandidates)
open OMA.Erdos1052Z11NearFifthCandidateCases (nearFifthCandidates)
open OMA.Erdos1052Z11NearFifthSuccessorShapes (near_fifth_successor_shape)
open OMA.Erdos1052Z11NearFifthCoreCandidates (nearFifthHighCoreCandidates near_fifth_high_core_cases)
open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts remainingCountCutoff)
open OMA.Erdos1052Z11NearExactTenSixthSupport (near_prefix_products_data)
open OMA.Erdos1052Z11NearExactTenBaseCuts (near_exact_ten_base_sixth_cut)
open OMA.Erdos1052Z11NearExactTenSixthSuccessorShapes (near_exact_ten_sixth_successor_shape)
open OMA.Erdos1052Z11NearExactTenSixthCoreCandidates
  (nearExactTenSixthHighCoreCandidates near_exact_ten_sixth_high_core_cases)
open OMA.Erdos1052Z11NearExactTenSixthSourceCandidates
  (nearExactTenSixthSourceCandidates near_exact_ten_sixth_source_cases)
open OMA.Erdos1052Z11NearEightCandidates
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private W from Erdos1052Z11Without240283
open private supported_eleven from Erdos1052Z11UniqueSource862117
open private first_floor mem_base_tail from Erdos1052Z11ExcludeNearExactSix
open private prime_of_mem_closePrimes from Erdos1052Z11LeastPrimeCandidatesAfterCore45
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 22000
set_option maxHeartbeats 7000000
set_option exponentiation.threshold 512

/-- Core-only candidates across the lower and newly certified ranges. -/
def nearExactTenSixthCoreCandidates (b c : ℕ) : Finset ℕ :=
  (nearEightCoreCandidates b c 4 ∪ nearFifthHighCoreCandidates b c) ∪
    nearExactTenSixthHighCoreCandidates b c

/-- Candidates for the sixth minimum when the enlarged core has ten exterior primes. -/
def nearExactTenSixthCandidates (b c p q r s t : ℕ) : Finset ℕ :=
  let U : Finset ℕ := {p,q,r,s,t}
  let R := nearPrefixProducts b c [p,q,r,s,t]
  let used := (insert s (insert r (insert q (insert p (availableFactors b c))))).filter
    fun d => ∃ x ∈ U, d ∣ x + 1
  (nearExactTenSixthCoreCandidates b c ∪ U.biUnion nearExactTenSixthSourceCandidates).filter
    fun u => t < u ∧ lowerThreshold R < u ∧ u < remainingCountCutoff 4 R ∧
      ¬ excludedFactor c ∣ u + 1 ∧ ∀ d ∈ used, ¬ d ∣ u + 1

/-- At exactly ten exteriors outside the original core, the first six
minima beyond the enlarged core satisfy their catalogs directly on n. -/
theorem near_exact_ten_sixth_exterior_cases {n b c : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n)
    (hExact : let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
      (P \ coreWith2179742219647188991 b).card = 10) :
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
    let D := insert c (coreWith2179742219647188991 b)
    ∃ p ∈ P \ D, ∃ q ∈ P \ insert p D, ∃ r ∈ P \ insert q (insert p D),
      ∃ s ∈ P \ insert r (insert q (insert p D)),
      ∃ t ∈ P \ insert s (insert r (insert q (insert p D))),
      ∃ u ∈ P \ insert t (insert s (insert r (insert q (insert p D)))),
      p ∈ nearMinimumCandidates b c ∧ q ∈ nearSecondCandidates b c p ∧
      r ∈ nearThirdCandidates b c p q ∧ s ∈ nearFourthCandidates b c p q r ∧
      t ∈ nearFifthCandidates b c p q r s ∧ u ∈ nearExactTenSixthCandidates b c p q r s t ∧
      p < q ∧ q < r ∧ r < s ∧ s < t ∧ t < u ∧
      p < remainingCountCutoff 9 (nearPrefixProducts b c []) ∧
      q < remainingCountCutoff 8 (nearPrefixProducts b c [p]) ∧
      r < remainingCountCutoff 7 (nearPrefixProducts b c [p,q]) ∧
      s < remainingCountCutoff 6 (nearPrefixProducts b c [p,q,r]) ∧
      t < remainingCountCutoff 5 (nearPrefixProducts b c [p,q,r,s]) ∧
      u < remainingCountCutoff 4 (nearPrefixProducts b c [p,q,r,s,t]) ∧ u < 33 * 10 ^ 27 ∧
      (P \ insert u (insert t (insert s (insert r (insert q (insert p D)))))).card = 3 ∧
      (∀ x ∈ P \ D, p ≤ x) ∧ (∀ x ∈ P \ insert p D, q ≤ x) ∧
      (∀ x ∈ P \ insert q (insert p D), r ≤ x) ∧
      (∀ x ∈ P \ insert r (insert q (insert p D)), s ≤ x) ∧
      (∀ x ∈ P \ insert s (insert r (insert q (insert p D))), t ≤ x) ∧
      ∀ x ∈ P \ insert t (insert s (insert r (insert q (insert p D)))), u ≤ x := by
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
  let D := insert c (coreWith2179742219647188991 b)
  obtain ⟨hP, E, hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  obtain ⟨_, hc2, hc11⟩ := near_core_data hb hc
  have hcP : c ∈ P := Finset.mem_filter.mpr
    ⟨Finset.mem_erase.mpr ⟨hc2, Nat.mem_primeFactors.mpr
      ⟨prime_of_mem_closePrimes hc, hcD, h.2.ne'⟩⟩, by simpa using hc11⟩
  obtain ⟨p, hp, q, hq, r, hr, s, hs, t, ht, u, hu, hpList, hqList, hrList, hsList, htList,
    hpq, hqr, hrs, hst, htu, hpCut, hqCut, hrCut, hsCut, htCut, _, huCut, huBound, hThree,
    hpMin, hqMin, hrMin, hsMin, htMin, huMin⟩ :=
    near_exact_ten_base_sixth_cut h hS hm4 he4 hb hCore hc hcD hExact
  let Dp := insert p D
  let Dq := insert q Dp
  let Dr := insert r Dq
  let Ds := insert s Dr
  let Dt := insert t Ds
  let xs : List ℕ := [p,q,r,s,t]
  let U : Finset ℕ := {p,q,r,s,t}
  have hDP : D ⊆ P := Finset.insert_subset hcP hCoreP
  have hDp : D ⊆ Dp := Finset.subset_insert p D
  have hDq : D ⊆ Dq := hDp.trans (Finset.subset_insert q Dp)
  have hDr : D ⊆ Dr := hDq.trans (Finset.subset_insert r Dq)
  have hDs : D ⊆ Ds := hDr.trans (Finset.subset_insert s Dr)
  have hOuter (x : ℕ) (hx : x ∈ xs) : x ∈ P \ D := by
    simp only [xs, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact hp
    · exact mem_base_tail hDp hq
    · exact mem_base_tail hDq hr
    · exact mem_base_tail hDr hs
    · exact mem_base_tail hDs ht
  have hDistinct : xs.Nodup := by
    simp [xs]
    omega
  have hUList_eq : xs.toFinset = U := by
    ext x
    simp [U, xs]
  have hUList (x : ℕ) (hx : x ∈ U) : x ∈ xs :=
    List.mem_toFinset.mp (hUList_eq.symm ▸ hx)
  have hUnion : D ∪ U = Dt := by
    ext x
    simp [U, Dt, Ds, Dr, Dq, Dp, or_left_comm]
  have hDtP : Dt ⊆ P := hUnion ▸ Finset.union_subset hDP
    (fun x hx => (Finset.mem_sdiff.mp (hOuter x (hUList x hx))).1)
  obtain ⟨hDen, hW0⟩ := near_prefix_products_data hP hb hc hDP hDistinct hOuter
  have hW : (∏ x ∈ Dt, W x) =
      ((nearPrefixProducts b c xs).1 : ℚ) / (nearPrefixProducts b c xs).2 := by
    rw [← hUnion, ← hUList_eq]
    exact hW0
  have huPrime := (hP u (Finset.mem_sdiff.mp hu).1).1
  have hpPos := (hP p (Finset.mem_sdiff.mp hp).1).1.pos
  have hDen0 : 0 < (nearProducts b c).2 := by
    rw [near_products_eq hb hc]
    exact Finset.prod_pos fun x hx => (hP x (hDP hx)).1.pos
  have hAbundance := abundance_eq_of_balance hP E
  have hpThreshold := threshold_lt_of_balance hDP hp hpPos hDen0
    (near_weight_eq hb hc hP hDP) hAbundance
  have hpFloor : 41000000000000000000 < p := (first_floor hb hc).trans_lt hpThreshold
  have hqFloor := hpFloor.trans hpq
  have hrFloor := hqFloor.trans hqr
  have hsFloor := hrFloor.trans hrs
  have htFloor := hsFloor.trans hst
  have huFloor : 41000000000000000000 < u := htFloor.trans htu
  have huThreshold := threshold_lt_of_balance hDtP hu huPrime.pos hDen hW hAbundance
  have hU : U ⊆ P \ D := fun x hx => hOuter x (hUList x hx)
  have hUFloors (x : ℕ) (hx : x ∈ U) : 41000000000000000000 ≤ x := by
    have hxList : x ∈ xs := hUList x hx
    simp only [xs, List.mem_cons, List.not_mem_nil, or_false] at hxList
    rcases hxList with rfl | rfl | rfl | rfl | rfl
    · exact hpFloor.le
    · exact hqFloor.le
    · exact hrFloor.le
    · exact hsFloor.le
    · exact htFloor.le
  have huSieveBound : u < 41 * 10 ^ 27 := huBound.trans (by decide)
  have hSource (a j d : ℕ) (ha : 1 ≤ a) (hA : a ≤ 29) (hJ : j ≤ 8)
      (hd : d ∈ U) (hShape : u + 1 = 2 ^ a * 11 ^ j * d) :
      u ∈ nearExactTenSixthCoreCandidates b c ∪ U.biUnion nearExactTenSixthSourceCandidates :=
    Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨d, hd, near_exact_ten_sixth_source_cases huPrime huFloor huSieveBound ha hA hJ hShape⟩)
  have hEligible : u ∈ nearExactTenSixthCoreCandidates b c ∪ U.biUnion nearExactTenSixthSourceCandidates := by
    by_cases hLow : u < 22 * 10 ^ 26
    · rcases near_fifth_successor_shape hP E hm4 he4 hb hc hDP hU hUFloors
        (hUnion.symm ▸ hu) (hUnion.symm ▸ huMin) hLow with
        ⟨a, j, F, ha, hA, hJ, hF, hCard, hShape⟩ | ⟨a, j, d, ha, hA, hJ, hd, hShape⟩
      · have hCoreLow : u ∈ nearEightCoreCandidates b c 4 ∪ nearFifthHighCoreCandidates b c := by
          by_cases hlo : u < 94 * 10 ^ 24
          · have hRank : u < nearEightLimit 4 := hlo
            exact Finset.mem_union_left _
              (near_eight_core_cases hb hc huPrime huFloor hRank
                (hF.trans (available_factors_subset_insert b c)) hCard ha hShape)
          · exact Finset.mem_union_right _
              (near_fifth_high_core_cases hb hc huPrime (Nat.le_of_not_gt hlo) hLow
                hF hCard ha hA hJ hShape)
        exact Finset.mem_union_left _ (Finset.mem_union_left _ hCoreLow)
      · exact hSource a j d ha (hA.trans (by decide)) (hJ.trans (by decide)) hd hShape
    · rcases near_exact_ten_sixth_successor_shape hP E hm4 he4 hb hc hDP hU hUFloors
        (hUnion.symm ▸ hu) (hUnion.symm ▸ huMin) huSieveBound with
        ⟨a, j, F, ha, hA, hJ, hF, hCard, hShape⟩ | ⟨a, j, d, ha, hA, hJ, hd, hShape⟩
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (near_exact_ten_sixth_high_core_cases hb hc huPrime (Nat.le_of_not_gt hLow) huSieveBound
            hF hCard ha hA hJ hShape))
      · exact hSource a j d ha hA hJ hd hShape
  have hDqDt : Dq ⊆ Dt :=
    (Finset.subset_insert r Dq).trans ((Finset.subset_insert s Dr).trans (Finset.subset_insert t Ds))
  have huOld := Finset.sdiff_subset_sdiff_right P hDqDt hu
  have hNoClose := excluded_factor_not_dvd_third_successor hP E hb hc hDP huOld
  have huList : u ∈ nearExactTenSixthCandidates b c p q r s t := by
    refine Finset.mem_filter.mpr ⟨hEligible, htu, huThreshold, huCut, hNoClose, ?_⟩
    intro d hd hDvd
    obtain ⟨hdSet, x, hxU, hxDvd⟩ := Finset.mem_filter.mp hd
    obtain ⟨_, hSub, hNoEleven, _, _⟩ := third_available_factors_data hP E hb hc hDP hp hq
    have hdDs : d ∈ Ds := Finset.insert_subset_insert s (Finset.insert_subset_insert r hSub) hdSet
    have hdDt : d ∈ Dt := Finset.mem_insert_of_mem hdDs
    obtain ⟨hdPrime, hdTwo⟩ := hP d (hDtP hdDt)
    have hdEleven : d ≠ 11 := by
      intro hEq
      rcases Finset.mem_insert.mp hdSet with hsEq | hrSet
      · omega
      · rcases Finset.mem_insert.mp hrSet with hrEq | hOld
        · omega
        · exact hNoEleven (hEq ▸ hOld)
    have hxDt : x ∈ Dt := hUnion ▸ Finset.mem_union_right D hxU
    have hUnique := (facts hP (supported_eleven (e := n.factorization 11)) E).2.2.1
    have heq := hUnique d hdPrime hdTwo (by simpa using hdEleven)
      u (Finset.mem_sdiff.mp hu).1 x (hDtP hxDt) hDvd hxDvd
    exact (Finset.mem_sdiff.mp hu).2 (heq.symm ▸ hxDt)
  exact ⟨p,hp,q,hq,r,hr,s,hs,t,ht,u,hu,hpList,hqList,hrList,hsList,htList,huList,
    hpq,hqr,hrs,hst,htu,hpCut,hqCut,hrCut,hsCut,htCut,huCut,huBound,hThree,
    hpMin,hqMin,hrMin,hsMin,htMin,huMin⟩

end OMA.Erdos1052Z11NearExactTenSixthCandidateCases
