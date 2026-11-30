import Erdos1052Z11NearExactTwelveSixthCut
import Erdos1052Z11NearExactTwelveSixthCoreCandidates
import Erdos1052Z11NearExactTwelveSixthSourceCandidates
import Erdos1052Z11NearExactTenSixthCandidateCases
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearExactTwelveSixthCandidateCases

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NearExteriorGapData (near_core_data)
open OMA.Erdos1052Z11ExteriorSeedBounds (abundance_eq_of_balance)
open OMA.Erdos1052Z11NearFourBounds
  (nearProducts near_products_eq near_weight_eq threshold_lt_of_balance)
open OMA.Erdos1052Z11NearMinimumSupport (availableFactors available_factors_data available_factors_subset_insert excludedFactor)
open OMA.Erdos1052Z11TenPrefixRanges (lowerThreshold)
open OMA.Erdos1052Z11NearMinimumCandidates (nearMinimumCandidates)
open OMA.Erdos1052Z11NearSecondCandidates (nearSecondCandidates)
open OMA.Erdos1052Z11NearThirdCandidates (nearThirdCandidates)
open OMA.Erdos1052Z11NearFourthExterior (nearFourthCandidates)
open OMA.Erdos1052Z11NearFifthCandidateCases (nearFifthCandidates)
open OMA.Erdos1052Z11NearThirdSupport (excluded_factor_not_dvd_third_successor)
open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts remainingCountCutoff)
open OMA.Erdos1052Z11NearExactTenSixthCandidateCases
  (nearExactTenSixthCandidates nearExactTenSixthCoreCandidates)
open OMA.Erdos1052Z11NearFifthSuccessorShapes (near_fifth_successor_shape)
open OMA.Erdos1052Z11NearFifthCoreCandidates (nearFifthHighCoreCandidates near_fifth_high_core_cases)
open OMA.Erdos1052Z11NearExactTenSixthCoreCandidates (near_exact_ten_sixth_high_core_cases)
open OMA.Erdos1052Z11NearExactTenSixthSourceCandidates
  (nearExactTenSixthSourceCandidates near_exact_ten_sixth_source_cases)
open OMA.Erdos1052Z11NearExactTwelveSixthCoreCandidates
  (nearExactTwelveSixthHighCoreCandidates near_exact_twelve_sixth_high_core_cases)
open OMA.Erdos1052Z11NearExactTwelveSixthSourceCandidates
  (nearExactTwelveSixthSourceCandidates near_exact_twelve_sixth_source_cases near_exact_ten_sixth_source_subset)
open OMA.Erdos1052Z11NearExactTwelveSixthCut (near_exact_twelve_sixth_cut)
open OMA.Erdos1052Z11NearEightCandidates
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private supported_eleven from Erdos1052Z11UniqueSource862117
open private first_floor mem_base_tail from Erdos1052Z11ExcludeNearExactSix
open private prime_of_mem_closePrimes from Erdos1052Z11LeastPrimeCandidatesAfterCore45
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private bounded_successor_exponents from Erdos1052Z11NearSixSuccessorShapes

set_option maxRecDepth 22000
set_option maxHeartbeats 7000000
set_option exponentiation.threshold 512

/-- The sixth-choice catalog with six exteriors left, after adjoining the close prime. -/
def nearExactTwelveSixthCandidates (b c p q r s t : ℕ) : Finset ℕ :=
  let U : Finset ℕ := {p,q,r,s,t}
  let R := nearPrefixProducts b c [p,q,r,s,t]
  let used := (insert s (insert r (insert q (insert p (availableFactors b c))))).filter
    fun d => ∃ x ∈ U, d ∣ x + 1
  ((nearExactTenSixthCoreCandidates b c ∪ nearExactTwelveSixthHighCoreCandidates b c) ∪
    U.biUnion nearExactTwelveSixthSourceCandidates).filter
    fun u => t < u ∧ lowerThreshold R < u ∧ u < remainingCountCutoff 6 R ∧
      ¬ excludedFactor c ∣ u + 1 ∧ ∀ d ∈ used, ¬ d ∣ u + 1

/-- Successor shapes and the sixth cutoff give both sixth-prime catalog checks. -/
theorem sixth_candidate_memberships_of_cut {n b c p q r s t u : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n)
    (hpq : p < q) (hqr : q < r) (hrs : r < s) (hst : s < t) (htu : t < u) :
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
    let D := insert c (coreWith2179742219647188991 b)
    let Dt := insert t (insert s (insert r (insert q (insert p D))))
    let R := nearPrefixProducts b c [p,q,r,s,t]
    p ∈ P \ D → q ∈ P \ insert p D → r ∈ P \ insert q (insert p D) →
    s ∈ P \ insert r (insert q (insert p D)) →
    t ∈ P \ insert s (insert r (insert q (insert p D))) → u ∈ P \ Dt →
    (∀ x ∈ P \ D, p ≤ x) → (∀ x ∈ P \ Dt, u ≤ x) →
    lowerThreshold R ≤ 8 * 10 ^ 27 → lowerThreshold R < u →
    u < remainingCountCutoff 6 R → u < 481 * 10 ^ 26 →
    ((∃ a j : ℕ, ∃ F : Finset ℕ, 1 ≤ a ∧ a ≤ 95 ∧ j ≤ 27 ∧ F ⊆ availableFactors b c ∧
      F.card ≤ 3 ∧ u + 1 = 2 ^ a * 11 ^ j * ∏ d ∈ F, d) ∨
      (∃ a j d : ℕ, 1 ≤ a ∧ a ≤ 30 ∧ j ≤ 8 ∧ d ∈ ([p,q,r,s,t] : List ℕ).toFinset ∧
        u + 1 = 2 ^ a * 11 ^ j * d)) →
    u ∈ nearExactTwelveSixthCandidates b c p q r s t ∧
      (u < remainingCountCutoff 4 R → u ∈ nearExactTenSixthCandidates b c p q r s t) := by
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
  let D := insert c (coreWith2179742219647188991 b)
  obtain ⟨hP, E, hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  obtain ⟨_, hc2, hc11⟩ := near_core_data hb hc
  have hcP : c ∈ P := Finset.mem_filter.mpr
    ⟨Finset.mem_erase.mpr ⟨hc2, Nat.mem_primeFactors.mpr
      ⟨prime_of_mem_closePrimes hc, hcD, h.2.ne'⟩⟩, by simpa using hc11⟩
  change p ∈ P \ D → _
  intro hp hq hr hs ht hu hpMin huMin hT5 huThreshold huCut huBound hShape
  let Dp := insert p D
  let Dq := insert q Dp
  let Dr := insert r Dq
  let Ds := insert s Dr
  let Dt := insert t Ds
  let U : Finset ℕ := {p,q,r,s,t}
  let R := nearPrefixProducts b c [p,q,r,s,t]
  have hUList : ([p,q,r,s,t] : List ℕ).toFinset = U := by
    ext d
    simp [U]
  rw [hUList] at hShape
  have hDP : D ⊆ P := Finset.insert_subset hcP hCoreP
  have hDpP : Dp ⊆ P := Finset.insert_subset (Finset.mem_sdiff.mp hp).1 hDP
  have hDqP : Dq ⊆ P := Finset.insert_subset (Finset.mem_sdiff.mp hq).1 hDpP
  have hDrP : Dr ⊆ P := Finset.insert_subset (Finset.mem_sdiff.mp hr).1 hDqP
  have hDsP : Ds ⊆ P := Finset.insert_subset (Finset.mem_sdiff.mp hs).1 hDrP
  have hDtP : Dt ⊆ P := Finset.insert_subset (Finset.mem_sdiff.mp ht).1 hDsP
  have hDp : D ⊆ Dp := Finset.subset_insert p D
  have hDq : D ⊆ Dq := hDp.trans (Finset.subset_insert q Dp)
  have hDr : D ⊆ Dr := hDq.trans (Finset.subset_insert r Dq)
  have hDs : D ⊆ Ds := hDr.trans (Finset.subset_insert s Dr)
  have hUnion : D ∪ U = Dt := by
    ext x
    simp [U, Dt, Ds, Dr, Dq, Dp, or_left_comm]
  have hU : U ⊆ P \ D := by
    intro d hd
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact hp
    · exact mem_base_tail hDp hq
    · exact mem_base_tail hDq hr
    · exact mem_base_tail hDr hs
    · exact mem_base_tail hDs ht
  have huPrime := (hP u (Finset.mem_sdiff.mp hu).1).1
  have hDen0 : 0 < (nearProducts b c).2 := by
    rw [near_products_eq hb hc]
    exact Finset.prod_pos fun x hx => (hP x (hDP hx)).1.pos
  have hpThreshold := threshold_lt_of_balance hDP hp (hP p (Finset.mem_sdiff.mp hp).1).1.pos hDen0
    (near_weight_eq hb hc hP hDP) (abundance_eq_of_balance hP E)
  have hpFloor := (first_floor hb hc).trans_lt hpThreshold
  have huFloor := hpFloor.trans (hpq.trans (hqr.trans (hrs.trans (hst.trans htu))))
  have hUFloors (d : ℕ) (hd : d ∈ U) : 41000000000000000000 ≤ d :=
    hpFloor.le.trans (hpMin d (hU hd))
  have hSourceOld (a j d : ℕ) (ha : 1 ≤ a) (hA : a ≤ 29) (hJ : j ≤ 8)
      (hd : d ∈ U) (hEq : u + 1 = 2 ^ a * 11 ^ j * d) (huHi : u < 41 * 10 ^ 27) :
      u ∈ nearExactTenSixthCoreCandidates b c ∪ U.biUnion nearExactTenSixthSourceCandidates :=
    Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨d, hd, near_exact_ten_sixth_source_cases huPrime huFloor huHi ha hA hJ hEq⟩)
  have hRawOld (huHi : u < 41 * 10 ^ 27) :
      u ∈ nearExactTenSixthCoreCandidates b c ∪ U.biUnion nearExactTenSixthSourceCandidates := by
    by_cases hLow : u < 22 * 10 ^ 26
    · rcases near_fifth_successor_shape hP E hm4 he4 hb hc hDP hU hUFloors
        (hUnion.symm ▸ hu) (hUnion.symm ▸ huMin) hLow with
        ⟨a, j, F, ha, hA, hJ, hF, hCard, hEq⟩ | ⟨a, j, d, ha, hA, hJ, hd, hEq⟩
      · have hCoreLow : u ∈ nearEightCoreCandidates b c 4 ∪ nearFifthHighCoreCandidates b c := by
          by_cases hlo : u < 94 * 10 ^ 24
          · have hRank : u < nearEightLimit 4 := hlo
            exact Finset.mem_union_left _
              (near_eight_core_cases hb hc huPrime huFloor hRank
                (hF.trans (available_factors_subset_insert b c)) hCard ha hEq)
          · exact Finset.mem_union_right _
              (near_fifth_high_core_cases hb hc huPrime (Nat.le_of_not_gt hlo) hLow
                hF hCard ha hA hJ hEq)
        exact Finset.mem_union_left _ (Finset.mem_union_left _ hCoreLow)
      · exact hSourceOld a j d ha (hA.trans (by decide)) (hJ.trans (by decide)) hd hEq huHi
    · rcases hShape with ⟨a, j, F, ha, hA, hJ, hF, hCard, hEq⟩ |
        ⟨a, j, d, ha, _, hJ, hd, hEq⟩
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (near_exact_ten_sixth_high_core_cases hb hc huPrime (Nat.le_of_not_gt hLow) huHi
            hF hCard ha hA hJ hEq))
      · have hBound : 2 ^ a * 11 ^ j * d ≤ 41 * 10 ^ 27 := by
          rw [← hEq]
          exact Nat.succ_le_of_lt huHi
        obtain ⟨haMax, _⟩ := bounded_successor_exponents (aMax := 29) (jMax := 8)
          ha (hUFloors d hd) hBound
          (by decide +kernel) (by decide +kernel)
        exact hSourceOld a j d ha haMax hJ hd hEq huHi
  have hRawNew :
      u ∈ (nearExactTenSixthCoreCandidates b c ∪ nearExactTwelveSixthHighCoreCandidates b c) ∪
        U.biUnion nearExactTwelveSixthSourceCandidates := by
    rcases hShape with ⟨a, j, F, ha, hA, hJ, hF, hCard, hEq⟩ |
      ⟨a, j, d, ha, hA, hJ, hd, hEq⟩
    · by_cases hOld : u < 41 * 10 ^ 27
      · rcases Finset.mem_union.mp (hRawOld hOld) with hCore | hSrc
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ hCore)
        · obtain ⟨f,hf,hfSource⟩ := Finset.mem_biUnion.mp hSrc
          exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
            ⟨f,hf,near_exact_ten_sixth_source_subset f hfSource⟩)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (near_exact_twelve_sixth_high_core_cases hb hc huPrime (Nat.le_of_not_gt hOld) huBound
            hF hCard ha hA hJ hEq))
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨d, hd, near_exact_twelve_sixth_source_cases huPrime huFloor huBound ha hA hJ hEq⟩)
  have hDqDt : Dq ⊆ Dt :=
    (Finset.subset_insert r Dq).trans ((Finset.subset_insert s Dr).trans (Finset.subset_insert t Ds))
  have hNoClose := excluded_factor_not_dvd_third_successor hP E hb hc hDP
    (Finset.sdiff_subset_sdiff_right P hDqDt hu)
  let used := (insert s (insert r (insert q (insert p (availableFactors b c))))).filter
    fun d => ∃ x ∈ U, d ∣ x + 1
  have hNoUsed (d : ℕ) (hd : d ∈ used) (hDvd : d ∣ u + 1) : False := by
    obtain ⟨hdSet, x, hxU, hxDvd⟩ := Finset.mem_filter.mp hd
    have hSub := (available_factors_data hb hc).2.1
    have hdDs : d ∈ Ds := Finset.insert_subset_insert s (Finset.insert_subset_insert r
      (Finset.insert_subset_insert q (Finset.insert_subset_insert p hSub))) hdSet
    have hdP := hDsP hdDs
    obtain ⟨hdPrime, hdTwo⟩ := hP d hdP
    have hdEleven : d ≠ 11 := by simpa using (Finset.mem_filter.mp hdP).2
    have hxDt : x ∈ Dt := hUnion ▸ Finset.mem_union_right D hxU
    have hUnique := (facts hP (supported_eleven (e := n.factorization 11)) E).2.2.1
    have hEq := hUnique d hdPrime hdTwo (by simpa using hdEleven)
      u (Finset.mem_sdiff.mp hu).1 x (hDtP hxDt) hDvd hxDvd
    exact (Finset.mem_sdiff.mp hu).2 (hEq.symm ▸ hxDt)
  have huList : u ∈ nearExactTwelveSixthCandidates b c p q r s t :=
    Finset.mem_filter.mpr ⟨hRawNew, htu, huThreshold, huCut, hNoClose, hNoUsed⟩
  have huOld (hCut : u < remainingCountCutoff 4 R) : u ∈ nearExactTenSixthCandidates b c p q r s t := by
    have hCap := (Nat.add_le_add_right (Nat.mul_le_mul_left 4 (Nat.add_le_add_right hT5 2)) 1).trans_lt
      (by decide : 4 * (8 * 10 ^ 27 + 2) + 1 < 41 * 10 ^ 27)
    exact Finset.mem_filter.mpr ⟨hRawOld (hCut.trans hCap), htu, huThreshold, hCut, hNoClose, hNoUsed⟩
  exact ⟨huList, huOld⟩

/-- The first six exterior minima lie in their catalogs. If the stricter cutoff
at the sixth also holds, its earlier catalog can be used for the threshold bound. -/
theorem near_exact_twelve_sixth_exterior_cases {n b c : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n)
    (hExact : let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
      (P \ coreWith2179742219647188991 b).card = 12) :
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
    let D := insert c (coreWith2179742219647188991 b)
    ∃ p ∈ P \ D, ∃ q ∈ P \ insert p D, ∃ r ∈ P \ insert q (insert p D),
      ∃ s ∈ P \ insert r (insert q (insert p D)),
      ∃ t ∈ P \ insert s (insert r (insert q (insert p D))),
      ∃ u ∈ P \ insert t (insert s (insert r (insert q (insert p D)))),
      p ∈ nearMinimumCandidates b c ∧ q ∈ nearSecondCandidates b c p ∧
      r ∈ nearThirdCandidates b c p q ∧ s ∈ nearFourthCandidates b c p q r ∧
      t ∈ nearFifthCandidates b c p q r s ∧ u ∈ nearExactTwelveSixthCandidates b c p q r s t ∧
      (u < remainingCountCutoff 4 (nearPrefixProducts b c [p,q,r,s,t]) →
        u ∈ nearExactTenSixthCandidates b c p q r s t) ∧
      p < q ∧ q < r ∧ r < s ∧ s < t ∧ t < u ∧
      p < remainingCountCutoff 11 (nearPrefixProducts b c []) ∧
      q < remainingCountCutoff 10 (nearPrefixProducts b c [p]) ∧
      r < remainingCountCutoff 9 (nearPrefixProducts b c [p,q]) ∧
      s < remainingCountCutoff 8 (nearPrefixProducts b c [p,q,r]) ∧
      t < remainingCountCutoff 7 (nearPrefixProducts b c [p,q,r,s]) ∧
      u < remainingCountCutoff 6 (nearPrefixProducts b c [p,q,r,s,t]) ∧ u < 481 * 10 ^ 26 ∧
      (P \ insert u (insert t (insert s (insert r (insert q (insert p D)))))).card = 5 ∧
      (∀ x ∈ P \ D, p ≤ x) ∧ (∀ x ∈ P \ insert p D, q ≤ x) ∧
      (∀ x ∈ P \ insert q (insert p D), r ≤ x) ∧
      (∀ x ∈ P \ insert r (insert q (insert p D)), s ≤ x) ∧
      (∀ x ∈ P \ insert s (insert r (insert q (insert p D))), t ≤ x) ∧
      ∀ x ∈ P \ insert t (insert s (insert r (insert q (insert p D)))), u ≤ x := by
  obtain ⟨p, hp, q, hq, r, hr, s, hs, t, ht, u, hu, hpList, hqList, hrList, hsList, htList,
    hpq, hqr, hrs, hst, htu, hpCut, hqCut, hrCut, hsCut, htCut, hT5, huThreshold, huCut, huBound,
    hShape, hFive, hpMin, hqMin, hrMin, hsMin, htMin, huMin⟩ :=
    near_exact_twelve_sixth_cut h hS hm4 he4 hb hCore hc hcD hExact
  obtain ⟨huList, huOld⟩ := sixth_candidate_memberships_of_cut h hS hm4 he4 hb hCore hc hcD
    hpq hqr hrs hst htu hp hq hr hs ht hu hpMin huMin hT5 huThreshold huCut huBound hShape
  exact ⟨p, hp, q, hq, r, hr, s, hs, t, ht, u, hu, hpList, hqList, hrList, hsList, htList, huList,
    huOld, hpq, hqr, hrs, hst, htu, hpCut, hqCut, hrCut, hsCut, htCut, huCut, huBound, hFive,
    hpMin, hqMin, hrMin, hsMin, htMin, huMin⟩

end OMA.Erdos1052Z11NearExactTwelveSixthCandidateCases
