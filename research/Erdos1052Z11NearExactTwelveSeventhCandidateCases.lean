import Erdos1052Z11NearExactTwelveSeventhCut
import Erdos1052Z11NearExactTwelveSeventhCoreCandidates
import Erdos1052Z11NearExactTwelveSeventhSourceCandidates
import Batteries.Tactic.OpenPrivate

open scoped BigOperators

namespace OMA.Erdos1052Z11NearExactTwelveSeventhCandidateCases

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NearExteriorGapData (near_core_data)
open OMA.Erdos1052Z11ExteriorSeedBounds (abundance_eq_of_balance)
open OMA.Erdos1052Z11NearFourBounds
  (nearProducts near_products_eq near_weight_eq threshold_lt_of_balance)
open OMA.Erdos1052Z11NearMinimumSupport (availableFactors available_factors_data excludedFactor)
open OMA.Erdos1052Z11TenPrefixRanges (lowerThreshold)
open OMA.Erdos1052Z11NearMinimumCandidates (nearMinimumCandidates)
open OMA.Erdos1052Z11NearSecondCandidates (nearSecondCandidates)
open OMA.Erdos1052Z11NearThirdCandidates (nearThirdCandidates)
open OMA.Erdos1052Z11NearFourthExterior (nearFourthCandidates)
open OMA.Erdos1052Z11NearFifthCandidateCases (nearFifthCandidates)
open OMA.Erdos1052Z11NearExactTwelveSixthCandidateCases (nearExactTwelveSixthCandidates)
open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts remainingCountCutoff)
open OMA.Erdos1052Z11NearExactTwelveSeventhCut (near_exact_twelve_seventh_cut)
open OMA.Erdos1052Z11NearExactTenSeventhSuccessorShapes (excluded_factor_not_dvd_seventh_successor)
open OMA.Erdos1052Z11NearExactTwelveSeventhCoreCandidates
  (nearExactTwelveSeventhCoreCandidates near_exact_twelve_seventh_core_cases)
open OMA.Erdos1052Z11NearExactTwelveSeventhSourceCandidates
  (nearExactTwelveSeventhSourceCandidates near_exact_twelve_seventh_source_cases
    near_exact_twelve_seventh_mixed_source_cases)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private supported_eleven from Erdos1052Z11UniqueSource862117
open private first_floor from Erdos1052Z11ExcludeNearExactSix
open private prime_of_mem_closePrimes from Erdos1052Z11LeastPrimeCandidatesAfterCore45
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 22000
set_option maxHeartbeats 7000000

/-- Allowed successor factors that have already been supplied by an earlier exterior. -/
def seventhUsedFactors (b c : ℕ) (U : Finset ℕ) : Finset ℕ :=
  (availableFactors b c ∪ U).filter fun d => ∃ x ∈ U, d ∣ x + 1

/-- The seventh exterior choices after the first six in the exactly-twelve case. -/
def nearExactTwelveSeventhCandidates (b c p q r s t u : ℕ) : Finset ℕ :=
  let U := ([p,q,r,s,t,u] : List ℕ).toFinset
  let R := nearPrefixProducts b c [p,q,r,s,t,u]
  (nearExactTwelveSeventhCoreCandidates b c ∪
    U.biUnion (nearExactTwelveSeventhSourceCandidates b c)).filter
    fun v => u < v ∧ lowerThreshold R < v ∧ v < remainingCountCutoff 5 R ∧ v < 851 * 10 ^ 27 ∧
      ¬ excludedFactor c ∣ v + 1 ∧ ∀ d ∈ seventhUsedFactors b c U, ¬ d ∣ v + 1

/-- The successor shape and unique sources suffice for seventh-catalog membership. -/
theorem seventh_catalog_of_successor_shape {P : Finset ℕ} {m e b c p q r s t u v : ℕ}
    (hP : ∀ k ∈ P, k.Prime ∧ k ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ k ∈ P, (k + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ k ∈ P, k)
    (hNoEleven : 11 ∉ P) (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hDP : insert c (coreWith2179742219647188991 b) ⊆ P)
    (hUP : ([p,q,r,s,t,u] : List ℕ).toFinset ⊆ P)
    (hv : v ∈ P \ (insert c (coreWith2179742219647188991 b) ∪
      ([p,q,r,s,t,u] : List ℕ).toFinset))
    (hvFloor : 41000000000000000000 < v)
    (huv : u < v)
    (hvThreshold : lowerThreshold (nearPrefixProducts b c [p,q,r,s,t,u]) < v)
    (hvCut : v < remainingCountCutoff 5 (nearPrefixProducts b c [p,q,r,s,t,u]))
    (hvHi : v < 851 * 10 ^ 27)
    (hShape :
      (∃ a j : ℕ, ∃ F : Finset ℕ, 1 ≤ a ∧ a ≤ 99 ∧ j ≤ 28 ∧ F ⊆ availableFactors b c ∧
        F.card ≤ 3 ∧ v + 1 = 2 ^ a * 11 ^ j * ∏ d ∈ F, d) ∨
      (∃ a j d : ℕ, 1 ≤ a ∧ a ≤ 34 ∧ j ≤ 9 ∧ d ∈ ([p,q,r,s,t,u] : List ℕ).toFinset ∧
        v + 1 = 2 ^ a * 11 ^ j * d) ∨
      (∃ a j d f : ℕ, 1 ≤ a ∧ a ≤ 4 ∧ j ≤ 1 ∧ d ∈ ([p,q,r,s,t,u] : List ℕ).toFinset ∧
        f ∈ availableFactors b c ∧ f ≤ 3429742051 ∧ v + 1 = 2 ^ a * 11 ^ j * d * f)) :
    v ∈ nearExactTwelveSeventhCandidates b c p q r s t u := by
  let D := insert c (coreWith2179742219647188991 b)
  let U := ([p,q,r,s,t,u] : List ℕ).toFinset
  have hDuP : D ∪ U ⊆ P := Finset.union_subset hDP hUP
  have hvPrime := (hP v (Finset.mem_sdiff.mp hv).1).1
  have hCatalog : v ∈ nearExactTwelveSeventhCoreCandidates b c ∪
      U.biUnion (nearExactTwelveSeventhSourceCandidates b c) := by
    rcases hShape with ⟨a, j, F, ha, hA, hJ, hF, hCard, hEq⟩ |
      ⟨a, j, d, ha, hA, hJ, hd, hEq⟩ | ⟨a, j, d, f, ha, hA, hJ, hd, hf, hfHi, hEq⟩
    · exact Finset.mem_union_left _ (near_exact_twelve_seventh_core_cases hb hc
        hvPrime hvFloor hvHi hF hCard ha hA hJ hEq)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨d, hd, near_exact_twelve_seventh_source_cases hvPrime hvFloor hvHi ha hA hJ hEq⟩)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨d, hd, near_exact_twelve_seventh_mixed_source_cases hvPrime hvFloor hvHi ha hA hJ hf hfHi hEq⟩)
  have hNoClose := excluded_factor_not_dvd_seventh_successor hP E hb hc hDP hv
  have hDF : availableFactors b c ⊆ D := (available_factors_data hb hc).2.1
  have hAvailable : availableFactors b c ∪ U ⊆ D ∪ U :=
    Finset.union_subset (hDF.trans Finset.subset_union_left) Finset.subset_union_right
  have hUnique := (facts hP (supported_eleven (e := e)) E).2.2.1
  have hNoUsed (d : ℕ) (hd : d ∈ seventhUsedFactors b c U) (hDvd : d ∣ v + 1) : False := by
    obtain ⟨hdSet, x, hxU, hxDvd⟩ := Finset.mem_filter.mp hd
    have hdP := hDuP (hAvailable hdSet)
    obtain ⟨hdPrime, hdTwo⟩ := hP d hdP
    have hdEleven : d ≠ 11 := fun hEq => hNoEleven (hEq ▸ hdP)
    have hEq := hUnique d hdPrime hdTwo (by simpa using hdEleven)
      v (Finset.mem_sdiff.mp hv).1 x (hUP hxU) hDvd hxDvd
    exact (Finset.mem_sdiff.mp hv).2 (hEq.symm ▸ Finset.mem_union_right D hxU)
  exact Finset.mem_filter.mpr ⟨hCatalog, huv, hvThreshold, hvCut, hvHi, hNoClose, hNoUsed⟩

/-- The seventh ordered exterior satisfies the algebraic catalog and the
distinct-source tests directly on a number with exactly twelve original exteriors. -/
theorem near_exact_twelve_seventh_exterior_cases {n b c : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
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
      ∃ v ∈ P \ insert u (insert t (insert s (insert r (insert q (insert p D))))),
      p ∈ nearMinimumCandidates b c ∧ q ∈ nearSecondCandidates b c p ∧
      r ∈ nearThirdCandidates b c p q ∧ s ∈ nearFourthCandidates b c p q r ∧
      t ∈ nearFifthCandidates b c p q r s ∧ u ∈ nearExactTwelveSixthCandidates b c p q r s t ∧
      v ∈ nearExactTwelveSeventhCandidates b c p q r s t u ∧
      p < q ∧ q < r ∧ r < s ∧ s < t ∧ t < u ∧ u < v ∧
      p < remainingCountCutoff 11 (nearPrefixProducts b c []) ∧
      q < remainingCountCutoff 10 (nearPrefixProducts b c [p]) ∧
      r < remainingCountCutoff 9 (nearPrefixProducts b c [p,q]) ∧
      s < remainingCountCutoff 8 (nearPrefixProducts b c [p,q,r]) ∧
      t < remainingCountCutoff 7 (nearPrefixProducts b c [p,q,r,s]) ∧
      u < remainingCountCutoff 6 (nearPrefixProducts b c [p,q,r,s,t]) ∧ u < 481 * 10 ^ 26 ∧
      lowerThreshold (nearPrefixProducts b c [p,q,r,s,t,u]) ≤ 17 * 10 ^ 28 ∧
      lowerThreshold (nearPrefixProducts b c [p,q,r,s,t,u]) < v ∧
      v < remainingCountCutoff 5 (nearPrefixProducts b c [p,q,r,s,t,u]) ∧ v < 851 * 10 ^ 27 ∧
      (P \ insert v (insert u (insert t (insert s (insert r (insert q (insert p D))))))).card = 4 ∧
      (∀ x ∈ P \ D, p ≤ x) ∧ (∀ x ∈ P \ insert p D, q ≤ x) ∧
      (∀ x ∈ P \ insert q (insert p D), r ≤ x) ∧
      (∀ x ∈ P \ insert r (insert q (insert p D)), s ≤ x) ∧
      (∀ x ∈ P \ insert s (insert r (insert q (insert p D))), t ≤ x) ∧
      (∀ x ∈ P \ insert t (insert s (insert r (insert q (insert p D)))), u ≤ x) ∧
      ∀ x ∈ P \ insert u (insert t (insert s (insert r (insert q (insert p D))))), v ≤ x := by
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
  let D := insert c (coreWith2179742219647188991 b)
  obtain ⟨hP, E, hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  obtain ⟨_, hc2, hc11⟩ := near_core_data hb hc
  have hcP : c ∈ P := Finset.mem_filter.mpr
    ⟨Finset.mem_erase.mpr ⟨hc2, Nat.mem_primeFactors.mpr
      ⟨prime_of_mem_closePrimes hc, hcD, h.2.ne'⟩⟩, by simpa using hc11⟩
  obtain ⟨p, hp, q, hq, r, hr, s, hs, t, ht, u, hu, v, hv, hpList, hqList, hrList, hsList,
    htList, huList, hpq, hqr, hrs, hst, htu, huv, hpCut, hqCut, hrCut, hsCut, htCut, huCut,
    huHi, hT, hvThreshold, hvCut, hvHi, hShape, hFour, hpMin, hqMin, hrMin, hsMin,
    htMin, huMin, hvMin⟩ := near_exact_twelve_seventh_cut h hS hm4 he4 hb hCore hc hcD hExact
  let Dp := insert p D
  let Dq := insert q Dp
  let Dr := insert r Dq
  let Ds := insert s Dr
  let Dt := insert t Ds
  let Du := insert u Dt
  let U := ([p,q,r,s,t,u] : List ℕ).toFinset
  have hDP : D ⊆ P := Finset.insert_subset hcP hCoreP
  have hDpP : Dp ⊆ P := Finset.insert_subset (Finset.mem_sdiff.mp hp).1 hDP
  have hDqP : Dq ⊆ P := Finset.insert_subset (Finset.mem_sdiff.mp hq).1 hDpP
  have hDrP : Dr ⊆ P := Finset.insert_subset (Finset.mem_sdiff.mp hr).1 hDqP
  have hDsP : Ds ⊆ P := Finset.insert_subset (Finset.mem_sdiff.mp hs).1 hDrP
  have hDtP : Dt ⊆ P := Finset.insert_subset (Finset.mem_sdiff.mp ht).1 hDsP
  have hDuP : Du ⊆ P := Finset.insert_subset (Finset.mem_sdiff.mp hu).1 hDtP
  have hUnion : D ∪ U = Du := by
    ext x
    simp [U, Du, Dt, Ds, Dr, Dq, Dp, or_left_comm]
  have hDen0 : 0 < (nearProducts b c).2 := by
    rw [near_products_eq hb hc]
    exact Finset.prod_pos fun x hx => (hP x (hDP hx)).1.pos
  have hpFloor := (first_floor hb hc).trans_lt
    (threshold_lt_of_balance hDP hp (hP p (Finset.mem_sdiff.mp hp).1).1.pos hDen0
      (near_weight_eq hb hc hP hDP) (abundance_eq_of_balance hP E))
  have hvFloor := hpFloor.trans (hpq.trans (hqr.trans (hrs.trans (hst.trans (htu.trans huv)))))
  have hUP : U ⊆ P := fun x hx => hDuP (hUnion ▸ Finset.mem_union_right D hx)
  have hvOuter : v ∈ P \ (D ∪ U) := by
    rw [hUnion]
    exact hv
  have hvList := seventh_catalog_of_successor_shape hP E (by simp) hb hc hDP hUP hvOuter hvFloor
    huv hvThreshold hvCut hvHi hShape
  exact ⟨p, hp, q, hq, r, hr, s, hs, t, ht, u, hu, v, hv, hpList, hqList, hrList, hsList,
    htList, huList, hvList, hpq, hqr, hrs, hst, htu, huv, hpCut, hqCut, hrCut, hsCut, htCut,
    huCut, huHi, hT, hvThreshold, hvCut, hvHi, hFour, hpMin, hqMin, hrMin, hsMin,
    htMin, huMin, hvMin⟩

end OMA.Erdos1052Z11NearExactTwelveSeventhCandidateCases
