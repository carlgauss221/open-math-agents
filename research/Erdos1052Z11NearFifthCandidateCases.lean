import Erdos1052Z11NearFifthExterior
import Erdos1052Z11NearFifthSuccessorShapes
import Erdos1052Z11NearFifthCoreCandidates
import Erdos1052Z11NearFifthSourceCandidates
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearFifthCandidateCases

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11ExteriorSeedBounds (abundance_eq_of_balance)
open OMA.Erdos1052Z11NearExteriorGapData (near_core_data)
open OMA.Erdos1052Z11NearFourBounds
  (nearProducts near_products_eq near_weight_eq extend_weight_eq threshold_lt_of_balance)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)
open OMA.Erdos1052Z11TenPrefixRanges (lowerThreshold)
open OMA.Erdos1052Z11NearMinimumSupport (availableFactors available_factors_subset_insert excludedFactor)
open OMA.Erdos1052Z11NearMinimumCandidates (nearMinimumCandidates)
open OMA.Erdos1052Z11NearSecondCandidates (nearSecondCandidates)
open OMA.Erdos1052Z11NearThirdCandidates (nearThirdCandidates)
open OMA.Erdos1052Z11NearThirdSupport
  (third_available_factors_data excluded_factor_not_dvd_third_successor)
open OMA.Erdos1052Z11NearFourthExterior (nearFourthCandidates)
open OMA.Erdos1052Z11NearFifthExterior (closeFifthLimit near_fifth_exterior_bound)
open OMA.Erdos1052Z11NearFifthSuccessorShapes (near_fifth_successor_shape)
open OMA.Erdos1052Z11NearFifthCoreCandidates (nearFifthHighCoreCandidates near_fifth_high_core_cases)
open OMA.Erdos1052Z11NearFifthSourceCandidates (nearFifthSourceCandidates near_fifth_source_cases)
open OMA.Erdos1052Z11NearEightCandidates
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private supported_eleven from Erdos1052Z11UniqueSource862117
open private first_floor mem_base_tail from Erdos1052Z11ExcludeNearExactSix
open private prime_of_mem_closePrimes from Erdos1052Z11LeastPrimeCandidatesAfterCore45
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 22000
set_option maxHeartbeats 7000000
set_option exponentiation.threshold 512

/-- The fifth exterior catalog conditional on the first four primes. -/
def nearFifthCandidates (b c p q r s : ℕ) : Finset ℕ :=
  let U : Finset ℕ := {p,q,r,s}
  let core := nearEightCoreCandidates b c 4 ∪ nearFifthHighCoreCandidates b c
  let used := (insert r (insert q (insert p (availableFactors b c)))).filter fun d =>
    ∃ y ∈ U, d ∣ y + 1
  let floor := lowerThreshold
    (extendProducts (extendProducts (extendProducts (extendProducts (nearProducts b c) p) q) r) s)
  (core ∪ U.biUnion nearFifthSourceCandidates).filter fun t =>
    s < t ∧ floor < t ∧ t < closeFifthLimit b c p q r s ∧ ¬ excludedFactor c ∣ t + 1 ∧
      ∀ d ∈ used, ¬ d ∣ t + 1

/-- The fifth exterior minimum meets the support and source restrictions in its catalog. -/
theorem near_fifth_candidate_of_balance {m e b c p q r s t : ℕ} {P : Finset ℕ}
    (hP : ∀ x ∈ P, x.Prime ∧ x ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ x ∈ P, (x + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ x ∈ P, x)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hb : b ∈ partners)
    (hCore : coreWith2179742219647188991 b ⊆ P) (hc : c ∈ closePrimes) (hcP : c ∈ P)
    (hp : p ∈ P \ insert c (coreWith2179742219647188991 b))
    (hq : q ∈ P \ insert p (insert c (coreWith2179742219647188991 b)))
    (hr : r ∈ P \ insert q (insert p (insert c (coreWith2179742219647188991 b))))
    (hs : s ∈ P \ insert r (insert q (insert p (insert c (coreWith2179742219647188991 b)))))
    (ht : t ∈ P \ insert s (insert r (insert q (insert p (insert c (coreWith2179742219647188991 b))))))
    (hpq : p < q) (hqr : q < r) (hrs : r < s) (hst : s < t)
    (htMin : ∀ x ∈ P \ insert s (insert r (insert q (insert p (insert c (coreWith2179742219647188991 b))))),
      t ≤ x)
    (htHi : t < closeFifthLimit b c p q r s) (htGlobal : t < 22 * 10 ^ 26) :
    t ∈ nearFifthCandidates b c p q r s := by
  let D := insert c (coreWith2179742219647188991 b)
  let Dp := insert p D
  let Dq := insert q Dp
  let Dr := insert r Dq
  let Ds := insert s Dr
  let U : Finset ℕ := {p,q,r,s}
  have hDP : D ⊆ P := Finset.insert_subset hcP hCore
  obtain ⟨hpP, hpOut⟩ := Finset.mem_sdiff.mp hp
  obtain ⟨hqP, hqOut⟩ := Finset.mem_sdiff.mp hq
  obtain ⟨hrP, hrOut⟩ := Finset.mem_sdiff.mp hr
  obtain ⟨hsP, hsOut⟩ := Finset.mem_sdiff.mp hs
  obtain ⟨htP, htOut⟩ := Finset.mem_sdiff.mp ht
  have hDpP : Dp ⊆ P := Finset.insert_subset hpP hDP
  have hDqP : Dq ⊆ P := Finset.insert_subset hqP hDpP
  have hDrP : Dr ⊆ P := Finset.insert_subset hrP hDqP
  have hDsP : Ds ⊆ P := Finset.insert_subset hsP hDrP
  have hBaseDp : D ⊆ Dp := Finset.subset_insert p D
  have hBaseDq : D ⊆ Dq := hBaseDp.trans (Finset.subset_insert q Dp)
  have hBaseDr : D ⊆ Dr := hBaseDq.trans (Finset.subset_insert r Dq)
  have hpPos := (hP p hpP).1.pos
  have hqPos := (hP q hqP).1.pos
  have hrPos := (hP r hrP).1.pos
  have hsPos := (hP s hsP).1.pos
  have htPrime := (hP t htP).1
  have hB : 0 < (nearProducts b c).2 := by
    rw [near_products_eq hb hc]
    exact Finset.prod_pos fun x hx => (hP x (hDP hx)).1.pos
  have hW := near_weight_eq hb hc hP hDP
  have hAbundance := abundance_eq_of_balance hP E
  have hpThreshold := threshold_lt_of_balance hDP hp hpPos hB hW hAbundance
  have hpFloor : 41000000000000000000 < p := (first_floor hb hc).trans_lt hpThreshold
  have hqFloor := hpFloor.trans hpq
  have hrFloor := hqFloor.trans hqr
  have hsFloor := hrFloor.trans hrs
  have htFloor : nearEightFloor < t := hsFloor.trans hst
  have htThreshold := threshold_lt_of_balance hDsP ht htPrime.pos
    (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hB hpPos) hqPos) hrPos) hsPos)
    (extend_weight_eq hsPos hsOut (extend_weight_eq hrPos hrOut
      (extend_weight_eq hqPos hqOut (extend_weight_eq hpPos hpOut hW)))) hAbundance
  have hUnion : D ∪ U = Ds := by
    ext x
    simp [U, Ds, Dr, Dq, Dp, or_left_comm]
  have hU : U ⊆ P \ D :=
    Finset.insert_subset hp (Finset.insert_subset (mem_base_tail hBaseDp hq)
      (Finset.insert_subset (mem_base_tail hBaseDq hr)
        (Finset.singleton_subset_iff.mpr (mem_base_tail hBaseDr hs))))
  have hUFloor (x : ℕ) (hx : x ∈ U) : 41000000000000000000 ≤ x := by
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact hpFloor.le
    · exact hqFloor.le
    · exact hrFloor.le
    · exact hsFloor.le
  have hShapes := near_fifth_successor_shape hP E hm4 he4 hb hc hDP hU hUFloor
    (hUnion.symm ▸ ht) (hUnion.symm ▸ htMin) htGlobal
  have htEligible : t ∈
      (nearEightCoreCandidates b c 4 ∪ nearFifthHighCoreCandidates b c) ∪
        U.biUnion nearFifthSourceCandidates := by
    rcases hShapes with ⟨a, j, F, ha, hA, hJ, hF, hCard, hShape⟩ |
      ⟨a, j, d, ha, hA, hJ, hd, hShape⟩
    · by_cases hLo : t < 94 * 10 ^ 24
      · have hRank : t < nearEightLimit 4 := hLo
        exact Finset.mem_union_left _ (Finset.mem_union_left _
          (near_eight_core_cases hb hc htPrime htFloor hRank
            (hF.trans (available_factors_subset_insert b c)) hCard ha hShape))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (near_fifth_high_core_cases hb hc htPrime (Nat.le_of_not_gt hLo) htGlobal
            hF hCard ha hA hJ hShape))
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨d, hd, near_fifth_source_cases htPrime htFloor htGlobal ha hA hJ hShape⟩)
  have hDqDs : Dq ⊆ Ds :=
    (Finset.subset_insert r Dq).trans (Finset.subset_insert s Dr)
  have htOld := Finset.sdiff_subset_sdiff_right P hDqDs ht
  have hNoClose := excluded_factor_not_dvd_third_successor hP E hb hc hDP htOld
  refine Finset.mem_filter.mpr ⟨htEligible, hst, htThreshold, htHi, hNoClose, ?_⟩
  intro d hd hDvd
  obtain ⟨hdSet, y, hyU, hyDvd⟩ := Finset.mem_filter.mp hd
  obtain ⟨_, hSub, hNoEleven, _, _⟩ := third_available_factors_data hP E hb hc hDP hp hq
  have hdDr := Finset.insert_subset_insert r hSub hdSet
  have hdDs : d ∈ Ds := Finset.mem_insert_of_mem hdDr
  obtain ⟨hdPrime, hdTwo⟩ := hP d (hDsP hdDs)
  have hdEleven : d ≠ 11 := by
    intro hEq
    rcases Finset.mem_insert.mp hdSet with heq | hOld
    · omega
    · exact hNoEleven (hEq ▸ hOld)
  have hyDs : y ∈ Ds := hUnion ▸ Finset.mem_union_right D hyU
  have hUnique := (facts hP (supported_eleven (e := e)) E).2.2.1
  have heq := hUnique d hdPrime hdTwo (by simpa using hdEleven) t htP y (hDsP hyDs) hDvd hyDvd
  exact htOut (heq.symm ▸ hyDs)

/-- The catalog of the first five simple exterior primes applies directly to n. -/
theorem near_fifth_exterior_cases {n b c : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
    let D := insert c (coreWith2179742219647188991 b)
    ∃ p ∈ P \ D, ∃ q ∈ P \ insert p D, ∃ r ∈ P \ insert q (insert p D),
      ∃ s ∈ P \ insert r (insert q (insert p D)),
      ∃ t ∈ P \ insert s (insert r (insert q (insert p D))),
      p ∈ nearMinimumCandidates b c ∧ q ∈ nearSecondCandidates b c p ∧
      r ∈ nearThirdCandidates b c p q ∧ s ∈ nearFourthCandidates b c p q r ∧
      t ∈ nearFifthCandidates b c p q r s ∧
      p < q ∧ q < r ∧ r < s ∧ s < t ∧ t < closeFifthLimit b c p q r s ∧ t < 22 * 10 ^ 26 ∧
      (∀ x ∈ P \ D, p ≤ x) ∧ (∀ x ∈ P \ insert p D, q ≤ x) ∧
      (∀ x ∈ P \ insert q (insert p D), r ≤ x) ∧
      (∀ x ∈ P \ insert r (insert q (insert p D)), s ≤ x) ∧
      ∀ x ∈ P \ insert s (insert r (insert q (insert p D))), t ≤ x := by
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
  obtain ⟨hP, E, hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  obtain ⟨_, hc2, hc11⟩ := near_core_data hb hc
  have hcP : c ∈ P := Finset.mem_filter.mpr
    ⟨Finset.mem_erase.mpr ⟨hc2, Nat.mem_primeFactors.mpr
      ⟨prime_of_mem_closePrimes hc, hcD, h.2.ne'⟩⟩, by simpa using hc11⟩
  obtain ⟨p, hp, q, hq, r, hr, s, hs, t, ht, hpList, hqList, hrList, hsList, hpq, hqr, hrs, hst,
      htHi, htGlobal, hpMin, hqMin, hrMin, hsMin, htMin⟩ :=
    near_fifth_exterior_bound h hS hm4 he4 hb hCore hc hcD
  have htList := near_fifth_candidate_of_balance hP E hm4 he4 hb hCoreP hc hcP hp hq hr hs ht
    hpq hqr hrs hst htMin htHi htGlobal
  exact ⟨p, hp, q, hq, r, hr, s, hs, t, ht, hpList, hqList, hrList, hsList, htList, hpq, hqr,
    hrs, hst, htHi, htGlobal, hpMin, hqMin, hrMin, hsMin, htMin⟩

end OMA.Erdos1052Z11NearFifthCandidateCases
