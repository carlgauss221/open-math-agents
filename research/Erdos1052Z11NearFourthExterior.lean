import Erdos1052Z11NearThirdExterior
import Erdos1052Z11NearFourthSupport
import Erdos1052Z11NearFourthThresholds
import Erdos1052Z11NearFourthGapBound
import Erdos1052Z11NearFourthPureTail
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearFourthExterior

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11ExteriorCore45Certificates (seed_exponents_ge)
open OMA.Erdos1052Z11ExteriorSeedBounds (seedRatio seedRatio_nonneg seedRatio_le abundance_eq_of_balance)
open OMA.Erdos1052Z11NearExteriorGapData (near_core_data)
open OMA.Erdos1052Z11NearFourBounds
  (nearProducts near_products_eq near_weight_eq extend_weight_eq threshold_lt_of_balance)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)
open OMA.Erdos1052Z11TenPrefixRanges (lowerThreshold)
open OMA.Erdos1052Z11NearMinimumSupport (availableFactors excludedFactor)
open OMA.Erdos1052Z11NearMinimumCandidates (nearMinimumCandidates)
open OMA.Erdos1052Z11NearSecondCandidates (nearSecondCandidates)
open OMA.Erdos1052Z11NearThirdCandidates
open OMA.Erdos1052Z11NearThirdExterior (near_third_exterior_cases)
open OMA.Erdos1052Z11NearThirdSupport
open OMA.Erdos1052Z11NearFourthSupport
open OMA.Erdos1052Z11NearFourthThresholds
open OMA.Erdos1052Z11NearFourthGapBound (near_fourth_gap_bound)
open OMA.Erdos1052Z11NearFourthPureTail (near_fourth_pure_prod_le)
open OMA.Erdos1052Z11NearEightCandidates
open OMA.Erdos1052Z11NearEightSuccessorShapes (near_eight_successor_shape)
open OMA.Erdos1052Z11FourExteriorPrimesAfterCore45 (near_count_of_balance)
open OMA.Erdos1052Z11WeightedExteriorRoots (exterior_prod_le_weighted)
open private W B weight_one from Erdos1052Z11Without240283
open private lt_next first_floor mem_base_tail from Erdos1052Z11ExcludeNearExactSix
open private prime_of_mem_closePrimes from Erdos1052Z11LeastPrimeCandidatesAfterCore45
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 22000
set_option maxHeartbeats 7000000
set_option exponentiation.threshold 512

/-- The cutoff after inserting the first three simple exterior primes. -/
def closeFourthLimit (b c p q r : ℕ) : ℕ :=
  72 * lowerThreshold (extendProducts (extendProducts (extendProducts (nearProducts b c) p) q) r) + 1

/-- Candidate fourth minima with the already used sources removed. -/
def nearFourthCandidates (b c p q r : ℕ) : Finset ℕ :=
  let core := nearEightCoreCandidates b c 4
  let withParent :=
    ((nearEightSourcePairs b c 4).filter fun pair =>
      pair.1 = p ∨ pair.1 = q ∨ pair.1 = r).image Prod.snd
  let used := (insert q (insert p (availableFactors b c))).filter fun d =>
    d ∣ p + 1 ∨ d ∣ q + 1 ∨ d ∣ r + 1
  let floor := lowerThreshold (extendProducts (extendProducts (extendProducts (nearProducts b c) p) q) r)
  (core ∪ withParent).filter fun s =>
    r < s ∧ floor < s ∧ s < closeFourthLimit b c p q r ∧ ¬ excludedFactor c ∣ s + 1 ∧
      ∀ d ∈ used, ¬ d ∣ s + 1

/-- The fourth exterior minimum exists without a fixed exterior cardinality
and satisfies the cutoff computed from the first three primes. -/
theorem near_fourth_lt_of_balance {m e b c p q r : ℕ} {P : Finset ℕ}
    (hP : ∀ x ∈ P, x.Prime ∧ x ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ x ∈ P, (x + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ x ∈ P, x)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hb : b ∈ partners)
    (hCore : coreWith2179742219647188991 b ⊆ P) (hc : c ∈ closePrimes) (hcP : c ∈ P)
    (hp : p ∈ P \ insert c (coreWith2179742219647188991 b))
    (hq : q ∈ P \ insert p (insert c (coreWith2179742219647188991 b)))
    (hr : r ∈ P \ insert q (insert p (insert c (coreWith2179742219647188991 b))))
    (hr11 : r ≠ 11)
    (hpList : p ∈ nearMinimumCandidates b c)
    (hqList : q ∈ nearSecondCandidates b c p)
    (hrList : r ∈ nearThirdCandidates b c p q) :
    let Dr := insert r (insert q (insert p (insert c (coreWith2179742219647188991 b))))
    ∃ s ∈ P \ Dr, s < closeFourthLimit b c p q r ∧
      s < 94 * 10 ^ 24 ∧ ∀ x ∈ P \ Dr, s ≤ x := by
  let D := insert c (coreWith2179742219647188991 b)
  let Dp := insert p D
  let Dq := insert q Dp
  let Dr := insert r Dq
  let T := insert q (insert p (availableFactors b c))
  let S := insert r T
  let L := closeFourthLimit b c p q r
  let R := extendProducts (extendProducts (extendProducts (nearProducts b c) p) q) r
  change ∃ s ∈ P \ Dr, s < L ∧ s < 94 * 10 ^ 24 ∧ ∀ x ∈ P \ Dr, s ≤ x
  have hDP : D ⊆ P := Finset.insert_subset hcP hCore
  obtain ⟨hpP, hpOut⟩ := Finset.mem_sdiff.mp hp
  obtain ⟨hqP, hqOut⟩ := Finset.mem_sdiff.mp hq
  obtain ⟨hrP, hrOut⟩ := Finset.mem_sdiff.mp hr
  have hDpP : Dp ⊆ P := Finset.insert_subset hpP hDP
  have hDqP : Dq ⊆ P := Finset.insert_subset hqP hDpP
  have hDrP : Dr ⊆ P := Finset.insert_subset hrP hDqP
  have hpPos := (hP p hpP).1.pos
  have hqPos := (hP q hqP).1.pos
  have hrPos := (hP r hrP).1.pos
  obtain ⟨hMaskCard, hMaskSub, _, _, _⟩ := third_available_factors_data hP E hb hc hDP hp hq
  have hCard : S.card = 18 := by
    rw [Finset.card_insert_of_notMem (fun h => hrOut (hMaskSub h)), hMaskCard]
  have hm := (near_count_of_balance hP E hm4 he4 hb hCore hc hcP).2
  have he := (seed_exponents_ge hP E hm4 he4 hb hCore).2
  obtain ⟨hDen, hGap, hTLo, hTHi⟩ := near_fourth_threshold_bounds hb hc hpList hqList hrList
  obtain ⟨hL3, hPureLo, hLHi, hCap⟩ := near_fourth_gap_bound hDen hGap hTLo hTHi
  have hL2 : 2 ≤ L := (by decide : 2 ≤ 3).trans hL3
  have hExists : ∃ s ∈ P \ Dr, s < L := by
    by_contra! hEvery
    have hRoot (x : ℕ) (hx : x ∈ P \ Dr)
        (hFactors : ∀ y : ℕ, y.Prime → y ≠ 2 → y ≠ 11 → y ∣ x + 1 → y ∈ Dr)
        (hSome : ∃ y : ℕ, y.Prime ∧ y ≠ 2 ∧ y ≠ 11 ∧ y ∣ x + 1) :
        ∃ d ∈ S, d.Prime ∧ d ≠ 2 ∧ d ≠ 11 ∧ d ∣ x + 1 ∧ L ≤ x := by
      obtain ⟨d, hd, hdPrime, hdTwo, hdEleven, hdDvd⟩ :=
        fourth_available_factor_of_supported_successor hP E hm4 he4 hb hc hDP hp hq hr
          hr11 hx hFactors hSome
      exact ⟨d, hd, hdPrime, hdTwo, hdEleven, hdDvd, hEvery x hx⟩
    have hPure (U : Finset ℕ) (hU : ∀ x ∈ U, x.Prime ∧ L ≤ x)
        (hShape : ∀ x ∈ U, ∃ a j : ℕ, x + 1 = 2 ^ a * 11 ^ j) :
        (∏ x ∈ U, B x) ≤ B L ^ 4 * (1 / (1 - (1 : ℚ) / (4 * 10 ^ 24))) :=
      near_fourth_pure_prod_le (L := L) hPureLo U hU hShape
    have hTail := exterior_prod_le_weighted (S := S) (floor := fun _ => L) hP E hL3 hEvery
      (fun _ _ => hL2) hRoot hPure
    rw [Finset.prod_const, hCard] at hTail
    have hWeight := extend_weight_eq hrPos hrOut
      (extend_weight_eq hqPos hqOut (extend_weight_eq hpPos hpOut (near_weight_eq hb hc hP hDP)))
    have hAbundance := abundance_eq_of_balance hP E
    have hEq : seedRatio m e * ((R.1 : ℚ) / R.2) * (∏ x ∈ P \ Dr, W x) = 2 := by
      rw [← hWeight, mul_assoc, mul_comm (∏ x ∈ Dr, W x), Finset.prod_sdiff hDrP, hAbundance]
    have hRatio : 0 ≤ ((R.1 : ℚ) / R.2) := by positivity
    have hTailNonneg : (0 : ℚ) ≤ ∏ x ∈ P \ Dr, W x :=
      Finset.prod_nonneg fun x _ => zero_le_one.trans (weight_one x)
    have hUpper := mul_le_mul (mul_le_mul_of_nonneg_right (seedRatio_le hm he) hRatio)
      hTail hTailNonneg (mul_nonneg (seedRatio_nonneg _ _) hRatio)
    rw [hEq] at hUpper
    exact (not_lt_of_ge hUpper) hCap
  obtain ⟨w, hw, hwHi⟩ := hExists
  have hNE : (P \ Dr).Nonempty := ⟨w, hw⟩
  let s := (P \ Dr).min' hNE
  have hs : s ∈ P \ Dr := (P \ Dr).min'_mem hNE
  have hsMin (x : ℕ) (hx : x ∈ P \ Dr) : s ≤ x := (P \ Dr).min'_le x hx
  have hsHi := (hsMin w hw).trans_lt hwHi
  exact ⟨s, hs, hsHi, hsHi.trans hLHi, hsMin⟩

/-- The fourth minimum lies in the successor catalog and does not reuse a
factor already supplied by one of the first three exterior primes. -/
theorem near_fourth_cases_of_balance {m e b c p q r : ℕ} {P : Finset ℕ}
    (hP : ∀ x ∈ P, x.Prime ∧ x ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ x ∈ P, (x + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ x ∈ P, x)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hb : b ∈ partners)
    (hCore : coreWith2179742219647188991 b ⊆ P) (hc : c ∈ closePrimes) (hcP : c ∈ P)
    (hp : p ∈ P \ insert c (coreWith2179742219647188991 b))
    (hq : q ∈ P \ insert p (insert c (coreWith2179742219647188991 b)))
    (hr : r ∈ P \ insert q (insert p (insert c (coreWith2179742219647188991 b))))
    (hpMin : ∀ x ∈ P \ insert c (coreWith2179742219647188991 b), p ≤ x)
    (hqMin : ∀ x ∈ P \ insert p (insert c (coreWith2179742219647188991 b)), q ≤ x)
    (hrMin : ∀ x ∈ P \ insert q (insert p (insert c (coreWith2179742219647188991 b))), r ≤ x)
    (hpList : p ∈ nearMinimumCandidates b c) (hqList : q ∈ nearSecondCandidates b c p)
    (hrList : r ∈ nearThirdCandidates b c p q) :
    let Dr := insert r (insert q (insert p (insert c (coreWith2179742219647188991 b))))
    ∃ s ∈ P \ Dr, s ∈ nearFourthCandidates b c p q r ∧ r < s ∧
      s < closeFourthLimit b c p q r ∧ s < 94 * 10 ^ 24 ∧ ∀ x ∈ P \ Dr, s ≤ x := by
  let D := insert c (coreWith2179742219647188991 b)
  let Dp := insert p D
  let Dq := insert q Dp
  let Dr := insert r Dq
  have hDP : D ⊆ P := Finset.insert_subset hcP hCore
  have hpq := lt_next hpMin hq
  have hqr := lt_next hqMin hr
  obtain ⟨hpP, hpOut⟩ := Finset.mem_sdiff.mp hp
  obtain ⟨hqP, hqOut⟩ := Finset.mem_sdiff.mp hq
  obtain ⟨hrP, hrOut⟩ := Finset.mem_sdiff.mp hr
  have hDpP : Dp ⊆ P := Finset.insert_subset hpP hDP
  have hDqP : Dq ⊆ P := Finset.insert_subset hqP hDpP
  have hDrP : Dr ⊆ P := Finset.insert_subset hrP hDqP
  have hpPos := (hP p hpP).1.pos
  have hqPos := (hP q hqP).1.pos
  have hrPos := (hP r hrP).1.pos
  have hB : 0 < (nearProducts b c).2 := by
    rw [near_products_eq hb hc]
    exact Finset.prod_pos fun x hx => (hP x (hDP hx)).1.pos
  have hW := near_weight_eq hb hc hP hDP
  have hAbundance := abundance_eq_of_balance hP E
  have hpThreshold := threshold_lt_of_balance hDP hp hpPos hB hW hAbundance
  have hpFloor : 41000000000000000000 < p := (first_floor hb hc).trans_lt hpThreshold
  have hqFloor := hpFloor.trans hpq
  have hrFloor := hqFloor.trans hqr
  have hr11 : r ≠ 11 := by omega
  obtain ⟨s, hs, hsHi, hsGlobal, hsMin⟩ :=
    near_fourth_lt_of_balance hP E hm4 he4 hb hCore hc hcP hp hq hr hr11 hpList hqList hrList
  have hrs := lt_next hrMin hs
  have hsFloor : nearEightFloor < s := hrFloor.trans hrs
  have hsPrime := (hP s (Finset.mem_sdiff.mp hs).1).1
  have hsThreshold := threshold_lt_of_balance hDrP hs hsPrime.pos
    (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hB hpPos) hqPos) hrPos)
    (extend_weight_eq hrPos hrOut (extend_weight_eq hqPos hqOut (extend_weight_eq hpPos hpOut hW)))
    hAbundance
  have hUnion : D ∪ ({p,q,r} : Finset ℕ) = Dr := by
    ext x
    simp [Dr, Dq, Dp, or_left_comm]
  have hU : ({p,q,r} : Finset ℕ) ⊆ P \ D :=
    Finset.insert_subset hp (Finset.insert_subset (mem_base_tail (Finset.subset_insert p D) hq)
      (Finset.singleton_subset_iff.mpr
        (mem_base_tail ((Finset.subset_insert p D).trans (Finset.subset_insert q Dp)) hr)))
  have hUFloor (x : ℕ) (hx : x ∈ ({p,q,r} : Finset ℕ)) :
      41000000000000000000 ≤ x := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact hpFloor.le
    · exact hqFloor.le
    · exact hrFloor.le
  have hShapes := near_eight_successor_shape hP E hm4 he4 hb hc hDP hU hUFloor
    (hUnion.symm ▸ hs) (hUnion.symm ▸ hsMin) hsGlobal
  have hsRank : s < nearEightLimit 4 := hsGlobal
  have hSource (d : ℕ) (hd : d ∈ ({p,q,r} : Finset ℕ)) : d ∈ nearEightParents b c 4 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl
    · exact near_third_first_parent_mem hb hc hpList
    · exact near_third_second_parent_mem hb hc hqList
    · exact near_fourth_third_parent_mem hb hc hpList hqList hrList
  have hEligible : s ∈ nearEightCoreCandidates b c 4 ∪
      ((nearEightSourcePairs b c 4).filter fun pair =>
        pair.1 = p ∨ pair.1 = q ∨ pair.1 = r).image Prod.snd := by
    rcases hShapes with ⟨a, j, F, ha, _, _, hF, hCard, hShape⟩ |
      ⟨a, j, d, ha, _, _, hd, hShape⟩
    · exact Finset.mem_union_left _ (near_eight_core_cases hb hc hsPrime hsFloor hsRank hF hCard ha hShape)
    · have hPair := near_eight_source_cases hb hc hsPrime hsFloor hsRank (hSource d hd) ha hShape
      have hdChoice : d = p ∨ d = q ∨ d = r := by
        simpa only [Finset.mem_insert, Finset.mem_singleton] using hd
      exact Finset.mem_union_right _ <| Finset.mem_image.mpr
        ⟨(d,s), Finset.mem_filter.mpr ⟨hPair, hdChoice⟩, rfl⟩
  have hsOld := Finset.sdiff_subset_sdiff_right P (Finset.subset_insert r Dq) hs
  have hNoClose := excluded_factor_not_dvd_third_successor hP E hb hc hDP hsOld
  have hNoShared :=
    used_available_factors_not_dvd_fourth_successor hP E hb hc hDP hp hq hr hs
  refine ⟨s, hs, Finset.mem_filter.mpr ⟨hEligible, hrs, hsThreshold, hsHi, hNoClose, ?_⟩,
    hrs, hsHi, hsGlobal, hsMin⟩
  intro d hd
  obtain ⟨hdFactors, hdUsed⟩ := Finset.mem_filter.mp hd
  exact hNoShared d hdFactors hdUsed

/-- The restrictions on the first four simple exteriors hold directly on n. -/
theorem near_fourth_exterior_cases {n b c : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
    let D := insert c (coreWith2179742219647188991 b)
    ∃ p ∈ P \ D, ∃ q ∈ P \ insert p D, ∃ r ∈ P \ insert q (insert p D),
      ∃ s ∈ P \ insert r (insert q (insert p D)),
      p ∈ nearMinimumCandidates b c ∧ q ∈ nearSecondCandidates b c p ∧
      r ∈ nearThirdCandidates b c p q ∧ s ∈ nearFourthCandidates b c p q r ∧
      p < q ∧ q < r ∧ r < s ∧ s < closeFourthLimit b c p q r ∧ s < 94 * 10 ^ 24 ∧
      (∀ x ∈ P \ D, p ≤ x) ∧ (∀ x ∈ P \ insert p D, q ≤ x) ∧
      (∀ x ∈ P \ insert q (insert p D), r ≤ x) ∧
      ∀ x ∈ P \ insert r (insert q (insert p D)), s ≤ x := by
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
  obtain ⟨hP, E, hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  obtain ⟨_, hc2, hc11⟩ := near_core_data hb hc
  have hcP : c ∈ P := Finset.mem_filter.mpr
    ⟨Finset.mem_erase.mpr ⟨hc2, Nat.mem_primeFactors.mpr
      ⟨prime_of_mem_closePrimes hc, hcD, h.2.ne'⟩⟩, by simpa using hc11⟩
  obtain ⟨p, hp, q, hq, r, hr, hpList, hqList, hrList, _, hpq, hqr, _, hpMin, hqMin, hrMin⟩ :=
    near_third_exterior_cases h hS hm4 he4 hb hCore hc hcD
  obtain ⟨s, hs, hsList, hrs, hsHi, hsGlobal, hsMin⟩ :=
    near_fourth_cases_of_balance hP E hm4 he4 hb hCoreP hc hcP hp hq hr hpMin hqMin hrMin hpList hqList hrList
  exact ⟨p, hp, q, hq, r, hr, s, hs, hpList, hqList, hrList, hsList, hpq, hqr, hrs,
    hsHi, hsGlobal, hpMin, hqMin, hrMin, hsMin⟩

end OMA.Erdos1052Z11NearFourthExterior
