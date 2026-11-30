import Erdos1052Z11NearExactTenSixthSupport
import Erdos1052Z11NearExactTenSixthThresholds
import Erdos1052Z11NearExactTenBaseCount
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearExactTenBaseCuts

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NearExteriorGapData (near_core_data)
open OMA.Erdos1052Z11NearFourBounds (nearProducts near_products_eq near_weight_eq extend_weight_eq)
open OMA.Erdos1052Z11TenPrefixRanges (lowerThreshold)
open OMA.Erdos1052Z11NearMinimumCandidates (nearMinimumCandidates)
open OMA.Erdos1052Z11NearSecondCandidates (nearSecondCandidates)
open OMA.Erdos1052Z11NearThirdCandidates (nearThirdCandidates)
open OMA.Erdos1052Z11NearFourthExterior (nearFourthCandidates)
open OMA.Erdos1052Z11NearFifthCandidateCases (nearFifthCandidates near_fifth_exterior_cases)
open OMA.Erdos1052Z11NearFourthThresholds (near_fourth_threshold_bounds)
open OMA.Erdos1052Z11NearFifthThresholds (near_fifth_threshold_bounds)
open OMA.Erdos1052Z11NearExactTenEarlyThresholds (near_exact_ten_early_thresholds_sharp)
open OMA.Erdos1052Z11NearExactTenPrefixCuts
  (nearPrefixProducts remainingCountCutoff minimum_lt_remaining_count_cutoff)
open OMA.Erdos1052Z11NearExactTenBaseCount (near_count_sub_after_close)
open OMA.Erdos1052Z11NearExactTenSixthSupport (near_prefix_products_data)
open OMA.Erdos1052Z11NearExactTenSixthThresholds (near_exact_ten_sixth_threshold)
open OMA.Erdos1052Z11ExteriorCore45Certificates (seed_exponents_ge)
open OMA.Erdos1052Z11FourExteriorPrimesAfterCore45 (near_count_of_balance)
open private W from Erdos1052Z11Without240283
open private lt_next mem_base_tail from Erdos1052Z11ExcludeNearExactSix
open private prime_of_mem_closePrimes from Erdos1052Z11LeastPrimeCandidatesAfterCore45
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private card_sdiff_insert_of_mem remaining_count_cutoff_mono from Erdos1052Z11NearExactTenPrefixCuts

set_option maxRecDepth 22000
set_option maxHeartbeats 7000000

private theorem remaining_count_cutoff_succ (k : ℕ) (R : ℕ × ℕ) :
    remainingCountCutoff k R ≤ remainingCountCutoff (k + 1) R :=
  Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.le_succ k)) 1

/-- When ten primes lie outside the original core, the close prime leaves nine to count.
The first five minima obey the count-sensitive cuts for 9, 8, 7, 6 and 5 remaining primes. -/
theorem near_exact_ten_base_prefix_cuts {n b c : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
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
      p ∈ nearMinimumCandidates b c ∧ q ∈ nearSecondCandidates b c p ∧
      r ∈ nearThirdCandidates b c p q ∧ s ∈ nearFourthCandidates b c p q r ∧
      t ∈ nearFifthCandidates b c p q r s ∧ p < q ∧ q < r ∧ r < s ∧ s < t ∧
      p < remainingCountCutoff 9 (nearPrefixProducts b c []) ∧
      q < remainingCountCutoff 8 (nearPrefixProducts b c [p]) ∧
      r < remainingCountCutoff 7 (nearPrefixProducts b c [p,q]) ∧
      s < remainingCountCutoff 6 (nearPrefixProducts b c [p,q,r]) ∧
      t < remainingCountCutoff 5 (nearPrefixProducts b c [p,q,r,s]) ∧
      p < 955 * 10 ^ 18 ∧ q < 178 * 10 ^ 20 ∧ r < 83 * 10 ^ 21 ∧
      s < 76 * 10 ^ 23 ∧ t < 136 * 10 ^ 24 ∧
      (P \ insert t (insert s (insert r (insert q (insert p D))))).card = 4 ∧
      (∀ x ∈ P \ D, p ≤ x) ∧ (∀ x ∈ P \ insert p D, q ≤ x) ∧
      (∀ x ∈ P \ insert q (insert p D), r ≤ x) ∧
      (∀ x ∈ P \ insert r (insert q (insert p D)), s ≤ x) ∧
      ∀ x ∈ P \ insert s (insert r (insert q (insert p D))), t ≤ x := by
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
  let D := insert c (coreWith2179742219647188991 b)
  obtain ⟨hP, E, hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  obtain ⟨_, hc2, hc11⟩ := near_core_data hb hc
  have hcP : c ∈ P := Finset.mem_filter.mpr
    ⟨Finset.mem_erase.mpr ⟨hc2, Nat.mem_primeFactors.mpr
      ⟨prime_of_mem_closePrimes hc, hcD, h.2.ne'⟩⟩, by simpa using hc11⟩
  obtain ⟨p, hp, q, hq, r, hr, s, hs, t, ht, hpList, hqList, hrList, hsList, htList, hpq, hqr,
      hrs, hst, _, _, hpMin, hqMin, hrMin, hsMin, htMin⟩ :=
    near_fifth_exterior_cases h hS hm4 he4 hb hCore hc hcD
  let Dp := insert p D
  let Dq := insert q Dp
  let Dr := insert r Dq
  let Ds := insert s Dr
  let Dt := insert t Ds
  let R0 := nearPrefixProducts b c []
  let R1 := nearPrefixProducts b c [p]
  let R2 := nearPrefixProducts b c [p,q]
  let R3 := nearPrefixProducts b c [p,q,r]
  let R4 := nearPrefixProducts b c [p,q,r,s]
  have hDP : D ⊆ P := Finset.insert_subset hcP hCoreP
  obtain ⟨hpP, hpOut⟩ := Finset.mem_sdiff.mp hp
  obtain ⟨hqP, hqOut⟩ := Finset.mem_sdiff.mp hq
  obtain ⟨hrP, hrOut⟩ := Finset.mem_sdiff.mp hr
  obtain ⟨hsP, hsOut⟩ := Finset.mem_sdiff.mp hs
  have hDpP : Dp ⊆ P := Finset.insert_subset hpP hDP
  have hDqP : Dq ⊆ P := Finset.insert_subset hqP hDpP
  have hDrP : Dr ⊆ P := Finset.insert_subset hrP hDqP
  have hDsP : Ds ⊆ P := Finset.insert_subset hsP hDrP
  have hExterior : (P \ D).card = 9 := by
    have hShift : (P \ D).card + 1 = (P \ coreWith2179742219647188991 b).card :=
      near_count_sub_after_close hb hc hcP
    change (P \ coreWith2179742219647188991 b).card = 10 at hExact
    omega
  have hCardp : (P \ Dp).card = 8 := (card_sdiff_insert_of_mem hp).trans
    (congrArg (fun k : ℕ => k - 1) hExterior)
  have hCardq : (P \ Dq).card = 7 := (card_sdiff_insert_of_mem hq).trans
    (congrArg (fun k : ℕ => k - 1) hCardp)
  have hCardr : (P \ Dr).card = 6 := (card_sdiff_insert_of_mem hr).trans
    (congrArg (fun k : ℕ => k - 1) hCardq)
  have hCards : (P \ Ds).card = 5 := (card_sdiff_insert_of_mem hs).trans
    (congrArg (fun k : ℕ => k - 1) hCardr)
  have hCardt : (P \ Dt).card = 4 := (card_sdiff_insert_of_mem ht).trans
    (congrArg (fun k : ℕ => k - 1) hCards)
  have hpPos := (hP p hpP).1.pos
  have hqPos := (hP q hqP).1.pos
  have hrPos := (hP r hrP).1.pos
  have hsPos := (hP s hsP).1.pos
  have hDen0 : 0 < R0.2 := by
    change 0 < (nearProducts b c).2
    rw [near_products_eq hb hc]
    exact Finset.prod_pos fun x hx => (hP x (hDP hx)).1.pos
  have hDen1 : 0 < R1.2 := Nat.mul_pos hDen0 hpPos
  have hDen2 : 0 < R2.2 := Nat.mul_pos hDen1 hqPos
  have hDen3 : 0 < R3.2 := Nat.mul_pos hDen2 hrPos
  have hDen4 : 0 < R4.2 := Nat.mul_pos hDen3 hsPos
  have hW0 := near_weight_eq hb hc hP hDP
  have hW1 := extend_weight_eq hpPos hpOut hW0
  have hW2 := extend_weight_eq hqPos hqOut hW1
  have hW3 := extend_weight_eq hrPos hrOut hW2
  have hW4 := extend_weight_eq hsPos hsOut hW3
  have hm := (near_count_of_balance hP E hm4 he4 hb hCoreP hc hcP).2
  have he := (seed_exponents_ge hP E hm4 he4 hb hCoreP).2
  obtain ⟨hT0, hT1, hT2⟩ := near_exact_ten_early_thresholds_sharp hb hc hpList hqList
  have hT3 := (near_fourth_threshold_bounds hb hc hpList hqList hrList).2.2.2
  have hT4 := (near_fifth_threshold_bounds hb hc hpList hqList hrList hsList).2.2.2
  have hpCut : p < remainingCountCutoff 9 R0 :=
    minimum_lt_remaining_count_cutoff hP E hm he hDP hExterior (by decide) (by decide) hp hpMin hDen0 hW0
      (hT0.trans (by decide))
  have hqCut : q < remainingCountCutoff 8 R1 :=
    minimum_lt_remaining_count_cutoff hP E hm he hDpP hCardp (by decide) (by decide) hq hqMin hDen1 hW1
      (hT1.trans (by decide))
  have hrCut : r < remainingCountCutoff 7 R2 :=
    minimum_lt_remaining_count_cutoff hP E hm he hDqP hCardq (by decide) (by decide) hr hrMin hDen2 hW2
      (hT2.trans (by decide))
  have hsCut : s < remainingCountCutoff 6 R3 :=
    minimum_lt_remaining_count_cutoff hP E hm he hDrP hCardr (by decide) (by decide) hs hsMin hDen3 hW3
      (hT3.trans (by decide))
  have htCut : t < remainingCountCutoff 5 R4 :=
    minimum_lt_remaining_count_cutoff hP E hm he hDsP hCards (by decide) (by decide) ht htMin hDen4 hW4
      (hT4.trans (by decide))
  have hpGlobal := (hpCut.trans_le (remaining_count_cutoff_mono (k := 9) hT0)).trans
    (by decide : 9 * (106055467963126275281 + 2) + 1 < 955 * 10 ^ 18)
  have hqGlobal := (hqCut.trans_le (remaining_count_cutoff_mono (k := 8) hT1)).trans
    (by decide : 8 * (222 * 10 ^ 19 + 2) + 1 < 178 * 10 ^ 20)
  have hrGlobal := (hrCut.trans_le (remaining_count_cutoff_mono (k := 7) hT2)).trans
    (by decide : 7 * (118 * 10 ^ 20 + 2) + 1 < 83 * 10 ^ 21)
  have hsGlobal := (hsCut.trans_le (remaining_count_cutoff_mono (k := 6) hT3)).trans
    (by decide : 6 * (125 * 10 ^ 22 + 2) + 1 < 76 * 10 ^ 23)
  have htGlobal := (htCut.trans_le (remaining_count_cutoff_mono (k := 5) hT4)).trans
    (by decide : 5 * (27 * 10 ^ 24 + 2) + 1 < 136 * 10 ^ 24)
  exact ⟨p, hp, q, hq, r, hr, s, hs, t, ht, hpList, hqList, hrList, hsList, htList,
    hpq, hqr, hrs, hst, hpCut, hqCut, hrCut, hsCut, htCut, hpGlobal, hqGlobal, hrGlobal,
    hsGlobal, htGlobal, hCardt, hpMin, hqMin, hrMin, hsMin, htMin⟩

/-- With ten exterior primes including the close prime, the sixth minimum
beyond the enlarged core is below 3.3e28, leaving three more. -/
theorem near_exact_ten_base_sixth_cut {n b c : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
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
      t ∈ nearFifthCandidates b c p q r s ∧ p < q ∧ q < r ∧ r < s ∧ s < t ∧ t < u ∧
      p < remainingCountCutoff 9 (nearPrefixProducts b c []) ∧
      q < remainingCountCutoff 8 (nearPrefixProducts b c [p]) ∧
      r < remainingCountCutoff 7 (nearPrefixProducts b c [p,q]) ∧
      s < remainingCountCutoff 6 (nearPrefixProducts b c [p,q,r]) ∧
      t < remainingCountCutoff 5 (nearPrefixProducts b c [p,q,r,s]) ∧
      lowerThreshold (nearPrefixProducts b c [p,q,r,s,t]) ≤ 8 * 10 ^ 27 ∧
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
  obtain ⟨p, hp, q, hq, r, hr, s, hs, t, ht, hpList, hqList, hrList, hsList, htList, hpq, hqr, hrs,
      hst, hpCut, hqCut, hrCut, hsCut, htCut, _, _, _, _, _, hFour, hpMin, hqMin, hrMin, hsMin, htMin⟩ :=
    near_exact_ten_base_prefix_cuts h hS hm4 he4 hb hCore hc hcD hExact
  let Dp := insert p D
  let Dq := insert q Dp
  let Dr := insert r Dq
  let Ds := insert s Dr
  let Dt := insert t Ds
  let xs : List ℕ := [p,q,r,s,t]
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
  have hUnion : D ∪ xs.toFinset = Dt := by
    ext x
    simp [xs, Dt, Ds, Dr, Dq, Dp, or_left_comm]
  have hDtP : Dt ⊆ P := hUnion ▸ Finset.union_subset hDP
    (fun x hx => (Finset.mem_sdiff.mp (hOuter x (List.mem_toFinset.mp hx))).1)
  obtain ⟨hDen, hW0⟩ := near_prefix_products_data hP hb hc hDP hDistinct hOuter
  have hW : (∏ x ∈ Dt, W x) =
      ((nearPrefixProducts b c xs).1 : ℚ) / (nearPrefixProducts b c xs).2 := hUnion ▸ hW0
  have hT := near_exact_ten_sixth_threshold hb hc hpList hqList hrList hsList htList
    (hpCut.trans_le (remaining_count_cutoff_succ _ _))
    (hqCut.trans_le (remaining_count_cutoff_succ _ _))
    (hrCut.trans_le (remaining_count_cutoff_succ _ _))
    (hsCut.trans_le (remaining_count_cutoff_succ _ _))
  have hCard : (P \ Dt).card = 4 := hFour
  have hNE : (P \ Dt).Nonempty := Finset.card_pos.mp (hCard.symm ▸ (by decide : 0 < 4))
  let u := (P \ Dt).min' hNE
  have hu : u ∈ P \ Dt := (P \ Dt).min'_mem hNE
  have huMin (x : ℕ) (hx : x ∈ P \ Dt) : u ≤ x := (P \ Dt).min'_le x hx
  have hm := (near_count_of_balance hP E hm4 he4 hb hCoreP hc hcP).2
  have he := (seed_exponents_ge hP E hm4 he4 hb hCoreP).2
  have huCut : u < remainingCountCutoff 4 (nearPrefixProducts b c xs) :=
    minimum_lt_remaining_count_cutoff hP E hm he hDtP hFour (by decide) (by decide)
      hu huMin hDen hW (hT.trans (by decide))
  have hAbsolute : remainingCountCutoff 4 (nearPrefixProducts b c xs) < 33 * 10 ^ 27 :=
    (Nat.add_le_add_right (Nat.mul_le_mul_left 4 (Nat.add_le_add_right hT 2)) 1).trans_lt
      (by decide : 4 * (8 * 10 ^ 27 + 2) + 1 < 33 * 10 ^ 27)
  have hThree : (P \ insert u Dt).card = 3 :=
    (card_sdiff_insert_of_mem hu).trans (congrArg (fun k : ℕ => k - 1) hFour)
  exact ⟨p, hp, q, hq, r, hr, s, hs, t, ht, u, hu, hpList, hqList, hrList, hsList, htList,
    hpq, hqr, hrs, hst, lt_next htMin hu, hpCut, hqCut, hrCut, hsCut, htCut, hT, huCut,
    huCut.trans hAbsolute, hThree, hpMin, hqMin, hrMin, hsMin, htMin, huMin⟩

end OMA.Erdos1052Z11NearExactTenBaseCuts
