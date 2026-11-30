import Erdos1052Z11NearExactTenBaseCuts
import Erdos1052Z11NearGroupedCountCuts
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearExactTwelveBaseCuts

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
open OMA.Erdos1052Z11ExteriorCore45Certificates (seed_exponents_ge)
open OMA.Erdos1052Z11FourExteriorPrimesAfterCore45 (near_count_of_balance)
open OMA.Erdos1052Z11ExteriorSeedBounds (seedRatio)
open OMA.Erdos1052Z11NearGroupedCountCuts (cutoff_of_grouped_tail_abundance minimum_lt_grouped_count_cutoff)
open private weight_one from Erdos1052Z11Without240283
open private weight_antitone_of_pos from Erdos1052Z11SingleExteriorGap
open private W from Erdos1052Z11Without240283
open private prime_of_mem_closePrimes from Erdos1052Z11LeastPrimeCandidatesAfterCore45
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private card_sdiff_insert_of_mem remaining_count_cutoff_mono from Erdos1052Z11NearExactTenPrefixCuts

set_option maxRecDepth 22000
set_option maxHeartbeats 7000000

private theorem first_eleven_cut_checked : ∀ b ∈ partners, ∀ c ∈ closePrimes,
    let R := nearPrefixProducts b c []
    let L := remainingCountCutoff 11 R
    3 ≤ L ∧ seedRatio 414 78 * ((R.1 : ℚ) / R.2) * W L ^ 11 < 2 := by
  decide +kernel

/-- The existing five cuts require only a bound on the remaining abundance weights. -/
theorem near_base_prefix_cuts_with_tail_cap {n b c : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n)
    (hTail :
      let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
      let D := insert c (coreWith2179742219647188991 b)
      ∀ (A : Finset ℕ) (j L : ℕ), D ⊆ A → A ⊆ P → A.card = D.card + j →
        (∀ p ∈ A \ D, p < 10 ^ 39) → 0 < L → L ≤ 3 * 10 ^ 37 →
        (∀ p ∈ P \ A, L ≤ p) → (∏ p ∈ P \ A, W p) ≤ W L ^ (11 - j)) :
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
    let D := insert c (coreWith2179742219647188991 b)
    ∃ p ∈ P \ D, ∃ q ∈ P \ insert p D, ∃ r ∈ P \ insert q (insert p D),
      ∃ s ∈ P \ insert r (insert q (insert p D)),
      ∃ t ∈ P \ insert s (insert r (insert q (insert p D))),
      p ∈ nearMinimumCandidates b c ∧ q ∈ nearSecondCandidates b c p ∧
      r ∈ nearThirdCandidates b c p q ∧ s ∈ nearFourthCandidates b c p q r ∧
      t ∈ nearFifthCandidates b c p q r s ∧ p < q ∧ q < r ∧ r < s ∧ s < t ∧
      p < remainingCountCutoff 11 (nearPrefixProducts b c []) ∧
      q < remainingCountCutoff 10 (nearPrefixProducts b c [p]) ∧
      r < remainingCountCutoff 9 (nearPrefixProducts b c [p,q]) ∧
      s < remainingCountCutoff 8 (nearPrefixProducts b c [p,q,r]) ∧
      t < remainingCountCutoff 7 (nearPrefixProducts b c [p,q,r,s]) ∧
      p < 1167 * 10 ^ 18 ∧ q < 2221 * 10 ^ 19 ∧ r < 1063 * 10 ^ 20 ∧
      s < 1001 * 10 ^ 22 ∧ t < 1891 * 10 ^ 23 ∧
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
  have hDDp : D ⊆ Dp := Finset.subset_insert p D
  have hDDq : D ⊆ Dq := hDDp.trans (Finset.subset_insert q Dp)
  have hDDr : D ⊆ Dr := hDDq.trans (Finset.subset_insert r Dq)
  have hDDs : D ⊆ Ds := hDDr.trans (Finset.subset_insert s Dr)
  have hCardp : Dp.card = D.card + 1 := Finset.card_insert_of_notMem hpOut
  have hCardq : Dq.card = D.card + 2 := by
    change (insert q Dp).card = _
    rw [Finset.card_insert_of_notMem hqOut, hCardp]
  have hCardr : Dr.card = D.card + 3 := by
    change (insert r Dq).card = _
    rw [Finset.card_insert_of_notMem hrOut, hCardq]
  have hCards : Ds.card = D.card + 4 := by
    change (insert s Dr).card = _
    rw [Finset.card_insert_of_notMem hsOut, hCardr]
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
  have hSmallEmpty : ∀ x ∈ D \ D, x < 10 ^ 39 := by simp
  have hAppendSmall {A : Finset ℕ} {x : ℕ} (hA : ∀ a ∈ A \ D, a < 10 ^ 39)
      (hx : x < 10 ^ 39) : ∀ a ∈ insert x A \ D, a < 10 ^ 39 := by
    intro a ha
    obtain ⟨haA, haD⟩ := Finset.mem_sdiff.mp ha
    rcases Finset.mem_insert.mp haA with rfl | haA
    · exact hx
    · exact hA a (Finset.mem_sdiff.mpr ⟨haA, haD⟩)
  have hRange {k : ℕ} {R : ℕ × ℕ} (hk : k ≤ 11) (hT : lowerThreshold R ≤ 10 ^ 30) :
      remainingCountCutoff k R ≤ 3 * 10 ^ 37 := calc
    _ ≤ k * (10 ^ 30 + 2) + 1 := remaining_count_cutoff_mono hT
    _ ≤ 11 * (10 ^ 30 + 2) + 1 :=
      Nat.add_le_add_right (Nat.mul_le_mul_right _ hk) 1
    _ ≤ _ := by decide
  obtain ⟨hL, hCap⟩ := first_eleven_cut_checked b hb c hc
  change 3 ≤ remainingCountCutoff 11 R0 at hL
  have hpCut : p < remainingCountCutoff 11 R0 :=
    cutoff_of_grouped_tail_abundance hP E hDP ⟨hp, hpMin⟩ hL hm he hW0 hCap
      (hTail D 0 _ (fun _ ha => ha) hDP rfl hSmallEmpty ((by decide : 0 < 3).trans_le hL)
        (hRange (by decide) (hT0.trans (by decide))))
  have hpGlobal := (hpCut.trans_le (remaining_count_cutoff_mono (k := 11) hT0)).trans
    (by decide : 11 * (106055467963126275281 + 2) + 1 < 1167 * 10 ^ 18)
  have hSmall1 : ∀ x ∈ Dp \ D, x < 10 ^ 39 :=
    hAppendSmall hSmallEmpty (hpGlobal.trans_le (by decide))
  have hCutFor {A : Finset ℕ} {x j : ℕ} {R : ℕ × ℕ}
      (hDA : D ⊆ A) (hAP : A ⊆ P) (hCard : A.card = D.card + j)
      (hSmall : ∀ a ∈ A \ D, a < 10 ^ 39) (hPos : 0 < 11 - j) (hUpper : 11 - j ≤ 10)
      (hx : x ∈ P \ A) (hFloor : ∀ a ∈ P \ A, x ≤ a) (hDen : 0 < R.2)
      (hWeight : (∏ a ∈ A, W a) = (R.1 : ℚ) / R.2) (hThreshold : lowerThreshold R ≤ 10 ^ 30) :
      x < remainingCountCutoff (11 - j) R := by
    have hPosL : 0 < remainingCountCutoff (11 - j) R := by unfold remainingCountCutoff; omega
    apply minimum_lt_grouped_count_cutoff hP E hm he hAP hPos hUpper hx hFloor hDen hWeight hThreshold
    exact hTail A j _ hDA hAP hCard hSmall hPosL (hRange (by omega) hThreshold)
  have hqCut : q < remainingCountCutoff 10 R1 :=
    hCutFor hDDp hDpP hCardp hSmall1 (by decide) (by decide) hq hqMin hDen1 hW1 (hT1.trans (by decide))
  have hqGlobal := (hqCut.trans_le (remaining_count_cutoff_mono (k := 10) hT1)).trans
    (by decide : 10 * (222 * 10 ^ 19 + 2) + 1 < 2221 * 10 ^ 19)
  have hSmall2 : ∀ x ∈ Dq \ D, x < 10 ^ 39 :=
    hAppendSmall hSmall1 (hqGlobal.trans_le (by decide))
  have hrCut : r < remainingCountCutoff 9 R2 :=
    hCutFor hDDq hDqP hCardq hSmall2 (by decide) (by decide) hr hrMin hDen2 hW2 (hT2.trans (by decide))
  have hrGlobal := (hrCut.trans_le (remaining_count_cutoff_mono (k := 9) hT2)).trans
    (by decide : 9 * (118 * 10 ^ 20 + 2) + 1 < 1063 * 10 ^ 20)
  have hSmall3 : ∀ x ∈ Dr \ D, x < 10 ^ 39 :=
    hAppendSmall hSmall2 (hrGlobal.trans_le (by decide))
  have hsCut : s < remainingCountCutoff 8 R3 :=
    hCutFor hDDr hDrP hCardr hSmall3 (by decide) (by decide) hs hsMin hDen3 hW3 (hT3.trans (by decide))
  have hsGlobal := (hsCut.trans_le (remaining_count_cutoff_mono (k := 8) hT3)).trans
    (by decide : 8 * (125 * 10 ^ 22 + 2) + 1 < 1001 * 10 ^ 22)
  have hSmall4 : ∀ x ∈ Ds \ D, x < 10 ^ 39 :=
    hAppendSmall hSmall3 (hsGlobal.trans_le (by decide))
  have htCut : t < remainingCountCutoff 7 R4 :=
    hCutFor hDDs hDsP hCards hSmall4 (by decide) (by decide) ht htMin hDen4 hW4 (hT4.trans (by decide))
  have htGlobal := (htCut.trans_le (remaining_count_cutoff_mono (k := 7) hT4)).trans
    (by decide : 7 * (27 * 10 ^ 24 + 2) + 1 < 1891 * 10 ^ 23)
  exact ⟨p, hp, q, hq, r, hr, s, hs, t, ht, hpList, hqList, hrList, hsList, htList,
    hpq, hqr, hrs, hst, hpCut, hqCut, hrCut, hsCut, htCut, hpGlobal, hqGlobal, hrGlobal,
    hsGlobal, htGlobal, hpMin, hqMin, hrMin, hsMin, htMin⟩

/-- When twelve primes lie outside the original core, the close prime leaves eleven.
The first five minima obey the count-sensitive cuts for 11, 10, 9, 8 and 7 remaining primes. -/
theorem near_exact_twelve_base_prefix_cuts {n b c : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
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
      p ∈ nearMinimumCandidates b c ∧ q ∈ nearSecondCandidates b c p ∧
      r ∈ nearThirdCandidates b c p q ∧ s ∈ nearFourthCandidates b c p q r ∧
      t ∈ nearFifthCandidates b c p q r s ∧ p < q ∧ q < r ∧ r < s ∧ s < t ∧
      p < remainingCountCutoff 11 (nearPrefixProducts b c []) ∧
      q < remainingCountCutoff 10 (nearPrefixProducts b c [p]) ∧
      r < remainingCountCutoff 9 (nearPrefixProducts b c [p,q]) ∧
      s < remainingCountCutoff 8 (nearPrefixProducts b c [p,q,r]) ∧
      t < remainingCountCutoff 7 (nearPrefixProducts b c [p,q,r,s]) ∧
      p < 1167 * 10 ^ 18 ∧ q < 2221 * 10 ^ 19 ∧ r < 1063 * 10 ^ 20 ∧
      s < 1001 * 10 ^ 22 ∧ t < 1891 * 10 ^ 23 ∧
      (P \ insert t (insert s (insert r (insert q (insert p D))))).card = 6 ∧
      (∀ x ∈ P \ D, p ≤ x) ∧ (∀ x ∈ P \ insert p D, q ≤ x) ∧
      (∀ x ∈ P \ insert q (insert p D), r ≤ x) ∧
      (∀ x ∈ P \ insert r (insert q (insert p D)), s ≤ x) ∧
      ∀ x ∈ P \ insert s (insert r (insert q (insert p D))), t ≤ x := by
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
  let D := insert c (coreWith2179742219647188991 b)
  obtain ⟨hP, _, hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  obtain ⟨_, hc2, hc11⟩ := near_core_data hb hc
  have hcP : c ∈ P := Finset.mem_filter.mpr
    ⟨Finset.mem_erase.mpr ⟨hc2, Nat.mem_primeFactors.mpr
      ⟨prime_of_mem_closePrimes hc, hcD, h.2.ne'⟩⟩, by simpa using hc11⟩
  have hDP : D ⊆ P := Finset.insert_subset hcP hCoreP
  have hExterior : (P \ D).card = 11 := by
    have hShift : (P \ D).card + 1 = (P \ coreWith2179742219647188991 b).card :=
      near_count_sub_after_close hb hc hcP
    change (P \ coreWith2179742219647188991 b).card = 12 at hExact
    omega
  have hCount (A : Finset ℕ) (j L : ℕ) (_ : D ⊆ A) (hAP : A ⊆ P)
      (hCard : A.card = D.card + j) (_ : ∀ p ∈ A \ D, p < 10 ^ 39)
      (hL : 0 < L) (_ : L ≤ 3 * 10 ^ 37) (hFloor : ∀ p ∈ P \ A, L ≤ p) :
      (∏ p ∈ P \ A, W p) ≤ W L ^ (11 - j) := by
    have hDCount := Finset.card_sdiff_add_card_eq_card hDP
    have hACount := Finset.card_sdiff_add_card_eq_card hAP
    have hEqual : (P \ A).card = 11 - j := by omega
    calc
      _ ≤ ∏ _p ∈ P \ A, W L := Finset.prod_le_prod
        (fun p _ => zero_le_one.trans (weight_one p)) (fun p hp => weight_antitone_of_pos hL (hFloor p hp))
      _ = _ := by rw [Finset.prod_const, hEqual]
  obtain ⟨p, hp, q, hq, r, hr, s, hs, t, ht, hpList, hqList, hrList, hsList, htList,
    hpq, hqr, hrs, hst, hpCut, hqCut, hrCut, hsCut, htCut, hpGlobal, hqGlobal, hrGlobal,
    hsGlobal, htGlobal, hpMin, hqMin, hrMin, hsMin, htMin⟩ :=
    near_base_prefix_cuts_with_tail_cap h hS hm4 he4 hb hCore hc hcD hCount
  have hCardt : (P \ insert t (insert s (insert r (insert q (insert p D))))).card = 6 := by
    rw [card_sdiff_insert_of_mem ht, card_sdiff_insert_of_mem hs, card_sdiff_insert_of_mem hr,
      card_sdiff_insert_of_mem hq, card_sdiff_insert_of_mem hp, hExterior]
  exact ⟨p, hp, q, hq, r, hr, s, hs, t, ht, hpList, hqList, hrList, hsList, htList,
    hpq, hqr, hrs, hst, hpCut, hqCut, hrCut, hsCut, htCut, hpGlobal, hqGlobal, hrGlobal,
    hsGlobal, htGlobal, hCardt, hpMin, hqMin, hrMin, hsMin, htMin⟩

end OMA.Erdos1052Z11NearExactTwelveBaseCuts
