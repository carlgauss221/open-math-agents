import Erdos1052Z11NearExactTenBaseCuts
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
open OMA.Erdos1052Z11NearExactTenCountBalance (cutoff_of_count_abundance)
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
  have hExterior : (P \ D).card = 11 := by
    have hShift : (P \ D).card + 1 = (P \ coreWith2179742219647188991 b).card :=
      near_count_sub_after_close hb hc hcP
    change (P \ coreWith2179742219647188991 b).card = 12 at hExact
    omega
  have hCardp : (P \ Dp).card = 10 := (card_sdiff_insert_of_mem hp).trans
    (congrArg (fun k : ℕ => k - 1) hExterior)
  have hCardq : (P \ Dq).card = 9 := (card_sdiff_insert_of_mem hq).trans
    (congrArg (fun k : ℕ => k - 1) hCardp)
  have hCardr : (P \ Dr).card = 8 := (card_sdiff_insert_of_mem hr).trans
    (congrArg (fun k : ℕ => k - 1) hCardq)
  have hCards : (P \ Ds).card = 7 := (card_sdiff_insert_of_mem hs).trans
    (congrArg (fun k : ℕ => k - 1) hCardr)
  have hCardt : (P \ Dt).card = 6 := (card_sdiff_insert_of_mem ht).trans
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
  obtain ⟨hL,hCap⟩ := first_eleven_cut_checked b hb c hc
  have hpCut : p < remainingCountCutoff 11 R0 :=
    cutoff_of_count_abundance hP E hDP hExterior ⟨hp,hpMin⟩ hL hm he hW0 hCap
  have hqCut : q < remainingCountCutoff 10 R1 :=
    minimum_lt_remaining_count_cutoff hP E hm he hDpP hCardp (by decide) (by decide) hq hqMin hDen1 hW1
      (hT1.trans (by decide))
  have hrCut : r < remainingCountCutoff 9 R2 :=
    minimum_lt_remaining_count_cutoff hP E hm he hDqP hCardq (by decide) (by decide) hr hrMin hDen2 hW2
      (hT2.trans (by decide))
  have hsCut : s < remainingCountCutoff 8 R3 :=
    minimum_lt_remaining_count_cutoff hP E hm he hDrP hCardr (by decide) (by decide) hs hsMin hDen3 hW3
      (hT3.trans (by decide))
  have htCut : t < remainingCountCutoff 7 R4 :=
    minimum_lt_remaining_count_cutoff hP E hm he hDsP hCards (by decide) (by decide) ht htMin hDen4 hW4
      (hT4.trans (by decide))
  have hpGlobal := (hpCut.trans_le (remaining_count_cutoff_mono (k := 11) hT0)).trans
    (by decide : 11 * (106055467963126275281 + 2) + 1 < 1167 * 10 ^ 18)
  have hqGlobal := (hqCut.trans_le (remaining_count_cutoff_mono (k := 10) hT1)).trans
    (by decide : 10 * (222 * 10 ^ 19 + 2) + 1 < 2221 * 10 ^ 19)
  have hrGlobal := (hrCut.trans_le (remaining_count_cutoff_mono (k := 9) hT2)).trans
    (by decide : 9 * (118 * 10 ^ 20 + 2) + 1 < 1063 * 10 ^ 20)
  have hsGlobal := (hsCut.trans_le (remaining_count_cutoff_mono (k := 8) hT3)).trans
    (by decide : 8 * (125 * 10 ^ 22 + 2) + 1 < 1001 * 10 ^ 22)
  have htGlobal := (htCut.trans_le (remaining_count_cutoff_mono (k := 7) hT4)).trans
    (by decide : 7 * (27 * 10 ^ 24 + 2) + 1 < 1891 * 10 ^ 23)
  exact ⟨p, hp, q, hq, r, hr, s, hs, t, ht, hpList, hqList, hrList, hsList, htList,
    hpq, hqr, hrs, hst, hpCut, hqCut, hrCut, hsCut, htCut, hpGlobal, hqGlobal, hrGlobal,
    hsGlobal, htGlobal, hCardt, hpMin, hqMin, hrMin, hsMin, htMin⟩

end OMA.Erdos1052Z11NearExactTwelveBaseCuts
