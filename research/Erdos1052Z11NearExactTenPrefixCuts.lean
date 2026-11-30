import Erdos1052Z11NearFifthCandidateCases
import Erdos1052Z11NearExactTenCountGap
import Erdos1052Z11NearExactTenCountBalance
import Erdos1052Z11NearExactTenEarlyThresholds
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearExactTenPrefixCuts

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NearExteriorGapData (near_core_data)
open OMA.Erdos1052Z11NearFourBounds (nearProducts near_products_eq near_weight_eq extend_weight_eq)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)
open OMA.Erdos1052Z11TenPrefixRanges (lowerThreshold)
open OMA.Erdos1052Z11NearMinimumCandidates (nearMinimumCandidates)
open OMA.Erdos1052Z11NearSecondCandidates (nearSecondCandidates)
open OMA.Erdos1052Z11NearThirdCandidates (nearThirdCandidates)
open OMA.Erdos1052Z11NearFourthExterior (nearFourthCandidates)
open OMA.Erdos1052Z11NearFifthCandidateCases (nearFifthCandidates near_fifth_exterior_cases)
open OMA.Erdos1052Z11NearFourthThresholds (near_fourth_threshold_bounds)
open OMA.Erdos1052Z11NearFifthThresholds (near_fifth_threshold_bounds)
open OMA.Erdos1052Z11NearExactTenEarlyThresholds (near_exact_ten_early_thresholds_sharp)
open OMA.Erdos1052Z11NearExactTenCountGap (near_exact_ten_count_cap)
open OMA.Erdos1052Z11NearExactTenCountBalance
  (cutoff_of_count_abundance raw_products_lt_two_of_balance)
open OMA.Erdos1052Z11ExteriorCore45Certificates (seed_exponents_ge)
open OMA.Erdos1052Z11FourExteriorPrimesAfterCore45 (near_count_of_balance)
open private W from Erdos1052Z11Without240283
open private prime_of_mem_closePrimes from Erdos1052Z11LeastPrimeCandidatesAfterCore45
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 22000
set_option maxHeartbeats 7000000

/-- The unreduced abundance products for a close-prime core and an exterior prefix. -/
def nearPrefixProducts (b c : ℕ) (xs : List ℕ) : ℕ × ℕ :=
  xs.foldl extendProducts (nearProducts b c)

/-- The abundance cutoff with k remaining exterior primes. -/
def remainingCountCutoff (k : ℕ) (R : ℕ × ℕ) : ℕ :=
  k * (lowerThreshold R + 2) + 1

/-- The least remaining prime is below the count-sensitive abundance cutoff. -/
theorem minimum_lt_remaining_count_cutoff {m e k x : ℕ} {R : ℕ × ℕ} {P D : Finset ℕ}
    (hP : ∀ y ∈ P, y.Prime ∧ y ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ y ∈ P, (y + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ y ∈ P, y)
    (hm : 414 ≤ m) (he : 78 ≤ e) (hD : D ⊆ P)
    (hk : (P \ D).card = k) (hkPos : 0 < k) (hkUpper : k ≤ 10)
    (hx : x ∈ P \ D) (hxMin : ∀ y ∈ P \ D, x ≤ y)
    (hDen : 0 < R.2) (hW : (∏ y ∈ D, W y) = (R.1 : ℚ) / R.2)
    (hThreshold : lowerThreshold R ≤ 10 ^ 30) :
    x < remainingCountCutoff k R := by
  have hGap := raw_products_lt_two_of_balance hP E hD hDen hW
  obtain ⟨hL, hCap⟩ := near_exact_ten_count_cap hDen hGap hThreshold hkPos hkUpper
  exact cutoff_of_count_abundance hP E hD hk ⟨hx, hxMin⟩ hL hm he hW hCap

private theorem card_sdiff_insert_of_mem {P D : Finset ℕ} {x : ℕ} (hx : x ∈ P \ D) :
    (P \ insert x D).card = (P \ D).card - 1 := by
  rw [Finset.sdiff_insert, Finset.card_erase_of_mem hx]

private theorem remaining_count_cutoff_mono {k : ℕ} {R : ℕ × ℕ} {T : ℕ}
    (hT : lowerThreshold R ≤ T) : remainingCountCutoff k R ≤ k * (T + 2) + 1 := by
  exact Nat.add_le_add_right (Nat.mul_le_mul_left k (Nat.add_le_add_right hT 2)) 1

/-- The first five simple exterior primes in the exactly-ten case satisfy
the catalog restrictions and the count-sensitive cutoffs directly on n. -/
theorem near_exact_ten_prefix_cuts {n b c : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n)
    (hExact : let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
      (P \ insert c (coreWith2179742219647188991 b)).card = 10) :
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
    let D := insert c (coreWith2179742219647188991 b)
    ∃ p ∈ P \ D, ∃ q ∈ P \ insert p D, ∃ r ∈ P \ insert q (insert p D),
      ∃ s ∈ P \ insert r (insert q (insert p D)),
      ∃ t ∈ P \ insert s (insert r (insert q (insert p D))),
      p ∈ nearMinimumCandidates b c ∧ q ∈ nearSecondCandidates b c p ∧
      r ∈ nearThirdCandidates b c p q ∧ s ∈ nearFourthCandidates b c p q r ∧
      t ∈ nearFifthCandidates b c p q r s ∧ p < q ∧ q < r ∧ r < s ∧ s < t ∧
      p < remainingCountCutoff 10 (nearPrefixProducts b c []) ∧
      q < remainingCountCutoff 9 (nearPrefixProducts b c [p]) ∧
      r < remainingCountCutoff 8 (nearPrefixProducts b c [p,q]) ∧
      s < remainingCountCutoff 7 (nearPrefixProducts b c [p,q,r]) ∧
      t < remainingCountCutoff 6 (nearPrefixProducts b c [p,q,r,s]) ∧
      p < 1061 * 10 ^ 18 ∧ q < 2 * 10 ^ 22 ∧ r < 95 * 10 ^ 21 ∧
      s < 88 * 10 ^ 23 ∧ t < 163 * 10 ^ 24 ∧
      (P \ insert t (insert s (insert r (insert q (insert p D))))).card = 5 ∧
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
  have hCardp : (P \ Dp).card = 9 := (card_sdiff_insert_of_mem hp).trans
    (congrArg (fun k : ℕ => k - 1) hExact)
  have hCardq : (P \ Dq).card = 8 := (card_sdiff_insert_of_mem hq).trans
    (congrArg (fun k : ℕ => k - 1) hCardp)
  have hCardr : (P \ Dr).card = 7 := (card_sdiff_insert_of_mem hr).trans
    (congrArg (fun k : ℕ => k - 1) hCardq)
  have hCards : (P \ Ds).card = 6 := (card_sdiff_insert_of_mem hs).trans
    (congrArg (fun k : ℕ => k - 1) hCardr)
  have hCardt : (P \ Dt).card = 5 := (card_sdiff_insert_of_mem ht).trans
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
  have hpCut : p < remainingCountCutoff 10 R0 :=
    minimum_lt_remaining_count_cutoff hP E hm he hDP hExact (by decide) (by decide) hp hpMin hDen0 hW0
      (hT0.trans (by decide))
  have hqCut : q < remainingCountCutoff 9 R1 :=
    minimum_lt_remaining_count_cutoff hP E hm he hDpP hCardp (by decide) (by decide) hq hqMin hDen1 hW1
      (hT1.trans (by decide))
  have hrCut : r < remainingCountCutoff 8 R2 :=
    minimum_lt_remaining_count_cutoff hP E hm he hDqP hCardq (by decide) (by decide) hr hrMin hDen2 hW2
      (hT2.trans (by decide))
  have hsCut : s < remainingCountCutoff 7 R3 :=
    minimum_lt_remaining_count_cutoff hP E hm he hDrP hCardr (by decide) (by decide) hs hsMin hDen3 hW3
      (hT3.trans (by decide))
  have htCut : t < remainingCountCutoff 6 R4 :=
    minimum_lt_remaining_count_cutoff hP E hm he hDsP hCards (by decide) (by decide) ht htMin hDen4 hW4
      (hT4.trans (by decide))
  have hpGlobal := (hpCut.trans_le (remaining_count_cutoff_mono (k := 10) hT0)).trans
    (by decide : 10 * (106055467963126275281 + 2) + 1 < 1061 * 10 ^ 18)
  have hqGlobal := (hqCut.trans_le (remaining_count_cutoff_mono (k := 9) hT1)).trans
    (by decide : 9 * (222 * 10 ^ 19 + 2) + 1 < 2 * 10 ^ 22)
  have hrGlobal := (hrCut.trans_le (remaining_count_cutoff_mono (k := 8) hT2)).trans
    (by decide : 8 * (118 * 10 ^ 20 + 2) + 1 < 95 * 10 ^ 21)
  have hsGlobal := (hsCut.trans_le (remaining_count_cutoff_mono (k := 7) hT3)).trans
    (by decide : 7 * (125 * 10 ^ 22 + 2) + 1 < 88 * 10 ^ 23)
  have htGlobal := (htCut.trans_le (remaining_count_cutoff_mono (k := 6) hT4)).trans
    (by decide : 6 * (27 * 10 ^ 24 + 2) + 1 < 163 * 10 ^ 24)
  exact ⟨p, hp, q, hq, r, hr, s, hs, t, ht, hpList, hqList, hrList, hsList, htList,
    hpq, hqr, hrs, hst, hpCut, hqCut, hrCut, hsCut, htCut, hpGlobal, hqGlobal, hrGlobal,
    hsGlobal, htGlobal, hCardt, hpMin, hqMin, hrMin, hsMin, htMin⟩

end OMA.Erdos1052Z11NearExactTenPrefixCuts
