import Erdos1052Z11NearFourthExterior
import Erdos1052Z11NearFifthThresholds
import Erdos1052Z11NearFifthGapBound
import Erdos1052Z11NearFifthPureTail
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearFifthExterior

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11ExteriorCore45Certificates (seed_exponents_ge)
open OMA.Erdos1052Z11ExteriorSeedBounds (seedRatio seedRatio_nonneg seedRatio_le abundance_eq_of_balance)
open OMA.Erdos1052Z11NearExteriorGapData (near_core_data)
open OMA.Erdos1052Z11NearFourBounds (nearProducts near_weight_eq extend_weight_eq)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)
open OMA.Erdos1052Z11TenPrefixRanges (lowerThreshold)
open OMA.Erdos1052Z11NearMinimumSupport (availableFactors)
open OMA.Erdos1052Z11NearMinimumCandidates (nearMinimumCandidates)
open OMA.Erdos1052Z11NearSecondCandidates (nearSecondCandidates)
open OMA.Erdos1052Z11NearThirdCandidates (nearThirdCandidates)
open OMA.Erdos1052Z11NearThirdSupport (third_available_factors_data)
open OMA.Erdos1052Z11NearFourthSupport (fourth_available_factor_of_supported_successor)
open OMA.Erdos1052Z11NearFourthExterior (nearFourthCandidates near_fourth_exterior_cases)
open OMA.Erdos1052Z11NearFifthThresholds (near_fifth_threshold_bounds)
open OMA.Erdos1052Z11NearFifthGapBound (near_fifth_gap_bound)
open OMA.Erdos1052Z11NearFifthPureTail (near_fifth_pure_prod_le)
open OMA.Erdos1052Z11PureSuccessorTail (tailDelta)
open OMA.Erdos1052Z11FourExteriorPrimesAfterCore45 (near_count_of_balance)
open OMA.Erdos1052Z11WeightedExteriorRoots (exterior_prod_le_weighted)
open private W B weight_one from Erdos1052Z11Without240283
open private lt_next from Erdos1052Z11ExcludeNearExactSix
open private prime_of_mem_closePrimes from Erdos1052Z11LeastPrimeCandidatesAfterCore45
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 22000
set_option maxHeartbeats 7000000
set_option exponentiation.threshold 512

/-- The cutoff computed from the raw abundance after four simple exterior primes. -/
def closeFifthLimit (b c p q r s : ℕ) : ℕ :=
  80 * lowerThreshold
    (extendProducts (extendProducts (extendProducts (extendProducts (nearProducts b c) p) q) r) s) + 1

/-- The fifth exterior minimum exists independently of the exterior cardinality. -/
theorem near_fifth_lt_of_balance {m e b c p q r s : ℕ} {P : Finset ℕ}
    (hP : ∀ x ∈ P, x.Prime ∧ x ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ x ∈ P, (x + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ x ∈ P, x)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hb : b ∈ partners)
    (hCore : coreWith2179742219647188991 b ⊆ P) (hc : c ∈ closePrimes) (hcP : c ∈ P)
    (hp : p ∈ P \ insert c (coreWith2179742219647188991 b))
    (hq : q ∈ P \ insert p (insert c (coreWith2179742219647188991 b)))
    (hr : r ∈ P \ insert q (insert p (insert c (coreWith2179742219647188991 b))))
    (hs : s ∈ P \ insert r (insert q (insert p (insert c (coreWith2179742219647188991 b)))))
    (hr11 : r ≠ 11) (hs11 : s ≠ 11)
    (hpList : p ∈ nearMinimumCandidates b c)
    (hqList : q ∈ nearSecondCandidates b c p)
    (hrList : r ∈ nearThirdCandidates b c p q)
    (hsList : s ∈ nearFourthCandidates b c p q r) :
    let Ds := insert s (insert r (insert q (insert p (insert c (coreWith2179742219647188991 b)))))
    ∃ t ∈ P \ Ds, t < closeFifthLimit b c p q r s ∧ t < 22 * 10 ^ 26 ∧
      ∀ x ∈ P \ Ds, t ≤ x := by
  let D := insert c (coreWith2179742219647188991 b)
  let Dp := insert p D
  let Dq := insert q Dp
  let Dr := insert r Dq
  let Ds := insert s Dr
  let S0 := insert q (insert p (availableFactors b c))
  let S := insert s (insert r S0)
  let L := closeFifthLimit b c p q r s
  let R := extendProducts (extendProducts (extendProducts (extendProducts (nearProducts b c) p) q) r) s
  change ∃ t ∈ P \ Ds, t < L ∧ t < 22 * 10 ^ 26 ∧ ∀ x ∈ P \ Ds, t ≤ x
  have hDP : D ⊆ P := Finset.insert_subset hcP hCore
  obtain ⟨hpP, hpOut⟩ := Finset.mem_sdiff.mp hp
  obtain ⟨hqP, hqOut⟩ := Finset.mem_sdiff.mp hq
  obtain ⟨hrP, hrOut⟩ := Finset.mem_sdiff.mp hr
  obtain ⟨hsP, hsOut⟩ := Finset.mem_sdiff.mp hs
  have hDpP : Dp ⊆ P := Finset.insert_subset hpP hDP
  have hDqP : Dq ⊆ P := Finset.insert_subset hqP hDpP
  have hDrP : Dr ⊆ P := Finset.insert_subset hrP hDqP
  have hDsP : Ds ⊆ P := Finset.insert_subset hsP hDrP
  obtain ⟨hS0Card, hS0Sub, _, _, _⟩ := third_available_factors_data hP E hb hc hDP hp hq
  have hSSub : insert r S0 ⊆ Dr := Finset.insert_subset_insert r hS0Sub
  have hCard : S.card = 19 := by
    rw [Finset.card_insert_of_notMem (fun h => hsOut (hSSub h)),
      Finset.card_insert_of_notMem (fun h => hrOut (hS0Sub h)), hS0Card]
  have hm := (near_count_of_balance hP E hm4 he4 hb hCore hc hcP).2
  have he := (seed_exponents_ge hP E hm4 he4 hb hCore).2
  obtain ⟨hDen, hGap, hTLo, hTHi⟩ := near_fifth_threshold_bounds hb hc hpList hqList hrList hsList
  obtain ⟨hL3, hPureLo, hLHi, hCap⟩ := near_fifth_gap_bound hDen hGap hTLo hTHi
  have hL2 : 2 ≤ L := (by decide : 2 ≤ 3).trans hL3
  have hExists : ∃ t ∈ P \ Ds, t < L := by
    by_contra! hEvery
    have hRoot (x : ℕ) (hx : x ∈ P \ Ds)
        (hFactors : ∀ y : ℕ, y.Prime → y ≠ 2 → y ≠ 11 → y ∣ x + 1 → y ∈ Ds)
        (hSome : ∃ y : ℕ, y.Prime ∧ y ≠ 2 ∧ y ≠ 11 ∧ y ∣ x + 1) :
        ∃ d ∈ S, d.Prime ∧ d ≠ 2 ∧ d ≠ 11 ∧ d ∣ x + 1 ∧ L ≤ x := by
      by_cases hsDvd : s ∣ x + 1
      · obtain ⟨hsPrime, hsTwo⟩ := hP s hsP
        exact ⟨s, Finset.mem_insert_self _ _, hsPrime, hsTwo, hs11, hsDvd, hEvery x hx⟩
      · have hOld (y : ℕ) (hy : y.Prime) (hyTwo : y ≠ 2) (hyEleven : y ≠ 11) (hyDvd : y ∣ x + 1) :
            y ∈ Dr := by
          rcases Finset.mem_insert.mp (hFactors y hy hyTwo hyEleven hyDvd) with heq | hyOld
          · exact (hsDvd (heq ▸ hyDvd)).elim
          · exact hyOld
        have hxOld := Finset.sdiff_subset_sdiff_right P (Finset.subset_insert s Dr) hx
        obtain ⟨d, hd, hdPrime, hdTwo, hdEleven, hdDvd⟩ :=
          fourth_available_factor_of_supported_successor hP E hm4 he4 hb hc hDP hp hq hr
            hr11 hxOld hOld hSome
        exact ⟨d, Finset.mem_insert_of_mem hd, hdPrime, hdTwo, hdEleven, hdDvd, hEvery x hx⟩
    have hPure (U : Finset ℕ) (hU : ∀ x ∈ U, x.Prime ∧ L ≤ x)
        (hShape : ∀ x ∈ U, ∃ a j : ℕ, x + 1 = 2 ^ a * 11 ^ j) :
        (∏ x ∈ U, B x) ≤ B L ^ 16 * (1 / (1 - tailDelta (10 ^ 29) 29)) :=
      near_fifth_pure_prod_le (L := L) hPureLo U hU hShape
    have hTail := exterior_prod_le_weighted (S := S) (floor := fun _ => L) hP E hL3 hEvery
      (fun _ _ => hL2) hRoot hPure
    rw [Finset.prod_const, hCard] at hTail
    have hWeight :=
      extend_weight_eq (hP s hsP).1.pos hsOut
        (extend_weight_eq (hP r hrP).1.pos hrOut
          (extend_weight_eq (hP q hqP).1.pos hqOut
            (extend_weight_eq (hP p hpP).1.pos hpOut (near_weight_eq hb hc hP hDP))))
    have hAbundance := abundance_eq_of_balance hP E
    have hEq : seedRatio m e * ((R.1 : ℚ) / R.2) * (∏ x ∈ P \ Ds, W x) = 2 := by
      rw [← hWeight, mul_assoc, mul_comm (∏ x ∈ Ds, W x), Finset.prod_sdiff hDsP, hAbundance]
    have hRatio : 0 ≤ ((R.1 : ℚ) / R.2) := by positivity
    have hTailNonneg : (0 : ℚ) ≤ ∏ x ∈ P \ Ds, W x :=
      Finset.prod_nonneg fun x _ => zero_le_one.trans (weight_one x)
    have hUpper := mul_le_mul (mul_le_mul_of_nonneg_right (seedRatio_le hm he) hRatio)
      hTail hTailNonneg (mul_nonneg (seedRatio_nonneg _ _) hRatio)
    rw [hEq] at hUpper
    exact (not_lt_of_ge hUpper) hCap
  obtain ⟨w, hw, hwHi⟩ := hExists
  have hNE : (P \ Ds).Nonempty := ⟨w, hw⟩
  let t := (P \ Ds).min' hNE
  have ht : t ∈ P \ Ds := (P \ Ds).min'_mem hNE
  have htMin (x : ℕ) (hx : x ∈ P \ Ds) : t ≤ x := (P \ Ds).min'_le x hx
  have htHi := (htMin w hw).trans_lt hwHi
  exact ⟨t, ht, htHi, htHi.trans hLHi, htMin⟩

/-- The first five simple exterior primes exist directly on n, with the fifth bounded
by the raw abundance and the explicit absolute cutoff. -/
theorem near_fifth_exterior_bound {n b c : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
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
  obtain ⟨p, hp, q, hq, r, hr, s, hs, hpList, hqList, hrList, hsList, hpq, hqr, hrs,
      _, _, hpMin, hqMin, hrMin, hsMin⟩ :=
    near_fourth_exterior_cases h hS hm4 he4 hb hCore hc hcD
  have hEleven (x : ℕ) (hx : x ∈ P) : x ≠ 11 := by
    simpa using (Finset.mem_filter.mp hx).2
  obtain ⟨t, ht, htHi, htGlobal, htMin⟩ :=
    near_fifth_lt_of_balance hP E hm4 he4 hb hCoreP hc hcP hp hq hr hs
      (hEleven r (Finset.mem_sdiff.mp hr).1) (hEleven s (Finset.mem_sdiff.mp hs).1)
      hpList hqList hrList hsList
  exact ⟨p, hp, q, hq, r, hr, s, hs, t, ht, hpList, hqList, hrList, hsList, hpq, hqr, hrs,
    lt_next hsMin ht, htHi, htGlobal, hpMin, hqMin, hrMin, hsMin, htMin⟩

end OMA.Erdos1052Z11NearFifthExterior
