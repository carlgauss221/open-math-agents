import Erdos1052Z11SeventhExteriorCandidateCases
import Erdos1052Z11SevenPrefixGapSieve
import Erdos1052Z11SevenPrefixGapBands
import Erdos1052Z11ExteriorCapAfterSevenInserts
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11EighthExteriorAfterCore45

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11SecondCoreSieve (secondCandidates)
open OMA.Erdos1052Z11ThirdExteriorCaps (second_data)
open OMA.Erdos1052Z11WeightedSecondExteriorAfterCore45 (weightedSecondPairs)
open OMA.Erdos1052Z11ShortFourthExterior (shortFourthCandidates)
open OMA.Erdos1052Z11FifthSourceSieve (fifthSourcePairs)
open OMA.Erdos1052Z11FifthCoreSieve (fifthCoreFloor)
open OMA.Erdos1052Z11FifthExteriorCandidateCases (fifthCandidates)
open OMA.Erdos1052Z11SixthSourceSieve (sixthSourcePairs)
open OMA.Erdos1052Z11SixthCoreSieve (sixthCoreFloor sixthCoreCandidates)
open OMA.Erdos1052Z11SixthExteriorCandidateCases (sixthCandidates)
open OMA.Erdos1052Z11SeventhSourceSieve (seventhSourcePairs)
open OMA.Erdos1052Z11SeventhCoreSieve (seventhCoreFloor seventhCoreCandidates)
open OMA.Erdos1052Z11SeventhExteriorCandidateCases (seventhCandidates far_seventh_candidate_cases)
open OMA.Erdos1052Z11FifthExteriorAfterCore45 (four_prefix_weighted_gap)
open OMA.Erdos1052Z11SixthExteriorAfterCore45 (five_prefix_weighted_gap)
open OMA.Erdos1052Z11SeventhExteriorAfterCore45 (six_prefix_weighted_gap)
open OMA.Erdos1052Z11SevenPrefixGapSieve (seven_prefix_gap)
open OMA.Erdos1052Z11SevenPrefixGapBands
  (seven_prefix_gap_of_early seven_prefix_gap_of_late seventh_prefix_gap_tail_cap tailDelta_6e28_lt_one)
open OMA.Erdos1052Z11ExteriorCapAfterSevenInserts (least_exterior_after_seven_insert_lt_of_pure_cap)
open OMA.Erdos1052Z11ExteriorCore45Certificates (available_count seed_exponents_ge)
open OMA.Erdos1052Z11ExteriorPaths (availableCoreFactors)
open OMA.Erdos1052Z11ExteriorSeedBounds (seedRatio)
open OMA.Erdos1052Z11PureSuccessorTail (tailDelta pure_successor_prod_le)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts B_nonneg)
open private W B from Erdos1052Z11Without240283
open private free free_data from Erdos1052Z11Core45FarSieveData
open private supported_eleven from Erdos1052Z11UniqueSource862117
open private far_floor from Erdos1052Z11SuppliesFirstShape
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private core_prod_lt_two from Erdos1052Z11FifthExteriorAfterCore45
open private fifth_covered sixth_covered seventh_covered floors_checked from Erdos1052Z11SevenPrefixGapSieve

set_option maxRecDepth 22000
set_option maxHeartbeats 9000000
set_option exponentiation.threshold 512

/-- The first seven exterior primes leave a uniform gap below abundance two. -/
theorem seven_prefix_weighted_gap {m e b p q r s t u v : ℕ} {P : Finset ℕ}
    (hP : ∀ x ∈ P, x.Prime ∧ x ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ x ∈ P, (x + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ x ∈ P, x)
    (hb : b ∈ partners) (hCoreP : coreWith2179742219647188991 b ⊆ P)
    (hp : p ∈ P \ coreWith2179742219647188991 b)
    (hq : q ∈ P \ insert p (coreWith2179742219647188991 b))
    (hr : r ∈ P \ insert q (insert p (coreWith2179742219647188991 b)))
    (hs : s ∈ P \ insert r (insert q (insert p (coreWith2179742219647188991 b))))
    (ht : t ∈ P \ insert s (insert r (insert q (insert p (coreWith2179742219647188991 b)))))
    (hu : u ∈ P \ insert t (insert s (insert r (insert q (insert p (coreWith2179742219647188991 b))))))
    (hv : v ∈ P \ insert u (insert t (insert s (insert r (insert q (insert p (coreWith2179742219647188991 b)))))))
    (hPair : (p, q) ∈ weightedSecondPairs b) (hrList : r ∈ secondCandidates b)
    (hsList : s ∈ shortFourthCandidates b) (htList : t ∈ fifthCandidates b) (huList : u ∈ sixthCandidates b)
    (hvList : v ∈ seventhCandidates b) (hsFloor : fifthCoreFloor b ≤ s)
    (hpq : p < q) (hqr : q < r) (hrs : r < s) (hst : s < t) (htu : t < u) (huv : u < v)
    (hvEligible : v ∈ seventhCoreCandidates b ∨
      ∃ d ∈ ({p, q, r, s, t, u} : Finset ℕ), (d, v) ∈ seventhSourcePairs b) :
    seedRatio 382 78 * (∏ x ∈ insert v
      (insert u (insert t (insert s (insert r (insert q (insert p (coreWith2179742219647188991 b))))))), W x)
      ≤ 2 - 1 / (10 : ℚ) ^ 26 := by
  let C := coreWith2179742219647188991 b
  obtain ⟨hpP, hpOut⟩ := Finset.mem_sdiff.mp hp
  obtain ⟨hqP, hqOut⟩ := Finset.mem_sdiff.mp hq
  obtain ⟨hrP, hrOut⟩ := Finset.mem_sdiff.mp hr
  obtain ⟨hsP, hsOut⟩ := Finset.mem_sdiff.mp hs
  obtain ⟨htP, htOut⟩ := Finset.mem_sdiff.mp ht
  obtain ⟨huP, huOut⟩ := Finset.mem_sdiff.mp hu
  obtain ⟨hvP, hvOut⟩ := Finset.mem_sdiff.mp hv
  let D4 := insert s (insert r (insert q (insert p C)))
  let D5 := insert t D4
  let D6 := insert u D5
  let D7 := insert v D6
  have hD4P : D4 ⊆ P :=
    Finset.insert_subset hsP (Finset.insert_subset hrP (Finset.insert_subset hqP (Finset.insert_subset hpP hCoreP)))
  have hD6P : D6 ⊆ P := Finset.insert_subset huP (Finset.insert_subset htP hD4P)
  have hD7P : D7 ⊆ P := Finset.insert_subset hvP hD6P
  change seedRatio 382 78 * (∏ x ∈ D7, W x) ≤ 2 - 1 / (10 : ℚ) ^ 26
  by_cases hLate : 51000000000000000000000 ≤ t ∨ 700000000000000000000000 ≤ u ∨ 25000000000000000000000000 ≤ v
  · have hGap4 : seedRatio 382 78 * (∏ x ∈ D4, W x) ≤ 2 - 12 / (10 : ℚ) ^ 23 :=
      four_prefix_weighted_gap hP E hb hCoreP hp hq hr hs hPair hrList hsList hpq hqr hrs
    have hGap5 : seedRatio 382 78 * (∏ x ∈ D5, W x) ≤ 2 - 6 / (10 : ℚ) ^ 24 :=
      five_prefix_weighted_gap hP E hb hCoreP hp hq hr hs ht hPair hrList hsList htList hsFloor hpq hqr hrs hst
    have hGap6 : seedRatio 382 78 * (∏ x ∈ D6, W x) ≤ 2 - 9 / (10 : ℚ) ^ 26 :=
      six_prefix_weighted_gap hP E hb hCoreP hp hq hr hs ht hu hPair hrList hsList htList huList
        hsFloor hpq hqr hrs hst htu
    have hSeed5 : seedRatio 382 78 * (∏ x ∈ D5, W x) =
        seedRatio 382 78 * (∏ x ∈ D4, W x) * W t := by
      change seedRatio 382 78 * (∏ x ∈ insert t D4, W x) = _
      rw [Finset.prod_insert (show t ∉ D4 from htOut)]
      ring
    have hSeed6 : seedRatio 382 78 * (∏ x ∈ D6, W x) =
        seedRatio 382 78 * (∏ x ∈ D4, W x) * W t * W u := by
      change seedRatio 382 78 * (∏ x ∈ insert u D5, W x) = _
      rw [Finset.prod_insert (show u ∉ D5 from huOut), ← hSeed5]
      ring
    have hSeed7 : seedRatio 382 78 * (∏ x ∈ D7, W x) =
        seedRatio 382 78 * (∏ x ∈ D4, W x) * W t * W u * W v := by
      change seedRatio 382 78 * (∏ x ∈ insert v D6, W x) = _
      rw [Finset.prod_insert (show v ∉ D6 from hvOut), ← hSeed6]
      ring
    rw [hSeed5] at hGap5
    rw [hSeed6] at hGap6
    rw [hSeed7]
    exact seven_prefix_gap_of_late hGap4 hGap5 hGap6 htu.le huv.le hLate
  · push Not at hLate
    obtain ⟨htHi, huSmall, hvSmall⟩ := hLate
    have hProd6 : (∏ x ∈ D6, W x) = (∏ x ∈ C, W x) * W p * W q * W r * W s * W t * W u := by
      dsimp only [D6, D5, D4]
      rw [Finset.prod_insert huOut, Finset.prod_insert htOut, Finset.prod_insert hsOut,
        Finset.prod_insert hrOut, Finset.prod_insert hqOut, Finset.prod_insert hpOut]
      ring
    have hProd7 : (∏ x ∈ D7, W x) = (∏ x ∈ C, W x) * W p * W q * W r * W s * W t * W u * W v := by
      change (∏ x ∈ insert v D6, W x) = _
      rw [Finset.prod_insert (show v ∉ D6 from hvOut), hProd6]
      ring
    have hSeedProd : seedRatio 382 78 * (∏ x ∈ D7, W x) =
        seedRatio 382 78 * (∏ x ∈ C, W x) * W p * W q * W r * W s * W t * W u * W v := by
      rw [hProd7]
      ring
    by_cases hEarly : 132000000000000000000 ≤ p ∨ 186000000000000000000 ≤ q ∨
        316000000000000000000 ≤ r ∨ 2500000000000000000000 ≤ s
    · obtain ⟨hIndependent, _, hqHi⟩ := Finset.mem_filter.mp hPair
      obtain ⟨hpFar, hqList⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hIndependent).1
      have hpFloor := far_floor b hb p hpFar
      have hqFloor := (second_data hb hqList hqHi).1
      have hRCheck : ∀ b ∈ partners, ∀ r ∈ secondCandidates b, 62331255119565671263 < r →
          70243201813508792023 ≤ r := by decide +kernel
      have hrFloor := hRCheck b hb r hrList (hqFloor.trans_lt hqr)
      have hSCheck : ∀ b ∈ partners, 111400390403704158943 ≤ fifthCoreFloor b := by decide +kernel
      obtain ⟨htBase, huBase, hvBase⟩ := floors_checked b hb
      have htFloor := htBase t (fifth_covered b hb (Finset.mem_filter.mpr ⟨htList, htHi⟩))
      have huFloor := huBase u (sixth_covered b hb (Finset.mem_filter.mpr ⟨huList, huSmall⟩))
      have hvFloor := hvBase v (seventh_covered b hb (Finset.mem_filter.mpr ⟨hvList, hvSmall⟩))
      rw [hSeedProd]
      exact seven_prefix_gap_of_early hb hpFloor hqFloor hrFloor ((hSCheck b hb).trans hsFloor)
        htFloor huFloor hvFloor hpq hqr hrs hst htu huv hEarly
    · push Not at hEarly
      obtain ⟨hpHi, hqHi, hrHi, hsHi⟩ := hEarly
      let U := ({p, q, r, s, t, u, v} : Finset ℕ)
      have hUP : U ⊆ P := by
        intro x hx
        simp only [U, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hpP
        · exact hqP
        · exact hrP
        · exact hsP
        · exact htP
        · exact huP
        · exact hvP
      obtain ⟨hFree, hNoEleven, _⟩ := free_data b hb
      have hUnique := (facts hP (supported_eleven (e := e)) E).2.2.1
      have hDisjoint (d : ℕ) (hd : d ∈ free b) :
          ∀ x ∈ U, ∀ y ∈ U, d ∣ x + 1 → d ∣ y + 1 → x = y := by
        obtain ⟨hdPrime, hd2⟩ := hP d (hCoreP (hFree hd))
        have hd11 : d ≠ 11 := fun eq => hNoEleven (eq ▸ hd)
        intro x hx y hy hxDiv hyDiv
        exact hUnique d hdPrime hd2 (by simpa using hd11) x (hUP hx) y (hUP hy) hxDiv hyDiv
      have hRaw6 : (∏ x ∈ C, W x) * W p * W q * W r * W s * W t * W u < 2 := by
        rw [← hProd6]
        exact core_prod_lt_two hP E hD6P
      have hCases := seven_prefix_gap hb hPair hrList hsList htList huList hvList hsFloor hqr hrs hst htu huv
        hpHi hqHi hrHi hsHi htHi huSmall hvSmall hRaw6 hDisjoint hvEligible
      rw [← hProd7, ← hSeedProd] at hCases
      exact hCases.resolve_left (not_le_of_gt (core_prod_lt_two hP E hD7P))

/-- Bound the eighth exterior minimum and the support of its successor using
a supplied estimate for the roots supported by 2 and 11. -/
theorem far_eighth_minimum_of_pure_bound {n b L : ℕ} {A : ℚ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n)
    (hL : 3 ≤ L) (hANonneg : 0 ≤ A)
    (hPure : ∀ R : Finset ℕ, (∀ x ∈ R, x.Prime ∧ L ≤ x) →
      (∀ x ∈ R, ∃ a j : ℕ, x + 1 = 2 ^ a * 11 ^ j) → (∏ x ∈ R, B x) ≤ A)
    (hCap : (2 - 1 / (10 : ℚ) ^ 26) * (B L ^ 24 * A) < 2) :
    let C := coreWith2179742219647188991 b
    let P := (n.primeFactors.erase 2).filter (fun x => ¬ x ∈ ({11} : Finset ℕ))
    ∃ p ∈ P \ C, ∃ q ∈ P \ insert p C, ∃ r ∈ P \ insert q (insert p C),
      ∃ s ∈ P \ insert r (insert q (insert p C)), ∃ t ∈ P \ insert s (insert r (insert q (insert p C))),
      ∃ u ∈ P \ insert t (insert s (insert r (insert q (insert p C)))),
      ∃ v ∈ P \ insert u (insert t (insert s (insert r (insert q (insert p C))))),
      ∃ w ∈ P \ insert v (insert u (insert t (insert s (insert r (insert q (insert p C)))))),
      (p, q) ∈ weightedSecondPairs b ∧ r ∈ secondCandidates b ∧ s ∈ shortFourthCandidates b ∧
      t ∈ fifthCandidates b ∧ u ∈ sixthCandidates b ∧ v ∈ seventhCandidates b ∧
      fifthCoreFloor b ≤ s ∧ sixthCoreFloor b ≤ t ∧ seventhCoreFloor b ≤ u ∧
      p < q ∧ q < r ∧ r < s ∧ s < t ∧ t < u ∧ u < v ∧ v < w ∧ u < (10 : ℕ) ^ 26 ∧ v < 1200000000000000000000000000 ∧
      w < L ∧
      (∀ x ∈ P \ C, p ≤ x) ∧ (∀ x ∈ P \ insert p C, q ≤ x) ∧
      (∀ x ∈ P \ insert q (insert p C), r ≤ x) ∧
      (∀ x ∈ P \ insert r (insert q (insert p C)), s ≤ x) ∧
      (∀ x ∈ P \ insert s (insert r (insert q (insert p C))), t ≤ x) ∧
      (∀ x ∈ P \ insert t (insert s (insert r (insert q (insert p C)))), u ≤ x) ∧
      (∀ x ∈ P \ insert u (insert t (insert s (insert r (insert q (insert p C))))), v ≤ x) ∧
      (∀ x ∈ P \ insert v (insert u (insert t (insert s (insert r (insert q (insert p C)))))), w ≤ x) ∧
      (∀ x ∈ ({p, q, r, s} : Finset ℕ),
        ∀ v : ℕ, v.Prime → v ≠ 2 → v ≠ 11 → v ∣ x + 1 → v ∈ C) ∧
      (∀ v ∈ ({p, q, r, s} : Finset ℕ), v ∣ t + 1 → (v, t) ∈ fifthSourcePairs b) ∧
      (∀ v : ℕ, v.Prime → v ≠ 2 → v ≠ 11 → v ∣ u + 1 →
        v ∈ insert t (insert s (insert r (insert q (insert p C))))) ∧
      (∀ v ∈ ({p, q, r, s, t} : Finset ℕ), v ∣ u + 1 →
        (v, u) ∈ sixthSourcePairs b ∧
          ∃ a j : ℕ, 1 ≤ a ∧ a ≤ 20 ∧ j ≤ 5 ∧ u + 1 = 2 ^ a * 11 ^ j * v) ∧
      (∀ v ∈ ({p, q, r, s, t} : Finset ℕ), ∀ w ∈ ({p, q, r, s, t} : Finset ℕ),
        v ∣ u + 1 → w ∣ u + 1 → v = w) ∧
      ((∀ v ∈ ({p, q, r, s, t} : Finset ℕ), ¬ v ∣ u + 1) →
        ∀ v : ℕ, v.Prime → v ≠ 2 → v ≠ 11 → v ∣ u + 1 → v ∈ C) ∧
      ((∀ v ∈ ({p, q, r, s, t} : Finset ℕ), ¬ v ∣ u + 1) → u ∈ sixthCoreCandidates b) ∧
      (∀ d : ℕ, d.Prime → d ≠ 2 → d ≠ 11 → d ∣ v + 1 →
        d ∈ insert u (insert t (insert s (insert r (insert q (insert p C)))))) ∧
      (∀ d ∈ ({p, q, r, s, t, u} : Finset ℕ), d ∣ v + 1 →
        (d, v) ∈ seventhSourcePairs b ∧
          ∃ a j : ℕ, 1 ≤ a ∧ a ≤ 24 ∧ j ≤ 6 ∧ v + 1 = 2 ^ a * 11 ^ j * d) ∧
      (∀ d ∈ ({p, q, r, s, t, u} : Finset ℕ), ∀ e ∈ ({p, q, r, s, t, u} : Finset ℕ),
        d ∣ v + 1 → e ∣ v + 1 → d = e) ∧
      ((∀ d ∈ ({p, q, r, s, t, u} : Finset ℕ), ¬ d ∣ v + 1) →
        ∀ d : ℕ, d.Prime → d ≠ 2 → d ≠ 11 → d ∣ v + 1 → d ∈ C) ∧
      ((∀ d ∈ ({p, q, r, s, t, u} : Finset ℕ), ¬ d ∣ v + 1) → v ∈ seventhCoreCandidates b) ∧
      (∀ d : ℕ, d.Prime → d ≠ 2 → d ≠ 11 → d ∣ w + 1 →
        d ∈ insert v (insert u (insert t (insert s (insert r (insert q (insert p C))))))) := by
  let C := coreWith2179742219647188991 b
  obtain ⟨p, hp, q, hq, r, hr, s, hs, t, ht, u, hu, v, hv, hPair, hrList, hsList, htList, huList, hvList,
    hsFloor, htFloor, huFloor, hpq, hqr, hrs, hst, htu, huv, huHi, hvHi, hFirst, hSecond, hThird,
    hFourth, hFifth, hSixth, hSeventh, hSupport, htSource, huSupport, huSource, huUnique, huCore,
    huCoreList, hvSupport, hvSource, hvUnique, hvCore, hvCoreList⟩ :=
    far_seventh_candidate_cases h hS hm4 he4 hb hCore hAbsent
  obtain ⟨hP, E, hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  have hpP := (Finset.mem_sdiff.mp hp).1
  have hqP := (Finset.mem_sdiff.mp hq).1
  have hrP := (Finset.mem_sdiff.mp hr).1
  have hsP := (Finset.mem_sdiff.mp hs).1
  have htP := (Finset.mem_sdiff.mp ht).1
  have huP := (Finset.mem_sdiff.mp hu).1
  have hvP := (Finset.mem_sdiff.mp hv).1
  let D7 := insert v (insert u (insert t (insert s (insert r (insert q (insert p C))))))
  have hvEligible : v ∈ seventhCoreCandidates b ∨
      ∃ d ∈ ({p, q, r, s, t, u} : Finset ℕ), (d, v) ∈ seventhSourcePairs b := by
    by_cases hSup : ∃ d ∈ ({p, q, r, s, t, u} : Finset ℕ), d ∣ v + 1
    · obtain ⟨d, hd, hDiv⟩ := hSup
      exact Or.inr ⟨d, hd, (hvSource d hd hDiv).1⟩
    · exact Or.inl (hvCoreList fun d hd hDiv => hSup ⟨d, hd, hDiv⟩)
  have hGap7 : seedRatio 382 78 * (∏ x ∈ D7, W x) ≤ 2 - 1 / (10 : ℚ) ^ 26 :=
    seven_prefix_weighted_gap hP E hb hCoreP hp hq hr hs ht hu hv hPair hrList hsList htList huList hvList
      hsFloor hpq hqr hrs hst htu huv hvEligible
  have hTailNonneg : 0 ≤ B L ^ 24 * A :=
    mul_nonneg (pow_nonneg (B_nonneg ((by decide : 1 ≤ 3).trans hL)) _) hANonneg
  have hAugmentedCap : seedRatio 382 78 * (∏ x ∈ D7, W x) * (B L ^ 24 * A) < 2 :=
    (mul_le_mul_of_nonneg_right hGap7 hTailNonneg).trans_lt hCap
  have hCard : (availableCoreFactors C).card + 7 ≤ 24 := by
    change (availableCoreFactors (coreWith2179742219647188991 b)).card + 7 ≤ 24
    rw [available_count b hb]
  obtain ⟨hm, he⟩ := seed_exponents_ge hP E hm4 he4 hb hCoreP
  obtain ⟨w, hw, hwHi, hEighth, hwSupport⟩ :=
    least_exterior_after_seven_insert_lt_of_pure_cap hP E hCoreP hpP hqP hrP hsP htP huP hvP hm he hCard
      hL hPure hAugmentedCap
  have hvw : v < w := by
    obtain ⟨hwP, hwOut⟩ := Finset.mem_sdiff.mp hw
    refine lt_of_le_of_ne (hSeventh w (Finset.mem_sdiff.mpr ⟨hwP, ?_⟩)) ?_
    · intro hMem
      exact hwOut (Finset.mem_insert_of_mem hMem)
    · intro hEq
      exact hwOut (Finset.mem_insert.mpr (Or.inl hEq.symm))
  exact ⟨p, hp, q, hq, r, hr, s, hs, t, ht, u, hu, v, hv, w, hw, hPair, hrList, hsList, htList, huList,
    hvList, hsFloor, htFloor, huFloor, hpq, hqr, hrs, hst, htu, huv, hvw, huHi, hvHi, hwHi, hFirst,
    hSecond, hThird, hFourth, hFifth, hSixth, hSeventh, hEighth, hSupport, htSource, huSupport, huSource,
    huUnique, huCore, huCoreList, hvSupport, hvSource, hvUnique, hvCore, hvCoreList, hwSupport⟩

/-- The eighth exterior minimum is bounded in both far profiles, and its
odd successor factors other than 11 belong to the first seven or the core. -/
theorem far_eighth_minimum {n b : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let C := coreWith2179742219647188991 b
    let P := (n.primeFactors.erase 2).filter (fun x => ¬ x ∈ ({11} : Finset ℕ))
    ∃ p ∈ P \ C, ∃ q ∈ P \ insert p C, ∃ r ∈ P \ insert q (insert p C),
      ∃ s ∈ P \ insert r (insert q (insert p C)), ∃ t ∈ P \ insert s (insert r (insert q (insert p C))),
      ∃ u ∈ P \ insert t (insert s (insert r (insert q (insert p C)))),
      ∃ v ∈ P \ insert u (insert t (insert s (insert r (insert q (insert p C))))),
      ∃ w ∈ P \ insert v (insert u (insert t (insert s (insert r (insert q (insert p C)))))),
      (p, q) ∈ weightedSecondPairs b ∧ r ∈ secondCandidates b ∧ s ∈ shortFourthCandidates b ∧
      t ∈ fifthCandidates b ∧ u ∈ sixthCandidates b ∧ v ∈ seventhCandidates b ∧
      fifthCoreFloor b ≤ s ∧ sixthCoreFloor b ≤ t ∧ seventhCoreFloor b ≤ u ∧
      p < q ∧ q < r ∧ r < s ∧ s < t ∧ t < u ∧ u < v ∧ v < w ∧ u < (10 : ℕ) ^ 26 ∧ v < 1200000000000000000000000000 ∧
      w < 60000000000000000000000000000 ∧
      (∀ x ∈ P \ C, p ≤ x) ∧ (∀ x ∈ P \ insert p C, q ≤ x) ∧
      (∀ x ∈ P \ insert q (insert p C), r ≤ x) ∧
      (∀ x ∈ P \ insert r (insert q (insert p C)), s ≤ x) ∧
      (∀ x ∈ P \ insert s (insert r (insert q (insert p C))), t ≤ x) ∧
      (∀ x ∈ P \ insert t (insert s (insert r (insert q (insert p C)))), u ≤ x) ∧
      (∀ x ∈ P \ insert u (insert t (insert s (insert r (insert q (insert p C))))), v ≤ x) ∧
      (∀ x ∈ P \ insert v (insert u (insert t (insert s (insert r (insert q (insert p C)))))), w ≤ x) ∧
      (∀ x ∈ ({p, q, r, s} : Finset ℕ),
        ∀ v : ℕ, v.Prime → v ≠ 2 → v ≠ 11 → v ∣ x + 1 → v ∈ C) ∧
      (∀ v ∈ ({p, q, r, s} : Finset ℕ), v ∣ t + 1 → (v, t) ∈ fifthSourcePairs b) ∧
      (∀ v : ℕ, v.Prime → v ≠ 2 → v ≠ 11 → v ∣ u + 1 →
        v ∈ insert t (insert s (insert r (insert q (insert p C))))) ∧
      (∀ v ∈ ({p, q, r, s, t} : Finset ℕ), v ∣ u + 1 →
        (v, u) ∈ sixthSourcePairs b ∧
          ∃ a j : ℕ, 1 ≤ a ∧ a ≤ 20 ∧ j ≤ 5 ∧ u + 1 = 2 ^ a * 11 ^ j * v) ∧
      (∀ v ∈ ({p, q, r, s, t} : Finset ℕ), ∀ w ∈ ({p, q, r, s, t} : Finset ℕ),
        v ∣ u + 1 → w ∣ u + 1 → v = w) ∧
      ((∀ v ∈ ({p, q, r, s, t} : Finset ℕ), ¬ v ∣ u + 1) →
        ∀ v : ℕ, v.Prime → v ≠ 2 → v ≠ 11 → v ∣ u + 1 → v ∈ C) ∧
      ((∀ v ∈ ({p, q, r, s, t} : Finset ℕ), ¬ v ∣ u + 1) → u ∈ sixthCoreCandidates b) ∧
      (∀ d : ℕ, d.Prime → d ≠ 2 → d ≠ 11 → d ∣ v + 1 →
        d ∈ insert u (insert t (insert s (insert r (insert q (insert p C)))))) ∧
      (∀ d ∈ ({p, q, r, s, t, u} : Finset ℕ), d ∣ v + 1 →
        (d, v) ∈ seventhSourcePairs b ∧
          ∃ a j : ℕ, 1 ≤ a ∧ a ≤ 24 ∧ j ≤ 6 ∧ v + 1 = 2 ^ a * 11 ^ j * d) ∧
      (∀ d ∈ ({p, q, r, s, t, u} : Finset ℕ), ∀ e ∈ ({p, q, r, s, t, u} : Finset ℕ),
        d ∣ v + 1 → e ∣ v + 1 → d = e) ∧
      ((∀ d ∈ ({p, q, r, s, t, u} : Finset ℕ), ¬ d ∣ v + 1) →
        ∀ d : ℕ, d.Prime → d ≠ 2 → d ≠ 11 → d ∣ v + 1 → d ∈ C) ∧
      ((∀ d ∈ ({p, q, r, s, t, u} : Finset ℕ), ¬ d ∣ v + 1) → v ∈ seventhCoreCandidates b) ∧
      (∀ d : ℕ, d.Prime → d ≠ 2 → d ≠ 11 → d ∣ w + 1 →
        d ∈ insert v (insert u (insert t (insert s (insert r (insert q (insert p C))))))) := by
  let L : ℕ := 60000000000000000000000000000
  have hL : 3 ≤ L := by decide
  exact far_eighth_minimum_of_pure_bound (L := L) (A := 1 / (1 - tailDelta L 30))
    h hS hm4 he4 hb hCore hAbsent hL
    (div_nonneg zero_le_one (sub_nonneg.mpr tailDelta_6e28_lt_one.le))
    (fun R hR hShape => pure_successor_prod_le hL (fun x hx => (hR x hx).2) hShape tailDelta_6e28_lt_one)
    seventh_prefix_gap_tail_cap

end OMA.Erdos1052Z11EighthExteriorAfterCore45
