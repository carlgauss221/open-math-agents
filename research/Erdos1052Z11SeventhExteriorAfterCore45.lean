import Erdos1052Z11SixthExteriorCandidateCases
import Erdos1052Z11EightExteriorSixGapSieve
import Erdos1052Z11SixthPrefixGapLarge
import Erdos1052Z11SixthGapTail
import Erdos1052Z11ExteriorCapAfterSixInserts
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SeventhExteriorAfterCore45

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11SecondCoreSieve (secondCandidates)
open OMA.Erdos1052Z11WeightedSecondExteriorAfterCore45 (weightedSecondPairs)
open OMA.Erdos1052Z11ShortFourthExterior (shortFourthCandidates)
open OMA.Erdos1052Z11FifthSourceSieve (fifthSourcePairs)
open OMA.Erdos1052Z11FifthCoreSieve (fifthCoreFloor)
open OMA.Erdos1052Z11FifthExteriorCandidateCases (fifthCandidates)
open OMA.Erdos1052Z11FifthExteriorAfterCore45 (four_prefix_weighted_gap)
open OMA.Erdos1052Z11SixthExteriorAfterCore45 (five_prefix_weighted_gap)
open OMA.Erdos1052Z11SixthCoreSieve (sixthCoreFloor sixthCoreCandidates)
open OMA.Erdos1052Z11SixthSourceSieve (sixthSourcePairs)
open OMA.Erdos1052Z11SixthExteriorCandidateCases (sixthCandidates far_sixth_candidate_cases)
open OMA.Erdos1052Z11EightExteriorBinaryData (eightFifthCandidates eightSixthCandidates)
open OMA.Erdos1052Z11EightExteriorSixGapSieve (six_prefix_gap)
open OMA.Erdos1052Z11SixthPrefixGapLarge (six_prefix_gap_of_large)
open OMA.Erdos1052Z11SixthGapTail (sixth_prefix_gap_tail_cap tailDelta_6e27_lt_one)
open OMA.Erdos1052Z11ExteriorCapAfterSixInserts (least_exterior_after_six_insert_lt_of_pure_cap)
open OMA.Erdos1052Z11ExteriorCore45Certificates (available_count seed_exponents_ge)
open OMA.Erdos1052Z11ExteriorPaths (availableCoreFactors)
open OMA.Erdos1052Z11ExteriorSeedBounds (seedRatio seedRatio_nonneg)
open OMA.Erdos1052Z11PureSuccessorTail (tailDelta pure_successor_prod_le)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts B_nonneg)
open private W B weight_one from Erdos1052Z11Without240283
open private free free_data from Erdos1052Z11Core45FarSieveData
open private supported_eleven from Erdos1052Z11UniqueSource862117
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private core_prod_lt_two from Erdos1052Z11FifthExteriorAfterCore45

set_option maxRecDepth 19000
set_option maxHeartbeats 8500000
set_option exponentiation.threshold 512

/-- The first six exterior primes leave a uniform gap below abundance two. -/
theorem six_prefix_weighted_gap {m e b p q r s t u : ℕ} {P : Finset ℕ}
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
    (hPair : (p, q) ∈ weightedSecondPairs b) (hrList : r ∈ secondCandidates b)
    (hsList : s ∈ shortFourthCandidates b) (htList : t ∈ fifthCandidates b) (huList : u ∈ sixthCandidates b)
    (hsFloor : fifthCoreFloor b ≤ s)
    (hpq : p < q) (hqr : q < r) (hrs : r < s) (hst : s < t) (htu : t < u) :
    seedRatio 382 78 *
      (∏ x ∈ insert u
        (insert t (insert s (insert r (insert q (insert p (coreWith2179742219647188991 b)))))), W x)
      ≤ 2 - 9 / (10 : ℚ) ^ 26 := by
  let C := coreWith2179742219647188991 b
  obtain ⟨hpP, hpOut⟩ := Finset.mem_sdiff.mp hp
  obtain ⟨hqP, hqOut⟩ := Finset.mem_sdiff.mp hq
  obtain ⟨hrP, hrOut⟩ := Finset.mem_sdiff.mp hr
  obtain ⟨hsP, hsOut⟩ := Finset.mem_sdiff.mp hs
  obtain ⟨htP, htOut⟩ := Finset.mem_sdiff.mp ht
  obtain ⟨huP, huOut⟩ := Finset.mem_sdiff.mp hu
  let D4 := insert s (insert r (insert q (insert p C)))
  let D5 := insert t D4
  let D6 := insert u D5
  have hD4P : D4 ⊆ P :=
    Finset.insert_subset hsP (Finset.insert_subset hrP (Finset.insert_subset hqP (Finset.insert_subset hpP hCoreP)))
  have hD5P : D5 ⊆ P := Finset.insert_subset htP hD4P
  have hD6P : D6 ⊆ P := Finset.insert_subset huP hD5P
  change seedRatio 382 78 * (∏ x ∈ D6, W x) ≤ 2 - 9 / (10 : ℚ) ^ 26
  by_cases hLarge : 67000000000000000000000 ≤ t ∨ 1100000000000000000000000 ≤ u
  · have hGap4 : seedRatio 382 78 * (∏ x ∈ D4, W x) ≤ 2 - 12 / (10 : ℚ) ^ 23 :=
      four_prefix_weighted_gap hP E hb hCoreP hp hq hr hs hPair hrList hsList hpq hqr hrs
    have hGap5 : seedRatio 382 78 * (∏ x ∈ D5, W x) ≤ 2 - 6 / (10 : ℚ) ^ 24 :=
      five_prefix_weighted_gap hP E hb hCoreP hp hq hr hs ht hPair hrList hsList htList hsFloor hpq hqr hrs hst
    have hSeed5 : seedRatio 382 78 * (∏ x ∈ D5, W x) =
        seedRatio 382 78 * (∏ x ∈ D4, W x) * W t := by
      change seedRatio 382 78 * (∏ x ∈ insert t D4, W x) = _
      rw [Finset.prod_insert (show t ∉ D4 from htOut)]
      ring
    rw [hSeed5] at hGap5
    have hSeed6 : seedRatio 382 78 * (∏ x ∈ D6, W x) =
        seedRatio 382 78 * (∏ x ∈ D4, W x) * W t * W u := by
      change seedRatio 382 78 * (∏ x ∈ insert u D5, W x) = _
      rw [Finset.prod_insert (show u ∉ D5 from huOut), ← hSeed5]
      ring
    have hA : 0 ≤ seedRatio 382 78 * (∏ x ∈ D4, W x) :=
      mul_nonneg (seedRatio_nonneg _ _) (Finset.prod_nonneg fun x _ => zero_le_one.trans (weight_one x))
    rw [hSeed6]
    exact six_prefix_gap_of_large hA hGap4 hGap5 htu.le hLarge
  · have htShort : t ∈ eightFifthCandidates b :=
      Finset.mem_filter.mpr ⟨htList, Nat.lt_of_not_ge (fun ht => hLarge (Or.inl ht))⟩
    have huShort : u ∈ eightSixthCandidates b :=
      Finset.mem_filter.mpr ⟨huList, Nat.lt_of_not_ge (fun hu => hLarge (Or.inr hu))⟩
    let U := ({p, q, r, s, t, u} : Finset ℕ)
    have hUP : U ⊆ P := by
      intro x hx
      simp only [U, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hpP
      · exact hqP
      · exact hrP
      · exact hsP
      · exact htP
      · exact huP
    obtain ⟨hFree, hNoEleven, _⟩ := free_data b hb
    have hUnique := (facts hP (supported_eleven (e := e)) E).2.2.1
    have hDisjoint (d : ℕ) (hd : d ∈ free b) :
        ∀ x ∈ U, ∀ y ∈ U, d ∣ x + 1 → d ∣ y + 1 → x = y := by
      obtain ⟨hdPrime, hd2⟩ := hP d (hCoreP (hFree hd))
      have hd11 : d ≠ 11 := fun eq => hNoEleven (eq ▸ hd)
      intro x hx y hy hxDiv hyDiv
      exact hUnique d hdPrime hd2 (by simpa using hd11) x (hUP hx) y (hUP hy) hxDiv hyDiv
    have hProd6 : (∏ x ∈ D6, W x) = (∏ x ∈ C, W x) * W p * W q * W r * W s * W t * W u := by
      dsimp only [D6, D5, D4]
      rw [Finset.prod_insert huOut, Finset.prod_insert htOut, Finset.prod_insert hsOut,
        Finset.prod_insert hrOut, Finset.prod_insert hqOut, Finset.prod_insert hpOut]
      ring
    have hSeedProd : seedRatio 382 78 * (∏ x ∈ D6, W x) =
        seedRatio 382 78 * (∏ x ∈ C, W x) * W p * W q * W r * W s * W t * W u := by
      rw [hProd6]
      ring
    have hCases := six_prefix_gap hb hPair hrList hsList htShort huShort hsFloor hqr hrs hst htu hDisjoint
    rw [← hProd6, ← hSeedProd] at hCases
    exact hCases.resolve_left (not_le_of_gt (core_prod_lt_two hP E hD6P))

/-- Bound the seventh exterior minimum and the support of its successor using
a supplied estimate for the roots supported by 2 and 11. -/
theorem far_seventh_minimum_of_pure_bound {n b L : ℕ} {A : ℚ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n)
    (hL : 3 ≤ L) (hANonneg : 0 ≤ A)
    (hPure : ∀ R : Finset ℕ, (∀ x ∈ R, x.Prime ∧ L ≤ x) →
      (∀ x ∈ R, ∃ a j : ℕ, x + 1 = 2 ^ a * 11 ^ j) → (∏ x ∈ R, B x) ≤ A)
    (hCap : (2 - 9 / (10 : ℚ) ^ 26) * (B L ^ 23 * A) < 2) :
    let C := coreWith2179742219647188991 b
    let P := (n.primeFactors.erase 2).filter (fun x => ¬ x ∈ ({11} : Finset ℕ))
    ∃ p ∈ P \ C, ∃ q ∈ P \ insert p C, ∃ r ∈ P \ insert q (insert p C),
      ∃ s ∈ P \ insert r (insert q (insert p C)), ∃ t ∈ P \ insert s (insert r (insert q (insert p C))),
      ∃ u ∈ P \ insert t (insert s (insert r (insert q (insert p C)))),
      ∃ v ∈ P \ insert u (insert t (insert s (insert r (insert q (insert p C))))),
      (p, q) ∈ weightedSecondPairs b ∧ r ∈ secondCandidates b ∧ s ∈ shortFourthCandidates b ∧
      t ∈ fifthCandidates b ∧ u ∈ sixthCandidates b ∧ fifthCoreFloor b ≤ s ∧ sixthCoreFloor b ≤ t ∧
      p < q ∧ q < r ∧ r < s ∧ s < t ∧ t < u ∧ u < v ∧ u < (10 : ℕ) ^ 26 ∧ v < L ∧
      (∀ x ∈ P \ C, p ≤ x) ∧ (∀ x ∈ P \ insert p C, q ≤ x) ∧
      (∀ x ∈ P \ insert q (insert p C), r ≤ x) ∧
      (∀ x ∈ P \ insert r (insert q (insert p C)), s ≤ x) ∧
      (∀ x ∈ P \ insert s (insert r (insert q (insert p C))), t ≤ x) ∧
      (∀ x ∈ P \ insert t (insert s (insert r (insert q (insert p C)))), u ≤ x) ∧
      (∀ x ∈ P \ insert u (insert t (insert s (insert r (insert q (insert p C))))), v ≤ x) ∧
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
        d ∈ insert u (insert t (insert s (insert r (insert q (insert p C)))))) := by
  let C := coreWith2179742219647188991 b
  obtain ⟨p, hp, q, hq, r, hr, s, hs, t, ht, u, hu, hPair, hrList, hsList, htList, huList,
    hsFloor, htFloor, hpq, hqr, hrs, hst, htu, huHi, hFirst, hSecond, hThird, hFourth, hFifth,
    hSixth, hSupport, htSource, huSupport, huSource, huUnique, huCore, huCoreList⟩ :=
    far_sixth_candidate_cases h hS hm4 he4 hb hCore hAbsent
  obtain ⟨hP, E, hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  have hpP := (Finset.mem_sdiff.mp hp).1
  have hqP := (Finset.mem_sdiff.mp hq).1
  have hrP := (Finset.mem_sdiff.mp hr).1
  have hsP := (Finset.mem_sdiff.mp hs).1
  have htP := (Finset.mem_sdiff.mp ht).1
  have huP := (Finset.mem_sdiff.mp hu).1
  let D6 := insert u (insert t (insert s (insert r (insert q (insert p C)))))
  have hGap6 : seedRatio 382 78 * (∏ x ∈ D6, W x) ≤ 2 - 9 / (10 : ℚ) ^ 26 :=
    six_prefix_weighted_gap hP E hb hCoreP hp hq hr hs ht hu
      hPair hrList hsList htList huList hsFloor hpq hqr hrs hst htu
  have hTailNonneg : 0 ≤ B L ^ 23 * A :=
    mul_nonneg (pow_nonneg (B_nonneg ((by decide : 1 ≤ 3).trans hL)) _) hANonneg
  have hAugmentedCap : seedRatio 382 78 * (∏ x ∈ D6, W x) * (B L ^ 23 * A) < 2 :=
    (mul_le_mul_of_nonneg_right hGap6 hTailNonneg).trans_lt hCap
  have hCard : (availableCoreFactors C).card + 6 ≤ 23 := by
    change (availableCoreFactors (coreWith2179742219647188991 b)).card + 6 ≤ 23
    rw [available_count b hb]
  obtain ⟨hm, he⟩ := seed_exponents_ge hP E hm4 he4 hb hCoreP
  obtain ⟨v, hv, hvHi, hSeventh, hvSupport⟩ :=
    least_exterior_after_six_insert_lt_of_pure_cap hP E hCoreP hpP hqP hrP hsP htP huP hm he hCard
      hL hPure hAugmentedCap
  have huv : u < v := by
    obtain ⟨hvP, hvOut⟩ := Finset.mem_sdiff.mp hv
    refine lt_of_le_of_ne (hSixth v (Finset.mem_sdiff.mpr ⟨hvP, ?_⟩)) ?_
    · intro hMem
      exact hvOut (Finset.mem_insert_of_mem hMem)
    · intro hEq
      exact hvOut (Finset.mem_insert.mpr (Or.inl hEq.symm))
  exact ⟨p, hp, q, hq, r, hr, s, hs, t, ht, u, hu, v, hv, hPair, hrList, hsList, htList, huList,
    hsFloor, htFloor, hpq, hqr, hrs, hst, htu, huv, huHi, hvHi, hFirst, hSecond, hThird, hFourth,
    hFifth, hSixth, hSeventh, hSupport, htSource, huSupport, huSource, huUnique, huCore, huCoreList,
    hvSupport⟩

/-- In both far profiles the seventh exterior prime lies below the stated bound.
The factors of its successor away from 2 and 11 occur earlier in the support. -/
theorem far_seventh_minimum {n b : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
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
      (p, q) ∈ weightedSecondPairs b ∧ r ∈ secondCandidates b ∧ s ∈ shortFourthCandidates b ∧
      t ∈ fifthCandidates b ∧ u ∈ sixthCandidates b ∧ fifthCoreFloor b ≤ s ∧ sixthCoreFloor b ≤ t ∧
      p < q ∧ q < r ∧ r < s ∧ s < t ∧ t < u ∧ u < v ∧ u < (10 : ℕ) ^ 26 ∧ v < 6000000000000000000000000000 ∧
      (∀ x ∈ P \ C, p ≤ x) ∧ (∀ x ∈ P \ insert p C, q ≤ x) ∧
      (∀ x ∈ P \ insert q (insert p C), r ≤ x) ∧
      (∀ x ∈ P \ insert r (insert q (insert p C)), s ≤ x) ∧
      (∀ x ∈ P \ insert s (insert r (insert q (insert p C))), t ≤ x) ∧
      (∀ x ∈ P \ insert t (insert s (insert r (insert q (insert p C)))), u ≤ x) ∧
      (∀ x ∈ P \ insert u (insert t (insert s (insert r (insert q (insert p C))))), v ≤ x) ∧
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
        d ∈ insert u (insert t (insert s (insert r (insert q (insert p C)))))) := by
  let L : ℕ := 6000000000000000000000000000
  have hL : 3 ≤ L := by decide
  exact far_seventh_minimum_of_pure_bound (L := L) (A := 1 / (1 - tailDelta L 27))
    h hS hm4 he4 hb hCore hAbsent hL
    (div_nonneg zero_le_one (sub_nonneg.mpr tailDelta_6e27_lt_one.le))
    (fun R hR hShape => pure_successor_prod_le hL (fun x hx => (hR x hx).2) hShape tailDelta_6e27_lt_one)
    sixth_prefix_gap_tail_cap

end OMA.Erdos1052Z11SeventhExteriorAfterCore45
