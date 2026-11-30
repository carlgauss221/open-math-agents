import Erdos1052Z11EighthSupplyingCases
import Erdos1052Z11EightPrefixGapBands
import Erdos1052Z11EightPrefixGapSieve
import Erdos1052Z11ExteriorCapAfterEightInserts
import Erdos1052Z11TenEighthCandidates
import Erdos1052Z11TenPrefixProducts
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NinthExteriorAfterCore45

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11SecondCoreSieve (secondCandidates)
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
open OMA.Erdos1052Z11SeventhExteriorCandidateCases (seventhCandidates)
open OMA.Erdos1052Z11EighthSourceSieve (eighthSourcePairs)
open OMA.Erdos1052Z11EighthSupplyingCases (far_eighth_supplying_cases)
open OMA.Erdos1052Z11TenEighthCandidates (tenEighthCandidates ten_eighth_candidates_of_support)
open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts extendProducts)
open OMA.Erdos1052Z11FifthExteriorAfterCore45 (four_prefix_weighted_gap)
open OMA.Erdos1052Z11SixthExteriorAfterCore45 (five_prefix_weighted_gap)
open OMA.Erdos1052Z11SeventhExteriorAfterCore45 (six_prefix_weighted_gap)
open OMA.Erdos1052Z11EighthExteriorAfterCore45 (seven_prefix_weighted_gap)
open OMA.Erdos1052Z11EightPrefixGapBands
  (eight_prefix_gap_of_late tailDelta_1e30_lt_one eighth_prefix_gap_tail_cap)
open OMA.Erdos1052Z11EightPrefixGapSieve (eight_prefix_gap)
open OMA.Erdos1052Z11ExteriorCapAfterEightInserts (least_exterior_after_eight_insert_lt_of_pure_cap)
open OMA.Erdos1052Z11ExteriorCore45Certificates (available_count seed_exponents_ge)
open OMA.Erdos1052Z11ExteriorPaths (availableCoreFactors)
open OMA.Erdos1052Z11ExteriorSeedBounds (seedRatio)
open OMA.Erdos1052Z11PureSuccessorTail (tailDelta pure_successor_prod_le)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts B_nonneg)
open private W B from Erdos1052Z11Without240283
open private free free_data from Erdos1052Z11Core45FarSieveData
open private supported_eleven from Erdos1052Z11UniqueSource862117
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private core_prod_lt_two from Erdos1052Z11FifthExteriorAfterCore45
open private coreWeight core_weight_eq from Erdos1052Z11FourthPrefixGapSieve
open private weight_ratio from Erdos1052Z11FifthPrefixGapSieve

set_option maxRecDepth 24000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 512

/-- The product through the first eight exterior primes stays below two by the given gap. -/
theorem eight_prefix_weighted_gap {m e b p q r s t u v w : ℕ} {P : Finset ℕ}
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
    (hw : w ∈ P \ insert v (insert u (insert t (insert s (insert r (insert q (insert p (coreWith2179742219647188991 b))))))))
    (hPair : (p, q) ∈ weightedSecondPairs b) (hrList : r ∈ secondCandidates b)
    (hsList : s ∈ shortFourthCandidates b) (htList : t ∈ fifthCandidates b) (huList : u ∈ sixthCandidates b)
    (hvList : v ∈ seventhCandidates b) (hsFloor : fifthCoreFloor b ≤ s)
    (hpq : p < q) (hqr : q < r) (hrs : r < s) (hst : s < t) (htu : t < u) (huv : u < v) (hvw : v < w)
    (huEligible : u ∈ sixthCoreCandidates b ∨
      ∃ d ∈ ({p, q, r, s, t} : Finset ℕ), (d, u) ∈ sixthSourcePairs b)
    (hvEligible : v ∈ seventhCoreCandidates b ∨
      ∃ d ∈ ({p, q, r, s, t, u} : Finset ℕ), (d, v) ∈ seventhSourcePairs b)
    (hwData : w < 220000000000000000000000000 → w ∈ tenEighthCandidates b ∧
      (w ∈ seventhCoreCandidates b ∨ ∃ d ∈ ({p, q, r, s, t, u, v} : Finset ℕ), (d, w) ∈ eighthSourcePairs b)) :
    seedRatio 382 78 * (∏ x ∈ insert w (insert v (insert u (insert t (insert s (insert r (insert q (insert p (coreWith2179742219647188991 b)))))))), W x) ≤ 2 - 6 / (10 : ℚ) ^ 28 := by
  let C := coreWith2179742219647188991 b
  obtain ⟨hpP, hpOut⟩ := Finset.mem_sdiff.mp hp
  obtain ⟨hqP, hqOut⟩ := Finset.mem_sdiff.mp hq
  obtain ⟨hrP, hrOut⟩ := Finset.mem_sdiff.mp hr
  obtain ⟨hsP, hsOut⟩ := Finset.mem_sdiff.mp hs
  obtain ⟨htP, htOut⟩ := Finset.mem_sdiff.mp ht
  obtain ⟨huP, huOut⟩ := Finset.mem_sdiff.mp hu
  obtain ⟨hvP, hvOut⟩ := Finset.mem_sdiff.mp hv
  obtain ⟨hwP, hwOut⟩ := Finset.mem_sdiff.mp hw
  let D4 := insert s (insert r (insert q (insert p (C))))
  let D5 := insert t D4
  let D6 := insert u D5
  let D7 := insert v D6
  let D8 := insert w D7
  have hD4P : D4 ⊆ P :=
    Finset.insert_subset hsP (Finset.insert_subset hrP (Finset.insert_subset hqP (Finset.insert_subset hpP hCoreP)))
  have hD8P : D8 ⊆ P := Finset.insert_subset hwP (Finset.insert_subset hvP
    (Finset.insert_subset huP (Finset.insert_subset htP hD4P)))
  change seedRatio 382 78 * (∏ x ∈ D8, W x) ≤ _
  by_cases hLate : 67000000000000000000000 ≤ t ∨ 1100000000000000000000000 ≤ u ∨ 45000000000000000000000000 ≤ v ∨ 220000000000000000000000000 ≤ w
  · have hGap4 := four_prefix_weighted_gap hP E hb hCoreP hp hq hr hs hPair hrList hsList hpq hqr hrs
    have hGap5 := five_prefix_weighted_gap hP E hb hCoreP hp hq hr hs ht hPair hrList hsList htList hsFloor hpq hqr hrs hst
    have hGap6 := six_prefix_weighted_gap hP E hb hCoreP hp hq hr hs ht hu hPair hrList hsList htList huList
      hsFloor hpq hqr hrs hst htu
    have hGap7 := seven_prefix_weighted_gap hP E hb hCoreP hp hq hr hs ht hu hv hPair hrList hsList
      htList huList hvList hsFloor hpq hqr hrs hst htu huv hvEligible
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
    have hSeed8 : seedRatio 382 78 * (∏ x ∈ D8, W x) =
        seedRatio 382 78 * (∏ x ∈ D4, W x) * W t * W u * W v * W w := by
      change seedRatio 382 78 * (∏ x ∈ insert w D7, W x) = _
      rw [Finset.prod_insert (show w ∉ D7 from hwOut), ← hSeed7]
      ring
    rw [hSeed5] at hGap5
    rw [hSeed6] at hGap6
    rw [hSeed7] at hGap7
    rw [hSeed8]
    exact eight_prefix_gap_of_late hGap4 hGap5 hGap6 hGap7 htu.le huv.le hvw.le hLate
  · push Not at hLate
    obtain ⟨htHi, huHi, hvHi, hwHi⟩ := hLate
    obtain ⟨hwList, hwEligible⟩ := hwData hwHi
    let U := ({p, q, r, s, t, u, v, w} : Finset ℕ)
    have hUP : U ⊆ P := by
      intro x hx
      simp only [U, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hpP
      · exact hqP
      · exact hrP
      · exact hsP
      · exact htP
      · exact huP
      · exact hvP
      · exact hwP
    obtain ⟨hFreeCore, hFree11, _⟩ := free_data b hb
    have hUnique := (facts hP (supported_eleven (e := e)) E).2.2.1
    have hDisjoint (d : ℕ) (hd : d ∈ free b) :
        ∀ x ∈ U, ∀ y ∈ U, d ∣ x + 1 → d ∣ y + 1 → x = y := by
      obtain ⟨hdPr, hd2⟩ := hP d (hCoreP (hFreeCore hd))
      have hd11 : d ≠ 11 := fun eq => hFree11 (eq ▸ hd)
      intro x hx y hy hxDiv hyDiv
      exact hUnique d hdPr hd2 (by simpa using hd11) x (hUP hx) y (hUP hy) hxDiv hyDiv
    let R := prefixProducts b [p, q, r, s, t, u, v, w]
    have hRatio : (∏ x ∈ D8, W x) = (R.1 : ℚ) / R.2 := by
      dsimp only [D8, D7, D6, D5, D4]
      rw [Finset.prod_insert hwOut, Finset.prod_insert hvOut, Finset.prod_insert huOut, Finset.prod_insert htOut,
        Finset.prod_insert hsOut, Finset.prod_insert hrOut, Finset.prod_insert hqOut, Finset.prod_insert hpOut,
        ← core_weight_eq hb]
      simp only [R, prefixProducts, List.foldl_cons, List.foldl_nil, extendProducts,
        coreWeight, Nat.cast_mul, div_mul_div_comm,
        weight_ratio (hP p hpP).1.pos, weight_ratio (hP q hqP).1.pos, weight_ratio (hP r hrP).1.pos, weight_ratio (hP s hsP).1.pos,
        weight_ratio (hP t htP).1.pos, weight_ratio (hP u huP).1.pos, weight_ratio (hP v hvP).1.pos, weight_ratio (hP w hwP).1.pos]
      congr 1 <;> ring
    have hRaw8 : (R.1 : ℚ) / R.2 < 2 := hRatio ▸ core_prod_lt_two hP E hD8P
    rw [hRatio]
    exact eight_prefix_gap hb hPair hrList hsList htList huList hvList hwList hsFloor hqr hrs hst htu huv hvw
      htHi huHi hvHi hwHi hDisjoint huEligible hvEligible hwEligible hRaw8

/-- The ninth exterior minimum follows from the weighted tail estimate. -/
theorem far_ninth_minimum_of_pure_bound {n b L : ℕ} {A : ℚ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n)
    (hL : 3 ≤ L) (hANonneg : 0 ≤ A)
    (hPure : ∀ R : Finset ℕ, (∀ x ∈ R, x.Prime ∧ L ≤ x) →
      (∀ x ∈ R, ∃ a j : ℕ, x + 1 = 2 ^ a * 11 ^ j) → (∏ x ∈ R, B x) ≤ A)
    (hCap : (2 - 6 / (10 : ℚ) ^ 28) * (B L ^ 25 * A) < 2) :
    let C := coreWith2179742219647188991 b
    let P := (n.primeFactors.erase 2).filter (fun x => ¬ x ∈ ({11} : Finset ℕ))
    ∃ p ∈ P \ C, ∃ q ∈ P \ insert p C, ∃ r ∈ P \ insert q (insert p C),
      ∃ s ∈ P \ insert r (insert q (insert p C)), ∃ t ∈ P \ insert s (insert r (insert q (insert p C))),
      ∃ u ∈ P \ insert t (insert s (insert r (insert q (insert p C)))),
      ∃ v ∈ P \ insert u (insert t (insert s (insert r (insert q (insert p C))))),
      ∃ w ∈ P \ insert v (insert u (insert t (insert s (insert r (insert q (insert p C)))))),
      ∃ y ∈ P \ insert w (insert v (insert u (insert t (insert s (insert r (insert q (insert p (C)))))))),
      (p, q) ∈ weightedSecondPairs b ∧ r ∈ secondCandidates b ∧ s ∈ shortFourthCandidates b ∧
      t ∈ fifthCandidates b ∧ u ∈ sixthCandidates b ∧ v ∈ seventhCandidates b ∧
      fifthCoreFloor b ≤ s ∧ sixthCoreFloor b ≤ t ∧ seventhCoreFloor b ≤ u ∧
      p < q ∧ q < r ∧ r < s ∧ s < t ∧ t < u ∧ u < v ∧ v < w ∧ w < y ∧ u < (10 : ℕ) ^ 26 ∧ v < 1200000000000000000000000000 ∧
      w < 11000000000000000000000000000 ∧ y < L ∧
      (∀ x ∈ P \ C, p ≤ x) ∧ (∀ x ∈ P \ insert p C, q ≤ x) ∧
      (∀ x ∈ P \ insert q (insert p C), r ≤ x) ∧
      (∀ x ∈ P \ insert r (insert q (insert p C)), s ≤ x) ∧
      (∀ x ∈ P \ insert s (insert r (insert q (insert p C))), t ≤ x) ∧
      (∀ x ∈ P \ insert t (insert s (insert r (insert q (insert p C)))), u ≤ x) ∧
      (∀ x ∈ P \ insert u (insert t (insert s (insert r (insert q (insert p C))))), v ≤ x) ∧
      (∀ x ∈ P \ insert v (insert u (insert t (insert s (insert r (insert q (insert p C)))))), w ≤ x) ∧
      (∀ x ∈ P \ insert w (insert v (insert u (insert t (insert s (insert r (insert q (insert p (C)))))))), y ≤ x) ∧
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
        d ∈ insert v (insert u (insert t (insert s (insert r (insert q (insert p C))))))) ∧
      (∀ d ∈ ({p, q, r, s, t, u, v} : Finset ℕ), d ∣ w + 1 →
        (d, w) ∈ eighthSourcePairs b ∧
          ∃ a j : ℕ, 1 ≤ a ∧ a ≤ 27 ∧ j ≤ 7 ∧ w + 1 = 2 ^ a * 11 ^ j * d) ∧
      (∀ d ∈ ({p, q, r, s, t, u, v} : Finset ℕ), ∀ e ∈ ({p, q, r, s, t, u, v} : Finset ℕ),
        d ∣ w + 1 → e ∣ w + 1 → d = e) ∧
      ((∀ d ∈ ({p, q, r, s, t, u, v} : Finset ℕ), ¬ d ∣ w + 1) →
        ∀ d : ℕ, d.Prime → d ≠ 2 → d ≠ 11 → d ∣ w + 1 → d ∈ C) ∧
      (∀ d : ℕ, d.Prime → d ≠ 2 → d ≠ 11 → d ∣ y + 1 → d ∈ insert w (insert v (insert u (insert t (insert s (insert r (insert q (insert p (C))))))))) := by
  let C := coreWith2179742219647188991 b
  let P := (n.primeFactors.erase 2).filter (fun x => ¬ x ∈ ({11} : Finset ℕ))
  obtain ⟨p, hp, q, hq, r, hr, s, hs, t, ht, u, hu, v, hv, w, hw, hPair, hrList, hsList, htList, huList,
    hvList, hsFloor, htFloor, huFloor, hpq, hqr, hrs, hst, htu, huv, hvw, huHi, hvHi, hwHi, hFirst,
    hSecond, hThird, hFourth, hFifth, hSixth, hSeventh, hEighth, hSupport, htSource, huSupport, huSource,
    huUnique, huCore, huCoreList, hvSupport, hvSource, hvUnique, hvCore, hvCoreList, hwSupport,
    hwSource, hwUnique, hwCore⟩ := far_eighth_supplying_cases h hS hm4 he4 hb hCore hAbsent
  obtain ⟨hP, E, hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  have huEligible : u ∈ sixthCoreCandidates b ∨
      ∃ d ∈ ({p, q, r, s, t} : Finset ℕ), (d, u) ∈ sixthSourcePairs b := by
    by_cases hSup : ∃ d ∈ ({p, q, r, s, t} : Finset ℕ), d ∣ u + 1
    · obtain ⟨d, hd, hDiv⟩ := hSup
      exact Or.inr ⟨d, hd, (huSource d hd hDiv).1⟩
    · exact Or.inl (huCoreList fun d hd hDiv => hSup ⟨d, hd, hDiv⟩)
  have hvEligible : v ∈ seventhCoreCandidates b ∨
      ∃ d ∈ ({p, q, r, s, t, u} : Finset ℕ), (d, v) ∈ seventhSourcePairs b := by
    by_cases hSup : ∃ d ∈ ({p, q, r, s, t, u} : Finset ℕ), d ∣ v + 1
    · obtain ⟨d, hd, hDiv⟩ := hSup
      exact Or.inr ⟨d, hd, (hvSource d hd hDiv).1⟩
    · exact Or.inl (hvCoreList fun d hd hDiv => hSup ⟨d, hd, hDiv⟩)
  obtain ⟨hwP, hwOut⟩ := Finset.mem_sdiff.mp hw
  have hwData (hwCompact : w < 220000000000000000000000000) : w ∈ tenEighthCandidates b ∧
      (w ∈ seventhCoreCandidates b ∨ ∃ d ∈ ({p, q, r, s, t, u, v} : Finset ℕ), (d, w) ∈ eighthSourcePairs b) :=
    ten_eighth_candidates_of_support hP E hm4 he4 hb hCoreP hwP hwOut hvList huFloor huv hvw
      (hwCompact.trans (by decide)) hwCore (fun d hd hDiv => (hwSource d hd hDiv).1)
  have hGap8 := eight_prefix_weighted_gap hP E hb hCoreP hp hq hr hs ht hu hv hw hPair hrList hsList htList
    huList hvList hsFloor hpq hqr hrs hst htu huv hvw huEligible hvEligible hwData
  have hTailNonneg : 0 ≤ B L ^ 25 * A := mul_nonneg
    (pow_nonneg (B_nonneg ((by decide : 1 ≤ 3).trans hL)) _) hANonneg
  have hBalanceCap := (mul_le_mul_of_nonneg_right hGap8 hTailNonneg).trans_lt hCap
  have hCard : (availableCoreFactors C).card + 8 ≤ 25 := by
    change (availableCoreFactors (coreWith2179742219647188991 b)).card + 8 ≤ 25
    rw [available_count b hb]
  obtain ⟨hm, he⟩ := seed_exponents_ge hP E hm4 he4 hb hCoreP
  obtain ⟨y, hy, hyHi, hNinth, hySupport⟩ :=
    least_exterior_after_eight_insert_lt_of_pure_cap hP E hCoreP (Finset.mem_sdiff.mp hp).1
      (Finset.mem_sdiff.mp hq).1 (Finset.mem_sdiff.mp hr).1 (Finset.mem_sdiff.mp hs).1
      (Finset.mem_sdiff.mp ht).1 (Finset.mem_sdiff.mp hu).1 (Finset.mem_sdiff.mp hv).1 hwP hm he hCard hL hPure hBalanceCap
  have hwy : w < y := by
    obtain ⟨hyP, hyOut⟩ := Finset.mem_sdiff.mp hy
    refine lt_of_le_of_ne (hEighth y (Finset.mem_sdiff.mpr ⟨hyP, ?_⟩)) ?_
    · intro hMem
      exact hyOut (Finset.mem_insert_of_mem hMem)
    · intro hEq
      exact hyOut (Finset.mem_insert.mpr (Or.inl hEq.symm))
  exact ⟨p, hp, q, hq, r, hr, s, hs, t, ht, u, hu, v, hv, w, hw, y, hy, hPair, hrList, hsList, htList,
    huList, hvList, hsFloor, htFloor, huFloor, hpq, hqr, hrs, hst, htu, huv, hvw, hwy, huHi, hvHi, hwHi, hyHi,
    hFirst, hSecond, hThird, hFourth, hFifth, hSixth, hSeventh, hEighth, hNinth, hSupport,
    htSource, huSupport, huSource, huUnique, huCore, huCoreList, hvSupport, hvSource, hvUnique, hvCore,
    hvCoreList, hwSupport, hwSource, hwUnique, hwCore, hySupport⟩

/-- The ninth exterior prime is below the geometric cutoff in both far profiles. -/
theorem far_ninth_minimum {n b : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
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
      ∃ y ∈ P \ insert w (insert v (insert u (insert t (insert s (insert r (insert q (insert p (C)))))))),
      (p, q) ∈ weightedSecondPairs b ∧ r ∈ secondCandidates b ∧ s ∈ shortFourthCandidates b ∧
      t ∈ fifthCandidates b ∧ u ∈ sixthCandidates b ∧ v ∈ seventhCandidates b ∧
      fifthCoreFloor b ≤ s ∧ sixthCoreFloor b ≤ t ∧ seventhCoreFloor b ≤ u ∧
      p < q ∧ q < r ∧ r < s ∧ s < t ∧ t < u ∧ u < v ∧ v < w ∧ w < y ∧ u < (10 : ℕ) ^ 26 ∧ v < 1200000000000000000000000000 ∧
      w < 11000000000000000000000000000 ∧ y < 1000000000000000000000000000000 ∧
      (∀ x ∈ P \ C, p ≤ x) ∧ (∀ x ∈ P \ insert p C, q ≤ x) ∧
      (∀ x ∈ P \ insert q (insert p C), r ≤ x) ∧
      (∀ x ∈ P \ insert r (insert q (insert p C)), s ≤ x) ∧
      (∀ x ∈ P \ insert s (insert r (insert q (insert p C))), t ≤ x) ∧
      (∀ x ∈ P \ insert t (insert s (insert r (insert q (insert p C)))), u ≤ x) ∧
      (∀ x ∈ P \ insert u (insert t (insert s (insert r (insert q (insert p C))))), v ≤ x) ∧
      (∀ x ∈ P \ insert v (insert u (insert t (insert s (insert r (insert q (insert p C)))))), w ≤ x) ∧
      (∀ x ∈ P \ insert w (insert v (insert u (insert t (insert s (insert r (insert q (insert p (C)))))))), y ≤ x) ∧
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
        d ∈ insert v (insert u (insert t (insert s (insert r (insert q (insert p C))))))) ∧
      (∀ d ∈ ({p, q, r, s, t, u, v} : Finset ℕ), d ∣ w + 1 →
        (d, w) ∈ eighthSourcePairs b ∧
          ∃ a j : ℕ, 1 ≤ a ∧ a ≤ 27 ∧ j ≤ 7 ∧ w + 1 = 2 ^ a * 11 ^ j * d) ∧
      (∀ d ∈ ({p, q, r, s, t, u, v} : Finset ℕ), ∀ e ∈ ({p, q, r, s, t, u, v} : Finset ℕ),
        d ∣ w + 1 → e ∣ w + 1 → d = e) ∧
      ((∀ d ∈ ({p, q, r, s, t, u, v} : Finset ℕ), ¬ d ∣ w + 1) →
        ∀ d : ℕ, d.Prime → d ≠ 2 → d ≠ 11 → d ∣ w + 1 → d ∈ C) ∧
      (∀ d : ℕ, d.Prime → d ≠ 2 → d ≠ 11 → d ∣ y + 1 → d ∈ insert w (insert v (insert u (insert t (insert s (insert r (insert q (insert p (C))))))))) := by
  exact far_ninth_minimum_of_pure_bound h hS hm4 he4 hb hCore hAbsent (by decide)
    (div_nonneg zero_le_one (sub_nonneg.mpr tailDelta_1e30_lt_one.le))
    (fun R hR hShape => pure_successor_prod_le (L := 1000000000000000000000000000000)
      (by decide) (fun x hx => (hR x hx).2) hShape tailDelta_1e30_lt_one) eighth_prefix_gap_tail_cap

end OMA.Erdos1052Z11NinthExteriorAfterCore45
