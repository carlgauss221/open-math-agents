import Erdos1052Z11FifthExteriorCandidateCases
import Erdos1052Z11FifthPrefixGapSieve
import Erdos1052Z11FifthPrefixGapBands
import Erdos1052Z11ExteriorCapAfterFiveInserts
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SixthExteriorAfterCore45

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11ThirdExteriorCaps (second_data)
open OMA.Erdos1052Z11SecondCoreSieve (secondCandidates)
open OMA.Erdos1052Z11WeightedSecondExteriorAfterCore45 (weightedSecondPairs)
open OMA.Erdos1052Z11ShortFourthExterior (shortFourthCandidates)
open OMA.Erdos1052Z11FifthSourceSieve (fifthSourcePairs)
open OMA.Erdos1052Z11FifthCoreSieve (fifthCoreFloor)
open OMA.Erdos1052Z11FifthExteriorCandidateCases (fifthCandidates far_fifth_candidate_cases)
open OMA.Erdos1052Z11FifthExteriorAfterCore45 (four_prefix_weighted_gap)
open OMA.Erdos1052Z11FifthPrefixGapSieve (fifth_prefix_gap)
open OMA.Erdos1052Z11FifthPrefixGapBands (fifth_prefix_gap_of_band fifth_prefix_gap_tail_cap tailDelta_26_lt_one)
open OMA.Erdos1052Z11ExteriorCapAfterFiveInserts (least_exterior_after_five_insert_lt_of_pure_cap)
open OMA.Erdos1052Z11ExteriorCore45Certificates (available_count seed_exponents_ge)
open OMA.Erdos1052Z11ExteriorPaths (availableCoreFactors)
open OMA.Erdos1052Z11ExteriorSeedBounds (seedRatio)
open OMA.Erdos1052Z11PureSuccessorTail (tailDelta pure_successor_prod_le)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts B_nonneg)
open private W B from Erdos1052Z11Without240283
open private free free_data from Erdos1052Z11Core45FarSieveData
open private far_floor from Erdos1052Z11SuppliesFirstShape
open private supported_eleven from Erdos1052Z11UniqueSource862117
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private core_prod_lt_two from Erdos1052Z11FifthExteriorAfterCore45

set_option maxRecDepth 19000
set_option maxHeartbeats 9000000
set_option exponentiation.threshold 512

/-- The first five exterior primes leave a uniform gap below abundance two. -/
theorem five_prefix_weighted_gap {m e b p q r s t : ℕ} {P : Finset ℕ}
    (hP : ∀ x ∈ P, x.Prime ∧ x ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ x ∈ P, (x + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ x ∈ P, x)
    (hb : b ∈ partners) (hCoreP : coreWith2179742219647188991 b ⊆ P)
    (hp : p ∈ P \ coreWith2179742219647188991 b)
    (hq : q ∈ P \ insert p (coreWith2179742219647188991 b))
    (hr : r ∈ P \ insert q (insert p (coreWith2179742219647188991 b)))
    (hs : s ∈ P \ insert r (insert q (insert p (coreWith2179742219647188991 b))))
    (ht : t ∈ P \ insert s (insert r (insert q (insert p (coreWith2179742219647188991 b)))))
    (hPair : (p, q) ∈ weightedSecondPairs b) (hrList : r ∈ secondCandidates b)
    (hsList : s ∈ shortFourthCandidates b) (htList : t ∈ fifthCandidates b)
    (hsFloor : fifthCoreFloor b ≤ s) (hpq : p < q) (hqr : q < r) (hrs : r < s) (hst : s < t) :
    seedRatio 382 78 *
      (∏ x ∈ insert t (insert s (insert r (insert q (insert p (coreWith2179742219647188991 b))))), W x)
      ≤ 2 - 6 / (10 : ℚ) ^ 24 := by
  let C := coreWith2179742219647188991 b
  obtain ⟨hpP, hpOut⟩ := Finset.mem_sdiff.mp hp
  obtain ⟨hqP, hqOut⟩ := Finset.mem_sdiff.mp hq
  obtain ⟨hrP, hrOut⟩ := Finset.mem_sdiff.mp hr
  obtain ⟨hsP, hsOut⟩ := Finset.mem_sdiff.mp hs
  obtain ⟨htP, htOut⟩ := Finset.mem_sdiff.mp ht
  let D := insert s (insert r (insert q (insert p C)))
  let D' := insert t D
  have hDP : D ⊆ P :=
    Finset.insert_subset hsP (Finset.insert_subset hrP (Finset.insert_subset hqP (Finset.insert_subset hpP hCoreP)))
  have hD'P : D' ⊆ P := Finset.insert_subset htP hDP
  have hProd : (∏ x ∈ D, W x) = (∏ x ∈ C, W x) * W p * W q * W r * W s := by
    dsimp only [D]
    rw [Finset.prod_insert hsOut, Finset.prod_insert hrOut, Finset.prod_insert hqOut, Finset.prod_insert hpOut]
    ring
  have hProd' : (∏ x ∈ D', W x) = (∏ x ∈ C, W x) * W p * W q * W r * W s * W t := by
    dsimp only [D']
    rw [Finset.prod_insert htOut, hProd]
    ring
  have hGap4 : seedRatio 382 78 * (∏ x ∈ D, W x) ≤ 2 - 12 / (10 : ℚ) ^ 23 :=
    four_prefix_weighted_gap hP E hb hCoreP hp hq hr hs hPair hrList hsList hpq hqr hrs
  have hPrefix : seedRatio 382 78 * (∏ x ∈ C, W x) * W p * W q * W r * W s ≤ 2 - 12 / (10 : ℚ) ^ 23 := by
    calc
      _ = seedRatio 382 78 * (∏ x ∈ D, W x) := by rw [hProd]; ring
      _ ≤ _ := hGap4
  obtain ⟨hIndependent, _, hqHi⟩ := Finset.mem_filter.mp hPair
  obtain ⟨hpFar, hqList⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hIndependent).1
  have hpFloor := far_floor b hb p hpFar
  obtain ⟨hqFloor, _⟩ := second_data hb hqList hqHi
  have hThirdFloor : ∀ b ∈ partners, ∀ v ∈ secondCandidates b, 62331255119565671263 < v →
      70243201813508792023 ≤ v := by decide +kernel
  have hrFloor := hThirdFloor b hb r hrList (hqFloor.trans_lt hqr)
  have hFourthFloor : ∀ b ∈ partners, 111400390403704158943 ≤ fifthCoreFloor b := by decide +kernel
  have hsFloor' := (hFourthFloor b hb).trans hsFloor
  have hGap : seedRatio 382 78 * (∏ x ∈ C, W x) * W p * W q * W r * W s * W t ≤ 2 - 6 / (10 : ℚ) ^ 24 := by
    by_cases hLarge : 100000000000000000000 ≤ p ∨ 130000000000000000000 ≤ q ∨
        200000000000000000000 ≤ r ∨ 1300000000000000000000 ≤ s ∨ 18000000000000000000000 ≤ t
    · exact fifth_prefix_gap_of_band hb hpFloor hqFloor hrFloor hsFloor' hpq hqr hrs hst hPrefix hLarge
    · push Not at hLarge
      obtain ⟨hpSmall, hqSmall, hrSmall, hsSmall, htSmall⟩ := hLarge
      let U := ({p, q, r, s, t} : Finset ℕ)
      have hUP : U ⊆ P := by
        intro x hx
        simp only [U, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl
        · exact hpP
        · exact hqP
        · exact hrP
        · exact hsP
        · exact htP
      obtain ⟨hFree, hNoEleven, _⟩ := free_data b hb
      have hUnique := (facts hP (supported_eleven (e := e)) E).2.2.1
      have hDisjoint (c : ℕ) (hc : c ∈ free b) :
          ∀ x ∈ U, ∀ y ∈ U, c ∣ x + 1 → c ∣ y + 1 → x = y := by
        obtain ⟨hcPrime, hc2⟩ := hP c (hCoreP (hFree hc))
        have hc11 : c ≠ 11 := fun eq => hNoEleven (eq ▸ hc)
        intro x hx y hy hxDiv hyDiv
        exact hUnique c hcPrime hc2 (by simpa using hc11) x (hUP hx) y (hUP hy) hxDiv hyDiv
      have hSmall := fifth_prefix_gap hb hPair hrList hsList htList hsFloor hqr hrs hst
        hpSmall hqSmall hrSmall hsSmall htSmall hDisjoint
      refine hSmall.resolve_left (fun hOvershoot => (not_le_of_gt (core_prod_lt_two hP E hD'P)) ?_)
      rwa [hProd']
  calc
    _ = seedRatio 382 78 * (∏ x ∈ C, W x) * W p * W q * W r * W s * W t := by rw [hProd']; ring
    _ ≤ _ := hGap

/-- The sixth exterior minimum is bounded in both far profiles, with its
successor supported by the core and the first five exterior primes. -/
theorem far_sixth_minimum {n b : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let C := coreWith2179742219647188991 b
    let P := (n.primeFactors.erase 2).filter (fun x => ¬ x ∈ ({11} : Finset ℕ))
    ∃ p ∈ P \ C, ∃ q ∈ P \ insert p C, ∃ r ∈ P \ insert q (insert p C),
      ∃ s ∈ P \ insert r (insert q (insert p C)), ∃ t ∈ P \ insert s (insert r (insert q (insert p C))),
      ∃ u ∈ P \ insert t (insert s (insert r (insert q (insert p C)))),
      (p, q) ∈ weightedSecondPairs b ∧ r ∈ secondCandidates b ∧ s ∈ shortFourthCandidates b ∧
      t ∈ fifthCandidates b ∧ fifthCoreFloor b ≤ s ∧
      p < q ∧ q < r ∧ r < s ∧ s < t ∧ t < u ∧ u < (10 : ℕ) ^ 26 ∧
      (∀ x ∈ P \ C, p ≤ x) ∧ (∀ x ∈ P \ insert p C, q ≤ x) ∧
      (∀ x ∈ P \ insert q (insert p C), r ≤ x) ∧
      (∀ x ∈ P \ insert r (insert q (insert p C)), s ≤ x) ∧
      (∀ x ∈ P \ insert s (insert r (insert q (insert p C))), t ≤ x) ∧
      (∀ x ∈ P \ insert t (insert s (insert r (insert q (insert p C)))), u ≤ x) ∧
      (∀ x ∈ ({p, q, r, s} : Finset ℕ),
        ∀ v : ℕ, v.Prime → v ≠ 2 → v ≠ 11 → v ∣ x + 1 → v ∈ C) ∧
      (∀ v ∈ ({p, q, r, s} : Finset ℕ), v ∣ t + 1 → (v, t) ∈ fifthSourcePairs b) ∧
      (∀ v : ℕ, v.Prime → v ≠ 2 → v ≠ 11 → v ∣ u + 1 →
        v ∈ insert t (insert s (insert r (insert q (insert p C))))) := by
  let C := coreWith2179742219647188991 b
  obtain ⟨p, hp, q, hq, r, hr, s, hs, t, ht, hPair, hrList, hsList, hpq, hqr, hrs, hst, hsFloor, _,
    hFirst, hSecond, hThird, hFourth, hFifth, hSupport, htList, htSource, _⟩ :=
    far_fifth_candidate_cases h hS hm4 he4 hb hCore hAbsent
  obtain ⟨hP, E, hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  have hpP := (Finset.mem_sdiff.mp hp).1
  have hqP := (Finset.mem_sdiff.mp hq).1
  have hrP := (Finset.mem_sdiff.mp hr).1
  have hsP := (Finset.mem_sdiff.mp hs).1
  have htP := (Finset.mem_sdiff.mp ht).1
  let D' := insert t (insert s (insert r (insert q (insert p C))))
  have hD'Gap : seedRatio 382 78 * (∏ x ∈ D', W x) ≤ 2 - 6 / (10 : ℚ) ^ 24 :=
    five_prefix_weighted_gap hP E hb hCoreP hp hq hr hs ht hPair hrList hsList htList hsFloor hpq hqr hrs hst
  have hTailNonneg : 0 ≤ B ((10 : ℕ) ^ 26) ^ 22 * (1 / (1 - tailDelta ((10 : ℕ) ^ 26) 25)) :=
    mul_nonneg (pow_nonneg (B_nonneg (by decide)) _)
      (div_nonneg zero_le_one (sub_nonneg.mpr tailDelta_26_lt_one.le))
  have hCap : seedRatio 382 78 * (∏ x ∈ D', W x) *
      (B ((10 : ℕ) ^ 26) ^ 22 * (1 / (1 - tailDelta ((10 : ℕ) ^ 26) 25))) < 2 :=
    (mul_le_mul_of_nonneg_right hD'Gap hTailNonneg).trans_lt fifth_prefix_gap_tail_cap
  have hCard : (availableCoreFactors C).card + 5 ≤ 22 := by
    change (availableCoreFactors (coreWith2179742219647188991 b)).card + 5 ≤ 22
    rw [available_count b hb]
  obtain ⟨hm, he⟩ := seed_exponents_ge hP E hm4 he4 hb hCoreP
  obtain ⟨u, hu, huHi, hSixth, huSupport⟩ :=
    least_exterior_after_five_insert_lt_of_pure_cap hP E hCoreP hpP hqP hrP hsP htP hm he hCard
      (by decide)
      (fun R hR hShape => pure_successor_prod_le (by decide) (fun x hx => (hR x hx).2)
        hShape tailDelta_26_lt_one) hCap
  have htu : t < u := by
    obtain ⟨huP, huOut⟩ := Finset.mem_sdiff.mp hu
    refine lt_of_le_of_ne (hFifth u (Finset.mem_sdiff.mpr ⟨huP, ?_⟩)) ?_
    · intro hMem
      exact huOut (Finset.mem_insert_of_mem hMem)
    · intro hEq
      exact huOut (Finset.mem_insert.mpr (Or.inl hEq.symm))
  exact ⟨p, hp, q, hq, r, hr, s, hs, t, ht, u, hu, hPair, hrList, hsList, htList, hsFloor,
    hpq, hqr, hrs, hst, htu, huHi, hFirst, hSecond, hThird, hFourth, hFifth, hSixth,
    hSupport, htSource, huSupport⟩

end OMA.Erdos1052Z11SixthExteriorAfterCore45
