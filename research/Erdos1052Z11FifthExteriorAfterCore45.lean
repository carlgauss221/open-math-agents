import Erdos1052Z11ShortFourthExterior
import Erdos1052Z11FourthPrefixGapSieve
import Erdos1052Z11FourthPrefixGapBands
import Erdos1052Z11ExteriorCapAfterFourInserts
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FifthExteriorAfterCore45

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11SecondCoreSieve (secondCandidates)
open OMA.Erdos1052Z11WeightedSecondExteriorAfterCore45 (weightedSecondPairs)
open OMA.Erdos1052Z11ThirdExteriorCaps (second_data)
open OMA.Erdos1052Z11ShortFourthExterior (shortFourthCandidates far_fourth_short_cases)
open OMA.Erdos1052Z11FourthPrefixGapSieve (fourth_prefix_gap)
open OMA.Erdos1052Z11FourthPrefixGapBands (fourth_prefix_gap_of_band prefix_gap_tail_cap)
open OMA.Erdos1052Z11ExteriorCapAfterFourInserts (least_exterior_after_four_insert_lt_of_pure_cap)
open OMA.Erdos1052Z11ExteriorCore45Certificates (available_count seed_exponents_ge)
open OMA.Erdos1052Z11ExteriorPaths (availableCoreFactors)
open OMA.Erdos1052Z11ExteriorSeedBounds (seedRatio seedRatio_nonneg abundance_eq_of_balance)
open OMA.Erdos1052Z11ExtendedPrimePureTail (extendedPureTailBound extended_pure_prod_le extended_pure_tail_nonneg)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts B_nonneg)
open private W B weight_one from Erdos1052Z11Without240283
open private free free_data from Erdos1052Z11Core45FarSieveData
open private far_floor from Erdos1052Z11SuppliesFirstShape
open private supported_eleven from Erdos1052Z11UniqueSource862117
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 18000
set_option maxHeartbeats 8000000

/-- A core contained in a balanced prime set has abundance strictly below two. -/
private theorem core_prod_lt_two {m e : ℕ} {P C : Finset ℕ}
    (hP : ∀ x ∈ P, x.Prime ∧ x ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ x ∈ P, (x + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ x ∈ P, x)
    (hCP : C ⊆ P) :
    (∏ x ∈ C, W x) < 2 := by
  have hProdLe : (∏ x ∈ C, W x) ≤ ∏ x ∈ P, W x :=
    Finset.prod_le_prod_of_subset_of_one_le hCP
      (fun x _ => zero_le_one.trans (weight_one x)) (fun x _ _ => weight_one x)
  have hProdPos : 0 < ∏ x ∈ C, W x :=
    Finset.prod_pos fun x _ => zero_lt_one.trans_le (weight_one x)
  have hSeed : (1 : ℚ) < seedRatio m e := by
    unfold seedRatio
    have hTwo : (1 : ℚ) < 1 + 1 / (2 : ℚ) ^ m :=
      lt_add_of_pos_right _ (by positivity)
    have hEleven : (1 : ℚ) ≤ 1 + 1 / (11 : ℚ) ^ e :=
      le_add_of_nonneg_right (by positivity)
    exact hTwo.trans_le (le_mul_of_one_le_right (zero_le_one.trans hTwo.le) hEleven)
  calc
    _ = 1 * (∏ x ∈ C, W x) := (one_mul _).symm
    _ < seedRatio m e * (∏ x ∈ C, W x) := mul_lt_mul_of_pos_right hSeed hProdPos
    _ ≤ seedRatio m e * (∏ x ∈ P, W x) := mul_le_mul_of_nonneg_left hProdLe (seedRatio_nonneg _ _)
    _ = 2 := abundance_eq_of_balance hP E

/-- The four exterior primes leave a uniform abundance gap in the two far profiles. -/
theorem four_prefix_weighted_gap {m e b p q r s : ℕ} {P : Finset ℕ}
    (hP : ∀ x ∈ P, x.Prime ∧ x ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ x ∈ P, (x + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ x ∈ P, x)
    (hb : b ∈ partners) (hCoreP : coreWith2179742219647188991 b ⊆ P)
    (hp : p ∈ P \ coreWith2179742219647188991 b)
    (hq : q ∈ P \ insert p (coreWith2179742219647188991 b))
    (hr : r ∈ P \ insert q (insert p (coreWith2179742219647188991 b)))
    (hs : s ∈ P \ insert r (insert q (insert p (coreWith2179742219647188991 b))))
    (hPair : (p, q) ∈ weightedSecondPairs b) (hrList : r ∈ secondCandidates b)
    (hsList : s ∈ shortFourthCandidates b) (hpq : p < q) (hqr : q < r) (hrs : r < s) :
    seedRatio 382 78 * (∏ x ∈ insert s (insert r (insert q (insert p (coreWith2179742219647188991 b)))), W x)
      ≤ 2 - 12 / (10 : ℚ) ^ 23 := by
  let C := coreWith2179742219647188991 b
  obtain ⟨hpP, hpOut⟩ := Finset.mem_sdiff.mp hp
  obtain ⟨hqP, hqOut⟩ := Finset.mem_sdiff.mp hq
  obtain ⟨hrP, hrOut⟩ := Finset.mem_sdiff.mp hr
  obtain ⟨hsP, hsOut⟩ := Finset.mem_sdiff.mp hs
  obtain ⟨hIndependent, _, hqHi⟩ := Finset.mem_filter.mp hPair
  obtain ⟨hpFar, hqList⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hIndependent).1
  have hpFloor := far_floor b hb p hpFar
  obtain ⟨hqFloor, _⟩ := second_data hb hqList hqHi
  have hThirdFloor : ∀ b ∈ partners, ∀ r ∈ secondCandidates b,
      62331255119565671263 < r → 70243201813508792023 ≤ r := by decide +kernel
  have hrFloor := hThirdFloor b hb r hrList (hqFloor.trans_lt hqr)
  let C' := insert s (insert r (insert q (insert p C)))
  have hC'P : C' ⊆ P :=
    Finset.insert_subset hsP (Finset.insert_subset hrP (Finset.insert_subset hqP (Finset.insert_subset hpP hCoreP)))
  have hProd : (∏ x ∈ C', W x) = (∏ x ∈ C, W x) * W p * W q * W r * W s := by
    dsimp only [C']
    rw [Finset.prod_insert hsOut, Finset.prod_insert hrOut, Finset.prod_insert hqOut, Finset.prod_insert hpOut]
    ring
  have hGap : seedRatio 382 78 * (∏ x ∈ C, W x) * W p * W q * W r * W s ≤ 2 - 12 / (10 : ℚ) ^ 23 := by
    by_cases hLarge : 90000000000000000000 ≤ p ∨ 100000000000000000000 ≤ q ∨
        130000000000000000000 ≤ r ∨ 648147725985517666303 ≤ s
    · exact fourth_prefix_gap_of_band hb hpFloor hqFloor hrFloor hpq hqr hrs hLarge
    · push Not at hLarge
      obtain ⟨hpSmall, hqSmall, hrSmall, hsSmall⟩ := hLarge
      obtain ⟨hFree, hNoEleven, _⟩ := free_data b hb
      have hUnique := (facts hP (supported_eleven (e := e)) E).2.2.1
      let U := ({p, q, r, s} : Finset ℕ)
      have hUP : U ⊆ P := by
        intro x hx
        simp only [U, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact hpP
        · exact hqP
        · exact hrP
        · exact hsP
      have hDisjoint (c : ℕ) (hc : c ∈ free b) :
          ∀ x ∈ U, ∀ y ∈ U, c ∣ x + 1 → c ∣ y + 1 → x = y := by
        obtain ⟨hcPrime, hc2⟩ := hP c (hCoreP (hFree hc))
        have hc11 : c ≠ 11 := fun eq => hNoEleven (eq ▸ hc)
        intro x hx y hy hxDiv hyDiv
        exact hUnique c hcPrime hc2 (by simpa using hc11) x (hUP hx) y (hUP hy) hxDiv hyDiv
      have hSmall := fourth_prefix_gap hb hPair hrList hsList hqr hrs
        hpSmall hqSmall hrSmall hsSmall hDisjoint
      exact hSmall.resolve_left (fun hOvershoot =>
        (not_le_of_gt (core_prod_lt_two hP E hC'P)) (hProd.symm ▸ hOvershoot))
  have hAugGap : seedRatio 382 78 * (∏ x ∈ C', W x) ≤ 2 - 12 / (10 : ℚ) ^ 23 := by
    calc
      _ = seedRatio 382 78 * (∏ x ∈ C, W x) * W p * W q * W r * W s := by rw [hProd]; ring
      _ ≤ _ := hGap
  exact hAugGap

/-- In either far profile the fifth exterior minimum exists below the uniform cutoff,
with its successor supported by the core enlarged by the first four minima. -/
theorem far_fifth_minimum {n b : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let C := coreWith2179742219647188991 b
    let P := (n.primeFactors.erase 2).filter (fun x => ¬ x ∈ ({11} : Finset ℕ))
    ∃ p ∈ P \ C, ∃ q ∈ P \ insert p C, ∃ r ∈ P \ insert q (insert p C),
      ∃ s ∈ P \ insert r (insert q (insert p C)),
      ∃ t ∈ P \ insert s (insert r (insert q (insert p C))),
      (p, q) ∈ weightedSecondPairs b ∧ r ∈ secondCandidates b ∧ s ∈ shortFourthCandidates b ∧
      p < q ∧ q < r ∧ r < s ∧ s < t ∧ t < 1200000000000000000000000 ∧
      (∀ x ∈ P \ C, p ≤ x) ∧ (∀ x ∈ P \ insert p C, q ≤ x) ∧
      (∀ x ∈ P \ insert q (insert p C), r ≤ x) ∧
      (∀ x ∈ P \ insert r (insert q (insert p C)), s ≤ x) ∧
      (∀ x ∈ P \ insert s (insert r (insert q (insert p C))), t ≤ x) ∧
      (∀ x ∈ ({p, q, r, s} : Finset ℕ),
        ∀ v : ℕ, v.Prime → v ≠ 2 → v ≠ 11 → v ∣ x + 1 → v ∈ C) ∧
      (∀ v : ℕ, v.Prime → v ≠ 2 → v ≠ 11 → v ∣ t + 1 → v ∈ insert s (insert r (insert q (insert p C)))) := by
  let C := coreWith2179742219647188991 b
  let P := (n.primeFactors.erase 2).filter (fun x => ¬ x ∈ ({11} : Finset ℕ))
  obtain ⟨p, hp, q, hq, r, hr, s, hs, hPair, hrList, hpq, hqr, hrs, _, _,
    hFirst, hSecond, hThird, hFourth, hsList, hSupport⟩ :=
    far_fourth_short_cases h hS hm4 he4 hb hCore hAbsent
  obtain ⟨hP, E, hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  let C' := insert s (insert r (insert q (insert p C)))
  have hAugGap := four_prefix_weighted_gap hP E hb hCoreP hp hq hr hs hPair hrList hsList hpq hqr hrs
  have hTailNonneg : 0 ≤ B 1200000000000000000000000 ^ 21 *
      extendedPureTailBound 1200000000000000000000000 :=
    mul_nonneg (pow_nonneg (B_nonneg (by decide)) _) (extended_pure_tail_nonneg _)
  have hCap : seedRatio 382 78 * (∏ x ∈ C', W x) *
      (B 1200000000000000000000000 ^ 21 * extendedPureTailBound 1200000000000000000000000) < 2 :=
    (mul_le_mul_of_nonneg_right hAugGap hTailNonneg).trans_lt prefix_gap_tail_cap
  have hCard : (availableCoreFactors C).card + 4 ≤ 21 := by
    change (availableCoreFactors (coreWith2179742219647188991 b)).card + 4 ≤ 21
    rw [available_count b hb]
  obtain ⟨hm, he⟩ := seed_exponents_ge hP E hm4 he4 hb hCoreP
  obtain ⟨t, ht, htHi, hFifth, htSupport⟩ :=
    least_exterior_after_four_insert_lt_of_pure_cap hP E hCoreP (Finset.mem_sdiff.mp hp).1 (Finset.mem_sdiff.mp hq).1
      (Finset.mem_sdiff.mp hr).1 (Finset.mem_sdiff.mp hs).1 hm he hCard
      (by decide) (extended_pure_prod_le (by decide)) hCap
  have hts : s < t := by
    obtain ⟨htP, htOut⟩ := Finset.mem_sdiff.mp ht
    refine lt_of_le_of_ne (hFourth t (Finset.mem_sdiff.mpr ⟨htP, ?_⟩)) ?_
    · intro hMem
      exact htOut (Finset.mem_insert_of_mem hMem)
    · intro hEq
      exact htOut (Finset.mem_insert.mpr (Or.inl hEq.symm))
  exact ⟨p, hp, q, hq, r, hr, s, hs, t, ht, hPair, hrList, hsList, hpq, hqr, hrs, hts, htHi,
    hFirst, hSecond, hThird, hFourth, hFifth, hSupport, htSupport⟩

end OMA.Erdos1052Z11FifthExteriorAfterCore45
