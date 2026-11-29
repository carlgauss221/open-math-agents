import Erdos1052Z11FourthHighCoreCases
import Erdos1052Z11FourthHighSourceShape
import Erdos1052Z11FourthHighSourceSieve
import Erdos1052Z11HighSourceCap
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FourthExteriorCandidateCases

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45FarSieveTable (farCandidates)
open OMA.Erdos1052Z11SecondCoreSieve (secondCandidates)
open OMA.Erdos1052Z11ThirdExteriorCandidates (thirdCandidates)
open OMA.Erdos1052Z11FarExteriorPairsAfterCore45 (independentPairs)
open OMA.Erdos1052Z11WeightedSecondExteriorAfterCore45 (weightedSecondPairs)
open OMA.Erdos1052Z11FourthExteriorAfterCore45 (far_fourth_prime_cases)
open OMA.Erdos1052Z11ThirdExteriorCaps (second_data)
open OMA.Erdos1052Z11FourthExteriorCaps (fourthBands third_data)
open OMA.Erdos1052Z11FourthCoreMultiplier (shape_in_high_multipliers)
open OMA.Erdos1052Z11FourthHighCoreSieve (highCoreCandidates high_candidate_cases)
open OMA.Erdos1052Z11FourthHighSourceShape (high_source_shape)
open OMA.Erdos1052Z11FourthHighSourceSieve (high_source_cases)
open OMA.Erdos1052Z11HighSourceCap (least_exterior_lt_of_high_source_prefix)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private far_floor from Erdos1052Z11SuppliesFirstShape

set_option maxRecDepth 17000
set_option maxHeartbeats 6500000

/-- The fourth-prime candidates in the two windows, above the third-prime floor. -/
def fourthCandidates (b : ℕ) : Finset ℕ :=
  ((thirdCandidates b) ∪ highCoreCandidates b).filter (70243201813508792023 < ·)

theorem fourth_candidate_counts :
    (fourthCandidates 57541523965341613).card = 69 ∧
      (fourthCandidates 57541523968855453).card = 63 := by
  decide +kernel

/-- Above the low sieve interval the fourth exterior prime cannot supply an earlier
exterior prime. The two finite sieves therefore cover the entire range. -/
theorem far_fourth_candidate_cases {n b : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let C := coreWith2179742219647188991 b
    let P := (n.primeFactors.erase 2).filter (fun t => ¬ t ∈ ({11} : Finset ℕ))
    ∃ p ∈ P \ C, ∃ q ∈ P \ insert p C, ∃ r ∈ P \ insert q (insert p C),
      ∃ s ∈ P \ insert r (insert q (insert p C)),
      (p, q) ∈ weightedSecondPairs b ∧ r ∈ secondCandidates b ∧
      p < q ∧ q < r ∧ r < s ∧ r < 4000000000000000000000 ∧ s < 200000000000000000000000 ∧
      (∀ t ∈ P \ C, p ≤ t) ∧ (∀ t ∈ P \ insert p C, q ≤ t) ∧
      (∀ t ∈ P \ insert q (insert p C), r ≤ t) ∧
      (∀ t ∈ P \ insert r (insert q (insert p C)), s ≤ t) ∧
      s ∈ fourthCandidates b ∧
      (s < 6700000000000000000000 → s ∈ thirdCandidates b) ∧
      (6700000000000000000000 ≤ s → q < 100000000000000000000 ∧
        r < 200000000000000000000 ∧
        (∀ t : ℕ, t.Prime → t ≠ 2 → t ≠ 11 → t ∣ s + 1 → t ∈ C) ∧
        s ∈ highCoreCandidates b) := by
  let C := coreWith2179742219647188991 b
  let P := (n.primeFactors.erase 2).filter (fun t => ¬ t ∈ ({11} : Finset ℕ))
  obtain ⟨p, hp, q, hq, r, hr, s, hs, hPair, hrList, hpq, hqr, hrs, hrHi, hsHi,
    hFirst, hSecond, hThird, hFourth, _, hFactors, hCutoffs, hLow⟩ :=
    far_fourth_prime_cases h hS hm4 he4 hb hCore hAbsent
  obtain ⟨hIndependent, _, hqHi⟩ := Finset.mem_filter.mp hPair
  obtain ⟨hpFar, hqList⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hIndependent).1
  have hpFloor := far_floor b hb p hpFar
  obtain ⟨hqFloor, hqFar⟩ := second_data hb hqList hqHi
  obtain ⟨hrFar, hrFloor⟩ := third_data hb hrList hrHi (hqFloor.trans_lt hqr)
  have hHigh (hsLo : 6700000000000000000000 ≤ s) :
      q < 100000000000000000000 ∧ r < 200000000000000000000 ∧
      (∀ t : ℕ, t.Prime → t ≠ 2 → t ≠ 11 → t ∣ s + 1 → t ∈ C) ∧
      s ∈ highCoreCandidates b := by
    have hqSmall : q < 100000000000000000000 := by
      by_contra! hqBig
      have hsSmall := hCutoffs 100000000000000000000 100000000000000000000
        6000000000000000000000 (by decide +kernel) hqBig (hqBig.trans hqr.le)
      omega
    have hrSmall : r < 200000000000000000000 := by
      by_contra! hrBig
      have hsSmall := hCutoffs 62331255119565671263 200000000000000000000
        6700000000000000000000 (by decide +kernel) hqFloor hrBig
      omega
    obtain ⟨hP, E, hCoreP⟩ := balance_of_n_with_core h hS hb hCore
    let U := ({p, q, r} : Finset ℕ)
    have hUnion : C ∪ U = insert r (insert q (insert p C)) := by
      ext t
      simp only [U, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      tauto
    obtain ⟨hsP, hsOut⟩ := Finset.mem_sdiff.mp hs
    rw [← hUnion] at hsOut hFactors
    have hUP : U ⊆ P := by
      intro t ht
      simp only [U, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl
      · exact (Finset.mem_sdiff.mp hp).1
      · exact (Finset.mem_sdiff.mp hq).1
      · exact (Finset.mem_sdiff.mp hr).1
    have hUFar : U ⊆ farCandidates b := by
      intro t ht
      simp only [U, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl
      · exact hpFar
      · exact hqFar
      · exact hrFar
    have hULe (t : ℕ) (ht : t ∈ U) : t ≤ r := by
      simp only [U, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl
      · exact (hpq.trans hqr).le
      · exact hqr.le
      · rfl
    have hUFloor (t : ℕ) (ht : t ∈ U) : 58922351164924629223 ≤ t :=
      far_floor b hb t (hUFar ht)
    have hNoSource (t : ℕ) (ht : t ∈ U) (htDiv : t ∣ s + 1) : False := by
      obtain ⟨a, j, haLo, haHi, hj, hEq⟩ :=
        high_source_shape hP E hm4 he4 hb hCoreP hUP hUFloor hsP hsOut hFactors hsHi ht htDiv
      obtain ⟨htEq, hsEq⟩ := high_source_cases hb (hUFar ht) ((hULe t ht).trans_lt hrSmall)
        haLo haHi hj hEq hsLo hsHi (hP s hsP).1
      have hrFloorHigh : 81018465710462545231 ≤ r := htEq ▸ hULe t ht
      obtain ⟨hpP, hpOut⟩ := Finset.mem_sdiff.mp hp
      obtain ⟨hqP, hqOut⟩ := Finset.mem_sdiff.mp hq
      obtain ⟨hrP, hrOut⟩ := Finset.mem_sdiff.mp hr
      obtain ⟨u, hu, huHi, _, _⟩ :=
        least_exterior_lt_of_high_source_prefix hP E hm4 he4 hb hCoreP hpP hpOut hqP hqOut
          hrP hrOut hpFloor hqFloor hrFloorHigh
      have hsSmall := (hFourth u hu).trans_lt huHi
      omega
    have hFactorsC (t : ℕ) (ht : t.Prime) (ht2 : t ≠ 2) (ht11 : t ≠ 11)
        (htDiv : t ∣ s + 1) : t ∈ C :=
      (Finset.mem_union.mp (hFactors t ht ht2 ht11 htDiv)).resolve_right
        (fun htU => hNoSource t htU htDiv)
    have hsC : s ∉ C := fun h => hsOut (Finset.mem_union_left U h)
    obtain ⟨a, j, d, ha, hd, hEq⟩ :=
      shape_in_high_multipliers hP E hm4 he4 hb hCoreP hsP hsC hFactorsC hsHi
    exact ⟨hqSmall, hrSmall, hFactorsC, high_candidate_cases hb (hP s hsP).1 ha hd hEq hsLo hsHi⟩

  have hLowList (hsLo : s < 6700000000000000000000) := (hLow hsLo).1
  have hsList : s ∈ fourthCandidates b := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_union.mpr ?_, hrFloor.trans_lt hrs⟩
    by_cases hsLow : s < 6700000000000000000000
    · exact Or.inl (hLowList hsLow)
    · exact Or.inr (hHigh (Nat.le_of_not_gt hsLow)).2.2.2
  exact ⟨p, hp, q, hq, r, hr, s, hs, hPair, hrList, hpq, hqr, hrs, hrHi, hsHi,
    hFirst, hSecond, hThird, hFourth, hsList, hLowList, hHigh⟩

end OMA.Erdos1052Z11FourthExteriorCandidateCases
