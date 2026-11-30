import Erdos1052Z11NearSecondExterior
import Erdos1052Z11NearThirdSupport
import Erdos1052Z11NearThirdChecks
import Erdos1052Z11NearThirdCandidates
import Erdos1052Z11NearThirdDeadPairs
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearThirdExterior

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11ExteriorCore45Certificates (seed_exponents_ge)
open OMA.Erdos1052Z11ExteriorSeedBounds (seedRatio seedRatio_nonneg seedRatio_le abundance_eq_of_balance)
open OMA.Erdos1052Z11NearExteriorGapData (near_core_data)
open OMA.Erdos1052Z11NearFourBounds
  (nearProducts near_products_eq near_weight_eq extend_weight_eq threshold_lt_of_balance)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)
open OMA.Erdos1052Z11TenPrefixRanges (lowerThreshold)
open OMA.Erdos1052Z11NearMinimumSupport (availableFactors excludedFactor)
open OMA.Erdos1052Z11NearMinimumCandidates (nearMinimumCandidates)
open OMA.Erdos1052Z11NearSecondCandidates (nearSecondCandidates)
open OMA.Erdos1052Z11NearSecondExterior (near_second_exterior_cases)
open OMA.Erdos1052Z11NearThirdData (closeThirdLimit)
open OMA.Erdos1052Z11NearThirdChecks (near_third_checks)
open OMA.Erdos1052Z11NearThirdSupport
open OMA.Erdos1052Z11NearThirdCandidates
open OMA.Erdos1052Z11NearEightCandidates
open OMA.Erdos1052Z11NearEightSuccessorShapes (near_eight_successor_shape)
open OMA.Erdos1052Z11FourExteriorPrimesAfterCore45 (near_count_of_balance)
open OMA.Erdos1052Z11WeightedExteriorRoots (exterior_prod_le_weighted)
open OMA.Erdos1052Z11PureSuccessorTail (tailDelta pure_successor_prod_le)
open private W B weight_one from Erdos1052Z11Without240283
open private lt_next first_floor mem_base_tail from Erdos1052Z11ExcludeNearExactSix
open private prime_of_mem_closePrimes from Erdos1052Z11LeastPrimeCandidatesAfterCore45
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 22000
set_option maxHeartbeats 7000000
set_option exponentiation.threshold 512

/-- The third exterior prime has an abundance cutoff determined by the first two. -/
theorem near_third_lt_of_balance {m e b c p q : ℕ} {P : Finset ℕ}
    (hP : ∀ x ∈ P, x.Prime ∧ x ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ x ∈ P, (x + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ x ∈ P, x)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hb : b ∈ partners)
    (hCore : coreWith2179742219647188991 b ⊆ P) (hc : c ∈ closePrimes) (hcP : c ∈ P)
    (hp : p ∈ P \ insert c (coreWith2179742219647188991 b))
    (hq : q ∈ P \ insert p (insert c (coreWith2179742219647188991 b)))
    (hpList : p ∈ nearMinimumCandidates b c) (hqList : q ∈ nearSecondCandidates b c p) :
    let Dq := insert q (insert p (insert c (coreWith2179742219647188991 b)))
    ∃ r ∈ P \ Dq, r < closeThirdLimit b c p q ∧ ∀ x ∈ P \ Dq, r ≤ x := by
  let D := insert c (coreWith2179742219647188991 b)
  let Dp := insert p D
  let Dq := insert q Dp
  let S := insert q (insert p (availableFactors b c))
  let L := closeThirdLimit b c p q
  let R := extendProducts (extendProducts (nearProducts b c) p) q
  change ∃ r ∈ P \ Dq, r < L ∧ ∀ x ∈ P \ Dq, r ≤ x
  have hDP : D ⊆ P := Finset.insert_subset hcP hCore
  obtain ⟨hpP, hpOut⟩ := Finset.mem_sdiff.mp hp
  obtain ⟨hqP, hqOut⟩ := Finset.mem_sdiff.mp hq
  have hDpP : Dp ⊆ P := Finset.insert_subset hpP hDP
  have hDqP : Dq ⊆ P := Finset.insert_subset hqP hDpP
  have hpPos := (hP p hpP).1.pos
  have hqPos := (hP q hqP).1.pos
  have hm := (near_count_of_balance hP E hm4 he4 hb hCore hc hcP).2
  have he := (seed_exponents_ge hP E hm4 he4 hb hCore).2
  obtain ⟨hL3, _, hDelta, hCap⟩ := near_third_checks hb hc hpList hqList
  have hL2 : 2 ≤ L := (by decide : 2 ≤ 3).trans hL3
  have hExists : ∃ r ∈ P \ Dq, r < L := by
    by_contra! hEvery
    have hCard : S.card = 17 := third_available_factors_card hb hc hp hq
    have hRoot (x : ℕ) (hx : x ∈ P \ Dq)
        (hFactors : ∀ y : ℕ, y.Prime → y ≠ 2 → y ≠ 11 → y ∣ x + 1 → y ∈ Dq)
        (hSome : ∃ y : ℕ, y.Prime ∧ y ≠ 2 ∧ y ≠ 11 ∧ y ∣ x + 1) :
        ∃ r ∈ S, r.Prime ∧ r ≠ 2 ∧ r ≠ 11 ∧ r ∣ x + 1 ∧ L ≤ x := by
      obtain ⟨r, hr, hrPrime, hr2, hr11, hrDvd⟩ :=
        third_available_factor_of_supported_successor hP E hm4 he4 hb hc hDP hp hq hx hFactors hSome
      exact ⟨r, hr, hrPrime, hr2, hr11, hrDvd, hEvery x hx⟩
    have hPure (T : Finset ℕ) (hT : ∀ x ∈ T, x.Prime ∧ L ≤ x)
        (hShape : ∀ x ∈ T, ∃ a j : ℕ, x + 1 = 2 ^ a * 11 ^ j) :
        (∏ x ∈ T, B x) ≤ 1 / (1 - tailDelta L 27) :=
      pure_successor_prod_le hL3 (fun x hx => (hT x hx).2) hShape hDelta
    have hTail := exterior_prod_le_weighted (S := S) (floor := fun _ => L) hP E hL3 hEvery
      (fun _ _ => hL2) hRoot hPure
    rw [Finset.prod_const, hCard] at hTail
    have hWeight := extend_weight_eq hqPos hqOut
      (extend_weight_eq hpPos hpOut (near_weight_eq hb hc hP hDP))
    have hAbundance := abundance_eq_of_balance hP E
    have hEq : seedRatio m e * ((R.1 : ℚ) / R.2) * (∏ x ∈ P \ Dq, W x) = 2 := by
      rw [← hWeight, mul_assoc, mul_comm (∏ x ∈ Dq, W x), Finset.prod_sdiff hDqP, hAbundance]
    have hRatio : 0 ≤ ((R.1 : ℚ) / R.2) := by positivity
    have hTailNonneg : (0 : ℚ) ≤ ∏ x ∈ P \ Dq, W x :=
      Finset.prod_nonneg fun x _ => zero_le_one.trans (weight_one x)
    have hUpper := mul_le_mul (mul_le_mul_of_nonneg_right (seedRatio_le hm he) hRatio)
      hTail hTailNonneg (mul_nonneg (seedRatio_nonneg _ _) hRatio)
    rw [hEq] at hUpper
    exact (not_lt_of_ge hUpper) hCap
  obtain ⟨w, hw, hwHi⟩ := hExists
  have hNE : (P \ Dq).Nonempty := ⟨w, hw⟩
  let r := (P \ Dq).min' hNE
  have hr : r ∈ P \ Dq := (P \ Dq).min'_mem hNE
  have hrMin (x : ℕ) (hx : x ∈ P \ Dq) : r ≤ x := (P \ Dq).min'_le x hx
  exact ⟨r, hr, (hrMin w hw).trans_lt hwHi, hrMin⟩

/-- The 39 pairs whose third-prime catalogs are empty are impossible as the first two primes. -/
theorem near_third_cases_of_balance {m e b c p q : ℕ} {P : Finset ℕ}
    (hP : ∀ x ∈ P, x.Prime ∧ x ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ x ∈ P, (x + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ x ∈ P, x)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hb : b ∈ partners)
    (hCore : coreWith2179742219647188991 b ⊆ P) (hc : c ∈ closePrimes) (hcP : c ∈ P)
    (hp : p ∈ P \ insert c (coreWith2179742219647188991 b))
    (hq : q ∈ P \ insert p (insert c (coreWith2179742219647188991 b)))
    (hpMin : ∀ x ∈ P \ insert c (coreWith2179742219647188991 b), p ≤ x)
    (hqMin : ∀ x ∈ P \ insert p (insert c (coreWith2179742219647188991 b)), q ≤ x)
    (hpList : p ∈ nearMinimumCandidates b c) (hqList : q ∈ nearSecondCandidates b c p) :
    let Dq := insert q (insert p (insert c (coreWith2179742219647188991 b)))
    (p,q) ∉ nearThirdDeadPairs b c ∧
      ∃ r ∈ P \ Dq, r ∈ nearThirdCandidates b c p q ∧ q < r ∧
        r < closeThirdLimit b c p q ∧ ∀ x ∈ P \ Dq, r ≤ x := by
  let D := insert c (coreWith2179742219647188991 b)
  let Dp := insert p D
  let Dq := insert q Dp
  have hDP : D ⊆ P := Finset.insert_subset hcP hCore
  obtain ⟨r, hr, hrHi, hrMin⟩ := near_third_lt_of_balance hP E hm4 he4 hb hCore hc hcP hp hq hpList hqList
  have hpq := lt_next hpMin hq
  have hqr := lt_next hqMin hr
  obtain ⟨hpP, hpOut⟩ := Finset.mem_sdiff.mp hp
  obtain ⟨hqP, hqOut⟩ := Finset.mem_sdiff.mp hq
  have hDpP : Dp ⊆ P := Finset.insert_subset hpP hDP
  have hDqP : Dq ⊆ P := Finset.insert_subset hqP hDpP
  have hpPos := (hP p hpP).1.pos
  have hqPos := (hP q hqP).1.pos
  have hrPrime := (hP r (Finset.mem_sdiff.mp hr).1).1
  have hB : 0 < (nearProducts b c).2 := by
    rw [near_products_eq hb hc]
    exact Finset.prod_pos fun x hx => (hP x (hDP hx)).1.pos
  have hW := near_weight_eq hb hc hP hDP
  have hAbundance := abundance_eq_of_balance hP E
  have hpThreshold := threshold_lt_of_balance hDP hp hpPos hB hW hAbundance
  have hpFloor : 41000000000000000000 < p := (first_floor hb hc).trans_lt hpThreshold
  have hqFloor := hpFloor.trans hpq
  have hrFloor : nearEightFloor < r := hqFloor.trans hqr
  have hrThreshold := threshold_lt_of_balance hDqP hr hrPrime.pos (Nat.mul_pos (Nat.mul_pos hB hpPos) hqPos)
    (extend_weight_eq hqPos hqOut (extend_weight_eq hpPos hpOut hW)) hAbundance
  have hrGlobal := hrHi.trans_le (near_third_checks hb hc hpList hqList).2.1
  have hUnion : D ∪ ({p,q} : Finset ℕ) = Dq := by
    ext x
    simp [Dq, Dp, or_left_comm]
  have hU : ({p,q} : Finset ℕ) ⊆ P \ D :=
    Finset.insert_subset hp (Finset.singleton_subset_iff.mpr (mem_base_tail (Finset.subset_insert p D) hq))
  have hUFloor (x : ℕ) (hx : x ∈ ({p,q} : Finset ℕ)) : 41000000000000000000 ≤ x := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hpFloor.le
    · exact hqFloor.le
  have hShapes := near_eight_successor_shape hP E hm4 he4 hb hc hDP hU hUFloor
    (hUnion.symm ▸ hr) (hUnion.symm ▸ hrMin) (hrGlobal.trans_le (by decide))
  have hRank : r < nearEightLimit 4 := hrGlobal.trans_le (by decide)
  have hEligible : r ∈ nearEightCoreCandidates b c 4 ∨
      (p,r) ∈ nearEightSourcePairs b c 4 ∨ (q,r) ∈ nearEightSourcePairs b c 4 := by
    rcases hShapes with ⟨a, j, F, ha, _, _, hF, hCard, hShape⟩ |
      ⟨a, j, d, ha, _, _, hd, hShape⟩
    · exact Or.inl (near_eight_core_cases hb hc hrPrime hrFloor hRank hF hCard ha hShape)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl
      · exact Or.inr (Or.inl (near_eight_source_cases hb hc hrPrime hrFloor hRank
          (near_third_first_parent_mem hb hc hpList) ha hShape))
      · exact Or.inr (Or.inr (near_eight_source_cases hb hc hrPrime hrFloor hRank
          (near_third_second_parent_mem hb hc hqList) ha hShape))
  have hNoClose := excluded_factor_not_dvd_third_successor hP E hb hc hDP hr
  have hNoShared := used_available_factors_not_dvd_third_successor hP E hb hc hDP hp hq hr
  have hrList :=
    near_third_candidate_of_catalogue hEligible hqr hrThreshold hrHi hNoClose hNoShared
  have hLive : (p,q) ∉ nearThirdDeadPairs b c := by
    intro hDead
    rw [near_third_dead_pair_empty hb hc hDead] at hrList
    exact (Finset.notMem_empty r) hrList
  exact ⟨hLive, r, hr, hrList, hqr, hrHi, hrMin⟩

/-- The first three exterior primes and the exclusions hold directly on n. -/
theorem near_third_exterior_cases {n b c : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
    let D := insert c (coreWith2179742219647188991 b)
    ∃ p ∈ P \ D, ∃ q ∈ P \ insert p D, ∃ r ∈ P \ insert q (insert p D),
      p ∈ nearMinimumCandidates b c ∧ q ∈ nearSecondCandidates b c p ∧
      r ∈ nearThirdCandidates b c p q ∧ (p,q) ∉ nearThirdDeadPairs b c ∧
      p < q ∧ q < r ∧ r < closeThirdLimit b c p q ∧
      (∀ x ∈ P \ D, p ≤ x) ∧ (∀ x ∈ P \ insert p D, q ≤ x) ∧
      ∀ x ∈ P \ insert q (insert p D), r ≤ x := by
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
  obtain ⟨hP, E, hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  obtain ⟨_, hc2, hc11⟩ := near_core_data hb hc
  have hcP : c ∈ P := Finset.mem_filter.mpr
    ⟨Finset.mem_erase.mpr ⟨hc2, Nat.mem_primeFactors.mpr
      ⟨prime_of_mem_closePrimes hc, hcD, h.2.ne'⟩⟩, by simpa using hc11⟩
  obtain ⟨p, hp, q, hq, hpList, hqList, hpq, _, hpMin, hqMin⟩ :=
    near_second_exterior_cases h hS hm4 he4 hb hCore hc hcD
  obtain ⟨hLive, r, hr, hrList, hqr, hrHi, hrMin⟩ :=
    near_third_cases_of_balance hP E hm4 he4 hb hCoreP hc hcP hp hq hpMin hqMin hpList hqList
  exact ⟨p, hp, q, hq, r, hr, hpList, hqList, hrList, hLive, hpq, hqr, hrHi, hpMin, hqMin, hrMin⟩

end OMA.Erdos1052Z11NearThirdExterior
