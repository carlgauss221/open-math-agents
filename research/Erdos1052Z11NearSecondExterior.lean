import Erdos1052Z11NearMinimumAfterCore45
import Erdos1052Z11NearSecondSupport
import Erdos1052Z11NearSecondChecks
import Erdos1052Z11NearSecondCandidates
import Erdos1052Z11NearEightSuccessorShapes
import Erdos1052Z11ExcludeNearExactSix
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearSecondExterior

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
open OMA.Erdos1052Z11NearMinimumAfterCore45 (near_minimum_cases)
open OMA.Erdos1052Z11NearMinimumSupport (availableFactors excludedFactor)
open OMA.Erdos1052Z11NearMinimumCandidates (nearMinimumCandidates)
open OMA.Erdos1052Z11NearSecondData (closeSecondLimit)
open OMA.Erdos1052Z11NearSecondChecks (near_second_checks)
open OMA.Erdos1052Z11NearSecondSupport
open OMA.Erdos1052Z11NearSecondCandidates
open OMA.Erdos1052Z11NearEightCandidates
open OMA.Erdos1052Z11NearEightSuccessorShapes (near_eight_successor_shape)
open OMA.Erdos1052Z11FourExteriorPrimesAfterCore45 (near_count_of_balance)
open OMA.Erdos1052Z11WeightedExteriorRoots (exterior_prod_le_weighted)
open OMA.Erdos1052Z11PureSuccessorTail (tailDelta pure_successor_prod_le)
open private W B weight_one from Erdos1052Z11Without240283
open private lt_next first_floor from Erdos1052Z11ExcludeNearExactSix
open private prime_of_mem_closePrimes from Erdos1052Z11LeastPrimeCandidatesAfterCore45
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 512

/-- After a first exterior prime from the uniform catalog, there is a second
exterior prime below the cutoff computed from the new prefix. -/
theorem near_second_lt_of_balance {m e b c p : ℕ} {P : Finset ℕ}
    (hP : ∀ x ∈ P, x.Prime ∧ x ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ x ∈ P, (x + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ x ∈ P, x)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hb : b ∈ partners)
    (hCore : coreWith2179742219647188991 b ⊆ P) (hc : c ∈ closePrimes) (hcP : c ∈ P)
    (hp : p ∈ P \ insert c (coreWith2179742219647188991 b))
    (hpList : p ∈ nearMinimumCandidates b c) :
    let D' := insert p (insert c (coreWith2179742219647188991 b))
    ∃ q ∈ P \ D', q < closeSecondLimit b c p ∧ ∀ x ∈ P \ D', q ≤ x := by
  let D := insert c (coreWith2179742219647188991 b)
  let D' := insert p D
  let S := insert p (availableFactors b c)
  let L := closeSecondLimit b c p
  let R := extendProducts (nearProducts b c) p
  change ∃ q ∈ P \ D', q < L ∧ ∀ x ∈ P \ D', q ≤ x
  have hDP : D ⊆ P := Finset.insert_subset hcP hCore
  obtain ⟨hpP, hpOut⟩ := Finset.mem_sdiff.mp hp
  have hD'P : D' ⊆ P := Finset.insert_subset hpP hDP
  have hpPos := (hP p hpP).1.pos
  have hm := (near_count_of_balance hP E hm4 he4 hb hCore hc hcP).2
  have he := (seed_exponents_ge hP E hm4 he4 hb hCore).2
  obtain ⟨hL3, _, hDelta, hCap⟩ := near_second_checks hb hc hpList
  have hL2 : 2 ≤ L := (by decide : 2 ≤ 3).trans hL3
  have hExists : ∃ q ∈ P \ D', q < L := by
    by_contra! hEvery
    have hCard : S.card = 16 := second_available_factors_card hb hc hp
    have hRoot (x : ℕ) (hx : x ∈ P \ D')
        (hFactors : ∀ y : ℕ, y.Prime → y ≠ 2 → y ≠ 11 → y ∣ x + 1 → y ∈ D')
        (hSome : ∃ y : ℕ, y.Prime ∧ y ≠ 2 ∧ y ≠ 11 ∧ y ∣ x + 1) :
        ∃ r ∈ S, r.Prime ∧ r ≠ 2 ∧ r ≠ 11 ∧ r ∣ x + 1 ∧ L ≤ x := by
      obtain ⟨r, hr, hrPrime, hr2, hr11, hrDiv⟩ :=
        second_available_factor_of_supported_successor hP E hm4 he4 hb hc hDP hp hx hFactors hSome
      exact ⟨r, hr, hrPrime, hr2, hr11, hrDiv, hEvery x hx⟩
    have hPure (T : Finset ℕ) (hT : ∀ x ∈ T, x.Prime ∧ L ≤ x)
        (hShape : ∀ x ∈ T, ∃ a j : ℕ, x + 1 = 2 ^ a * 11 ^ j) :
        (∏ x ∈ T, B x) ≤ 1 / (1 - tailDelta L 25) :=
      pure_successor_prod_le hL3 (fun x hx => (hT x hx).2) hShape hDelta
    have hTail := exterior_prod_le_weighted (S := S) (floor := fun _ => L) hP E hL3 hEvery
      (fun _ _ => hL2) hRoot hPure
    rw [Finset.prod_const, hCard] at hTail
    have hWeight := extend_weight_eq hpPos hpOut (near_weight_eq hb hc hP hDP)
    have hAbundance := abundance_eq_of_balance hP E
    have hEq : seedRatio m e * ((R.1 : ℚ) / R.2) * (∏ x ∈ P \ D', W x) = 2 := by
      rw [← hWeight, mul_assoc, mul_comm (∏ x ∈ D', W x), Finset.prod_sdiff hD'P, hAbundance]
    have hRatio : 0 ≤ ((R.1 : ℚ) / R.2) := by positivity
    have hTailNonneg : (0 : ℚ) ≤ ∏ x ∈ P \ D', W x :=
      Finset.prod_nonneg fun x _ => zero_le_one.trans (weight_one x)
    have hUpper := mul_le_mul (mul_le_mul_of_nonneg_right (seedRatio_le hm he) hRatio)
      hTail hTailNonneg (mul_nonneg (seedRatio_nonneg _ _) hRatio)
    rw [hEq] at hUpper
    exact (not_lt_of_ge hUpper) hCap
  obtain ⟨w, hw, hwHi⟩ := hExists
  have hNE : (P \ D').Nonempty := ⟨w, hw⟩
  let q := (P \ D').min' hNE
  have hq : q ∈ P \ D' := (P \ D').min'_mem hNE
  have hqMin (x : ℕ) (hx : x ∈ P \ D') : q ≤ x := (P \ D').min'_le x hx
  exact ⟨q, hq, (hqMin w hw).trans_lt hwHi, hqMin⟩

/-- The first two exterior primes in a close-prime profile lie in the verified
pair catalog, uniformly over the number of exterior primes. -/
theorem near_second_exterior_cases {n b c : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
    let D := insert c (coreWith2179742219647188991 b)
    ∃ p ∈ P \ D, ∃ q ∈ P \ insert p D,
      p ∈ nearMinimumCandidates b c ∧ q ∈ nearSecondCandidates b c p ∧
      p < q ∧ q < closeSecondLimit b c p ∧
      (∀ x ∈ P \ D, p ≤ x) ∧ ∀ x ∈ P \ insert p D, q ≤ x := by
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
  let D := insert c (coreWith2179742219647188991 b)
  obtain ⟨hP, E, hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  obtain ⟨_, hc2, hc11⟩ := near_core_data hb hc
  have hcP : c ∈ P := Finset.mem_filter.mpr
    ⟨Finset.mem_erase.mpr ⟨hc2, Nat.mem_primeFactors.mpr
      ⟨prime_of_mem_closePrimes hc, hcD, h.2.ne'⟩⟩, by simpa using hc11⟩
  have hDP : D ⊆ P := Finset.insert_subset hcP hCoreP
  obtain ⟨p, hp, _, hpList, hpMin⟩ := near_minimum_cases h hS hm4 he4 hb hCore hc hcD
  obtain ⟨q, hq, hqHi, hqMin⟩ := near_second_lt_of_balance hP E hm4 he4 hb hCoreP hc hcP hp hpList
  have hpq := lt_next hpMin hq
  obtain ⟨hpP, hpOut⟩ := Finset.mem_sdiff.mp hp
  obtain ⟨hqP, _⟩ := Finset.mem_sdiff.mp hq
  have hpPrime := (hP p hpP).1
  have hqPrime := (hP q hqP).1
  have hB : 0 < (nearProducts b c).2 := by
    rw [near_products_eq hb hc]
    exact Finset.prod_pos fun x hx => (hP x (hDP hx)).1.pos
  have hWeight := near_weight_eq hb hc hP hDP
  have hAbundance := abundance_eq_of_balance hP E
  have hpThreshold := threshold_lt_of_balance hDP hp hpPrime.pos hB hWeight hAbundance
  have hpFloor : nearEightFloor < p := (first_floor hb hc).trans_lt hpThreshold
  have hqThreshold := threshold_lt_of_balance (Finset.insert_subset hpP hDP) hq hqPrime.pos
    (Nat.mul_pos hB hpPrime.pos) (extend_weight_eq hpPrime.pos hpOut hWeight) hAbundance
  have hqGlobal := hqHi.trans_le (near_second_checks hb hc hpList).2.1
  have hUnion : D ∪ ({p} : Finset ℕ) = insert p D := by
    ext x
    simp
  have hShapes := near_eight_successor_shape (U := {p}) hP E hm4 he4 hb hc hDP
    (Finset.singleton_subset_iff.mpr hp) (by simpa [nearEightFloor] using hpFloor.le)
    (hUnion.symm ▸ hq) (hUnion.symm ▸ hqMin) (hqGlobal.trans_le (by decide))
  have hqFloor : nearEightFloor < q := hpFloor.trans hpq
  have hRank : q < nearEightLimit 3 := hqGlobal.trans_le (by decide)
  have hpParent := near_second_parent_mem hb hc hpList
  have hEligible : q ∈ nearEightCoreCandidates b c 3 ∨ (p,q) ∈ nearEightSourcePairs b c 3 := by
    rcases hShapes with ⟨a, j, F, ha, _, _, hF, hCard, hShape⟩ |
      ⟨a, j, d, ha, _, _, hd, hShape⟩
    · exact Or.inl (near_eight_core_cases hb hc hqPrime hqFloor hRank hF hCard ha hShape)
    · have hEq := Finset.mem_singleton.mp hd
      subst d
      exact Or.inr (near_eight_source_cases hb hc hqPrime hqFloor hRank hpParent ha hShape)
  have hNoClose := excluded_factor_not_dvd_second_successor hP E hb hc hDP hq
  have hNoShared := used_available_factors_not_dvd_second_successor hP E hb hc hDP hp hq
  have hqList := near_second_candidate_of_catalogue hEligible hpq hqThreshold hqHi hNoClose hNoShared
  exact ⟨p, hp, q, hq, hpList, hqList, hpq, hqHi, hpMin, hqMin⟩

end OMA.Erdos1052Z11NearSecondExterior
