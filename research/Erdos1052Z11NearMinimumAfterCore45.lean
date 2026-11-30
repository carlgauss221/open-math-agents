import Erdos1052Z11NearMinimumSupport
import Erdos1052Z11NearMinimumPure
import Erdos1052Z11NearMinimumCandidates
import Erdos1052Z11WeightedExteriorRoots
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearMinimumAfterCore45

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11ExteriorCore45Certificates (seed_exponents_ge)
open OMA.Erdos1052Z11ExteriorSeedBounds (seedRatio seedRatio_nonneg seedRatio_le abundance_eq_of_balance)
open OMA.Erdos1052Z11NearExteriorGapData (near_core_data)
open OMA.Erdos1052Z11NearFourBounds (nearProducts near_products_eq near_weight_eq threshold_lt_of_balance)
open OMA.Erdos1052Z11NearMinimumData (closeMinimumLimit close_minimum_limit_range)
open OMA.Erdos1052Z11NearMinimumSupport
  (availableFactors available_factors_data available_factor_of_supported_successor near_minimum_successor_shape)
open OMA.Erdos1052Z11NearMinimumPure (near_minimum_cap)
open OMA.Erdos1052Z11NearMinimumCandidates (nearMinimumCandidates near_minimum_candidate_cases)
open OMA.Erdos1052Z11FourExteriorPrimesAfterCore45 (near_count_of_balance)
open OMA.Erdos1052Z11WeightedExteriorRoots (exterior_prod_le_weighted)
open OMA.Erdos1052Z11PrimePureTail (primePureTailBound prime_pure_prod_le)
open OMA.Erdos1052Z11TenPrefixRanges (lowerThreshold)
open private W B weight_one from Erdos1052Z11Without240283
open private prime_of_mem_closePrimes from Erdos1052Z11LeastPrimeCandidatesAfterCore45
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 512

/-- The least prime outside the enlarged close-prime core has a uniform upper
cutoff over all cardinalities of the exterior set. -/
theorem near_minimum_lt_of_balance {m e b c : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hb : b ∈ partners)
    (hCore : coreWith2179742219647188991 b ⊆ P) (hc : c ∈ closePrimes) (hcP : c ∈ P) :
    let D := insert c (coreWith2179742219647188991 b)
    ∃ p ∈ P \ D, p < closeMinimumLimit c ∧ ∀ q ∈ P \ D, p ≤ q := by
  let D := insert c (coreWith2179742219647188991 b)
  let L := closeMinimumLimit c
  let S := availableFactors b c
  let R := nearProducts b c
  change ∃ p ∈ P \ D, p < L ∧ ∀ q ∈ P \ D, p ≤ q
  have hDP : D ⊆ P := Finset.insert_subset hcP hCore
  have hm := (near_count_of_balance hP E hm4 he4 hb hCore hc hcP).2
  have he := (seed_exponents_ge hP E hm4 he4 hb hCore).2
  have hLlo := (close_minimum_limit_range hc).1
  have hL3 : 3 ≤ L := (by decide : 3 ≤ 1149339649797187947662).trans hLlo
  have hL2 : 2 ≤ L := (by decide : 2 ≤ 3).trans hL3
  have hExists : ∃ p ∈ P \ D, p < L := by
    by_contra! hEvery
    obtain ⟨hCard, _, _, _, _⟩ := available_factors_data hb hc
    have hRoot (p : ℕ) (hp : p ∈ P \ D)
        (hFactors : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ p + 1 → q ∈ D)
        (hSome : ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ≠ 11 ∧ q ∣ p + 1) :
        ∃ r ∈ S, r.Prime ∧ r ≠ 2 ∧ r ≠ 11 ∧ r ∣ p + 1 ∧ L ≤ p := by
      obtain ⟨r, hr, hrPrime, hrTwo, hrEleven, hrDvd⟩ :=
        available_factor_of_supported_successor hP E hm4 he4 hb hc hDP hp hFactors hSome
      exact ⟨r, hr, hrPrime, hrTwo, hrEleven, hrDvd, hEvery p hp⟩
    have hTail := exterior_prod_le_weighted (S := S) (floor := fun _ => L) hP E hL3 hEvery
      (fun _ _ => hL2) hRoot (prime_pure_prod_le hLlo)
    rw [Finset.prod_const, (show S.card = 15 from hCard)] at hTail
    have hWeight := near_weight_eq hb hc hP hDP
    have hAbundance := abundance_eq_of_balance hP E
    have hEq : seedRatio m e * ((R.1 : ℚ) / R.2) * (∏ p ∈ P \ D, W p) = 2 := by
      rw [← hWeight, mul_assoc, mul_comm (∏ p ∈ D, W p), Finset.prod_sdiff hDP, hAbundance]
    have hRatio : 0 ≤ ((R.1 : ℚ) / R.2) := by positivity
    have hTailNonneg : (0 : ℚ) ≤ ∏ p ∈ P \ D, W p :=
      Finset.prod_nonneg fun p _ => zero_le_one.trans (weight_one p)
    have hUpper :=
      mul_le_mul (mul_le_mul_of_nonneg_right (seedRatio_le hm he) hRatio)
        hTail hTailNonneg (mul_nonneg (seedRatio_nonneg _ _) hRatio)
    rw [hEq] at hUpper
    exact (not_lt_of_ge hUpper) (near_minimum_cap hb hc)
  obtain ⟨w, hw, hwHi⟩ := hExists
  have hNE : (P \ D).Nonempty := ⟨w, hw⟩
  let p := (P \ D).min' hNE
  have hp : p ∈ P \ D := (P \ D).min'_mem hNE
  have hpMin (q : ℕ) (hq : q ∈ P \ D) : p ≤ q := (P \ D).min'_le q hq
  exact ⟨p, hp, (hpMin w hw).trans_lt hwHi, hpMin⟩

/-- The least simple prime beyond either close-prime core lies in a finite
catalog that does not depend on the number of exterior primes. -/
theorem near_minimum_cases {n b c : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
    let D := insert c (coreWith2179742219647188991 b)
    ∃ p ∈ P \ D, p < closeMinimumLimit c ∧ p ∈ nearMinimumCandidates b c ∧
      ∀ q ∈ P \ D, p ≤ q := by
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
  let D := insert c (coreWith2179742219647188991 b)
  obtain ⟨hP, E, hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  obtain ⟨_, hc2, hc11⟩ := near_core_data hb hc
  have hcP : c ∈ P := Finset.mem_filter.mpr
    ⟨Finset.mem_erase.mpr ⟨hc2, Nat.mem_primeFactors.mpr
      ⟨prime_of_mem_closePrimes hc, hcD, h.2.ne'⟩⟩, by simpa using hc11⟩
  have hDP : D ⊆ P := Finset.insert_subset hcP hCoreP
  obtain ⟨p, hp, hpHi, hpMin⟩ := near_minimum_lt_of_balance hP E hm4 he4 hb hCoreP hc hcP
  have hpPrime := (hP p (Finset.mem_sdiff.mp hp).1).1
  have hB : 0 < (nearProducts b c).2 := by
    rw [near_products_eq hb hc]
    exact Finset.prod_pos fun x hx => (hP x (hDP hx)).1.pos
  have hWeight := near_weight_eq hb hc hP hDP
  have hpFloor := threshold_lt_of_balance hDP hp hpPrime.pos hB hWeight (abundance_eq_of_balance hP E)
  obtain ⟨a, j, F, ha, _, _, hF, hCard, hShape⟩ :=
    near_minimum_successor_shape hP E hm4 he4 hb hc hDP hp hpMin
      (hpHi.trans_le (close_minimum_limit_range hc).2)
  have hpList := near_minimum_candidate_cases hb hc hpPrime hpFloor hpHi hF hCard ha hShape
  exact ⟨p, hp, hpHi, hpList, hpMin⟩

end OMA.Erdos1052Z11NearMinimumAfterCore45
