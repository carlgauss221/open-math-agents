import Erdos1052Z11RefinedExteriorPairsAfterCore45
import Erdos1052Z11WeightedExteriorRoots
import Erdos1052Z11PureTailAt600Quintillion
import Erdos1052Z11WeightedCore45Caps
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11WeightedExteriorAfterCore45

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11ExteriorCore45Certificates (seed_exponents_ge)
open OMA.Erdos1052Z11ExteriorSeedBounds (seedRatio seedRatio_nonneg seedRatio_le abundance_eq_of_balance)
open OMA.Erdos1052Z11SecondCoreSieve (secondCandidates second_candidate_cases)
open OMA.Erdos1052Z11Core45FarSieveTable (farCandidates)
open OMA.Erdos1052Z11FarExteriorPairsAfterCore45 (independentPairs)
open OMA.Erdos1052Z11RefinedExteriorPairsAfterCore45
  (cutoffBand refinedPairs refined_pair_cases_of_balance)
open OMA.Erdos1052Z11WeightedExteriorRoots (exterior_prod_le_weighted)
open OMA.Erdos1052Z11PureTailAt600Quintillion (pureTailBound pure_prod_le)
open OMA.Erdos1052Z11WeightedCore45Caps (rootFloor floor_bounds root_floor_cover weighted_cap)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open private supported_eleven from Erdos1052Z11UniqueSource862117
open private five_dvd_seed from Erdos1052Z11SieveAfter10307263
open private sixty_one_dvd_eleven_pow_add_one from Erdos1052Z11Branch223Support
open private free free_data from Erdos1052Z11Core45FarSieveData
open private W B weight_one from Erdos1052Z11Without240283
open private compatible from Erdos1052Z11FarExteriorPairsAfterCore45

set_option maxRecDepth 18000
set_option maxHeartbeats 6500000

/-- Assign each supported exterior root to a core factor with its own lower cutoff. -/
theorem exterior_lt_of_balance {m e b : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hb : b ∈ partners)
    (hCore : coreWith2179742219647188991 b ⊆ P) :
    ∃ p ∈ P \ coreWith2179742219647188991 b, p < 600000000000000000000 := by
  by_contra! hLow
  let C := coreWith2179742219647188991 b
  obtain ⟨hFree, hNoEleven, hCover⟩ := free_data b hb
  obtain ⟨_, _, hUnique, hFive, _, _, _, hSixtyOne⟩ := facts hP (supported_eleven (e := e)) E
  have hRoot (p : ℕ) (hp : p ∈ P \ C)
      (hFactors : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 11 → r ∣ p + 1 → r ∈ C)
      (hSome : ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ 11 ∧ r ∣ p + 1) :
      ∃ r ∈ free b, r.Prime ∧ r ≠ 2 ∧ r ≠ 11 ∧ r ∣ p + 1 ∧ rootFloor b r ≤ p := by
    obtain ⟨hpP, hpOut⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨r, hrP, hr2, hr11, hrD⟩ := hSome
    have hrFree : r ∈ free b := by
      rcases hCover r (hFactors r hrP hr2 hr11 hrD) with rfl | rfl | hrFree | ⟨s, hs, hsD⟩
      · exact (hFive 5 (by decide) (by decide) (by decide) (five_dvd_seed hm4) p hpP hrD).elim
      · exact (hSixtyOne 61 (by decide) (by decide) (by decide)
          (sixty_one_dvd_eleven_pow_add_one he4) p hpP hrD).elim
      · exact hrFree
      · exact (hpOut ((hUnique r hrP hr2 (by simpa using hr11) p hpP s (hCore hs) hrD hsD) ▸ hs)).elim
    by_cases hHi : p < 6700000000000000000000
    · obtain ⟨a, j, d, ha, hd, hEq⟩ :=
        Erdos1052Z11SecondCoreMultiplier.shape_in_multipliers hP E hm4 he4 hb hCore hpP hpOut hFactors hHi
      have hpLo := hLow p hp
      have hpList := second_candidate_cases hb (hP p hpP).1 ha hd hEq
        ((by decide : 58922351164924629224 ≤ 600000000000000000000).trans hpLo) hHi
      obtain ⟨s, hsFree, hsDiv, hsFloor⟩ := root_floor_cover hb hpList hpLo ⟨r, hrFree, hrD⟩
      obtain ⟨hsPrime, hs2⟩ := hP s (hCore (hFree hsFree))
      exact ⟨s, hsFree, hsPrime, hs2, fun eq => hNoEleven (eq ▸ hsFree), hsDiv, hsFloor⟩
    · exact ⟨r, hrFree, hrP, hr2, hr11, hrD,
        (floor_bounds hb r hrFree).2.trans (Nat.le_of_not_gt hHi)⟩
  have hOutside := exterior_prod_le_weighted hP E (by decide : 3 ≤ 600000000000000000000)
    hLow (fun r hr => (floor_bounds hb r hr).1) hRoot pure_prod_le
  obtain ⟨hm, he⟩ := seed_exponents_ge hP E hm4 he4 hb hCore
  have hE := abundance_eq_of_balance hP E
  rw [← Finset.prod_sdiff (f := W) hCore] at hE
  have hUpper : (2 : ℚ) ≤ seedRatio 382 78 * (∏ p ∈ C, W p) *
      ((∏ r ∈ free b, B (rootFloor b r)) * pureTailBound) := by
    rw [← hE]
    have hCorePos : 0 ≤ ∏ p ∈ C, W p :=
      Finset.prod_nonneg fun p _ => zero_le_one.trans (weight_one p)
    have hOutsidePos : 0 ≤ ∏ p ∈ P \ C, W p :=
      Finset.prod_nonneg fun p _ => zero_le_one.trans (weight_one p)
    rw [mul_comm (∏ p ∈ P \ C, W p), ← mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (seedRatio_le hm he) hCorePos) hOutside
      hOutsidePos (mul_nonneg (seedRatio_nonneg _ _) hCorePos)
  exact (not_lt_of_ge hUpper) (weighted_cap hb)

def weightedPairs (b : ℕ) : Finset (ℕ × ℕ) :=
  (refinedPairs b).filter fun pq => pq.1 < 600000000000000000000

private theorem pair_card_by_rows (b : ℕ) :
    (weightedPairs b).card =
      ∑ p ∈ farCandidates b, ((secondCandidates b).filter fun q =>
        (compatible b p q ∧ p < 1149339649797187947662 ∧ q < (cutoffBand p).2) ∧
          p < 600000000000000000000).card := by
  simp only [weightedPairs, refinedPairs, independentPairs, Finset.filter_filter,
    Finset.card_filter, Finset.sum_product]

theorem weighted_pair_counts :
    (weightedPairs 57541523965341613).card = 262 ∧
      (weightedPairs 57541523968855453).card = 218 := by
  rw [pair_card_by_rows, pair_card_by_rows]
  exact ⟨by decide +kernel, by decide +kernel⟩

private theorem balance_of_n_with_core {n b : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
    (∀ p ∈ P, p.Prime ∧ p ≠ 2) ∧
      ((2 ^ padicValNat 2 n + 1) * (1 + 11 ^ n.factorization 11) * ∏ p ∈ P, (p + 1) =
        2 ^ (padicValNat 2 n + 1) * 11 ^ n.factorization 11 * ∏ p ∈ P, p) ∧
      coreWith2179742219647188991 b ⊆ P := by
  have hn := h.2.ne'
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated hn hS
  obtain ⟨hP, E⟩ := kernel_balance_one h (Nat.mem_primeFactors.mpr ⟨by decide, hzn, hn⟩) (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  have hCoreData : ∀ b ∈ partners,
      2 ∉ coreWith2179742219647188991 b ∧ 11 ∉ coreWith2179742219647188991 b := by decide +kernel
  obtain ⟨hTwo, hEleven⟩ := hCoreData b hb
  exact ⟨hP, E, fun r hr =>
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨(fun eq => hTwo (eq ▸ hr)), hCore hr⟩,
      by simpa using (show r ≠ 11 from fun eq => hEleven (eq ▸ hr))⟩⟩

/-- Both 45-prime cores require an exterior simple divisor below the weighted cutoff. -/
theorem exterior_lt {n b : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
    ∃ p ∈ P \ coreWith2179742219647188991 b, p < 600000000000000000000 := by
  obtain ⟨hP, E, hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  exact exterior_lt_of_balance hP E hm4 he4 hb hCoreP

/-- Apply the weighted first cutoff to the finite pair sets of the far profiles. -/
theorem weighted_pair_cases {n b : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let C := coreWith2179742219647188991 b
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
    ∃ p ∈ P \ C, ∃ q ∈ P \ insert p C, (p, q) ∈ weightedPairs b ∧
      (∀ r ∈ P \ C, p ≤ r) ∧ (∀ r ∈ P \ insert p C, q ≤ r) := by
  obtain ⟨hP, E, hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
  have hAbsentP : ∀ c ∈ closePrimes, c ∉ P := by
    intro c hc hcP
    exact hAbsent c hc (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hcP).1))
  obtain ⟨p, hp, q, hq, hPair, _, hFirst, hSecond⟩ :=
    refined_pair_cases_of_balance hP E hm4 he4 hb hCoreP hAbsentP
  obtain ⟨r, hr, hrHi⟩ := exterior_lt_of_balance hP E hm4 he4 hb hCoreP
  exact ⟨p, hp, q, hq, Finset.mem_filter.mpr ⟨hPair, (hFirst r hr).trans_lt hrHi⟩, hFirst, hSecond⟩

end OMA.Erdos1052Z11WeightedExteriorAfterCore45
