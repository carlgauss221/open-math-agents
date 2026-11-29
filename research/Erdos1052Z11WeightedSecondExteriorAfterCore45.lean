import Erdos1052Z11WeightedExteriorAfterCore45
import Erdos1052Z11FarRootsAfterFirst
import Erdos1052Z11PureTailAt900Quintillion
import Erdos1052Z11WeightedFarSecondCaps
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11WeightedSecondExteriorAfterCore45

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11ExteriorCore45Certificates (seed_exponents_ge)
open OMA.Erdos1052Z11ExteriorSeedBounds (seedRatio seedRatio_nonneg seedRatio_le abundance_eq_of_balance)
open OMA.Erdos1052Z11Core45FarSieveTable (farCandidates)
open OMA.Erdos1052Z11SecondCoreSieve (secondCandidates)
open OMA.Erdos1052Z11FarExteriorPairsAfterCore45 (independentPairs)
open OMA.Erdos1052Z11WeightedExteriorAfterCore45 (weighted_pair_cases)
open OMA.Erdos1052Z11WeightedExteriorRoots (exterior_prod_le_weighted)
open OMA.Erdos1052Z11FarRootsAfterFirst
  (farFirsts availableAfter factor_mem_available_after root_mem_candidates_after)
open OMA.Erdos1052Z11PureTailAt900Quintillion (pureTailBound pure_prod_le)
open OMA.Erdos1052Z11WeightedFarSecondCaps
  (rootFloorAfter floor_bounds_after root_floor_cover_after weighted_cap_after)
open private free free_data from Erdos1052Z11Core45FarSieveData
open private W B weight_one from Erdos1052Z11Without240283
open private compatible from Erdos1052Z11FarExteriorPairsAfterCore45
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 19000
set_option maxHeartbeats 7000000

/-- The weighted bound at the enlarged core gives a uniform second-prime cutoff. -/
theorem second_exterior_lt_of_balance {m e b p : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ r ∈ P, r)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hb : b ∈ partners)
    (hCore : coreWith2179742219647188991 b ⊆ P)
    (hpP : p ∈ P) (hpList : p ∈ farFirsts b) :
    ∃ q ∈ P \ insert p (coreWith2179742219647188991 b), q < 900000000000000000000 := by
  by_contra! hLow
  let C := insert p (coreWith2179742219647188991 b)
  have hC : C ⊆ P := Finset.insert_subset hpP hCore
  obtain ⟨hFree, hNoEleven, _⟩ := free_data b hb
  have hpNe11 : p ≠ 11 := by
    have hCheck : ∀ b ∈ partners, 11 ∉ farFirsts b := by decide +kernel
    exact fun eq => hCheck b hb (eq ▸ hpList)
  have hAvailable (r : ℕ) (hr : r ∈ availableAfter b p) : r.Prime ∧ r ≠ 2 ∧ r ≠ 11 := by
    rcases Finset.mem_insert.mp hr with hEq | hr
    · rw [hEq]
      exact ⟨(hP p hpP).1, (hP p hpP).2, hpNe11⟩
    · have hrFree := (Finset.mem_filter.mp hr).1
      obtain ⟨hrP, hr2⟩ := hP r (hCore (hFree hrFree))
      exact ⟨hrP, hr2, fun eq => hNoEleven (eq ▸ hrFree)⟩
  have hRoot (q : ℕ) (hq : q ∈ P \ C)
      (hFactors : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 11 → r ∣ q + 1 → r ∈ C)
      (hSome : ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ 11 ∧ r ∣ q + 1) :
      ∃ r ∈ availableAfter b p, r.Prime ∧ r ≠ 2 ∧ r ≠ 11 ∧ r ∣ q + 1 ∧ rootFloorAfter b p r ≤ q := by
    obtain ⟨hqP, hqOut⟩ := Finset.mem_sdiff.mp hq
    obtain ⟨r, hrPrime, hr2, hr11, hrDiv⟩ := hSome
    have hr := factor_mem_available_after hP E hm4 he4 hb hCore hpP hqP hqOut
      hrPrime hr2 hr11 hrDiv (hFactors r hrPrime hr2 hr11 hrDiv)
    by_cases hqHi : q < 6700000000000000000000
    · have hqList := root_mem_candidates_after hP E hm4 he4 hb hCore hpP hpList hqP hqOut
        hFactors (hLow q hq) hqHi
      obtain ⟨s, hs, hsDiv, hsFloor⟩ :=
        root_floor_cover_after hb hpList hqList (hLow q hq) ⟨r, hr, hrDiv⟩
      obtain ⟨hsPrime, hs2, hs11⟩ := hAvailable s hs
      exact ⟨s, hs, hsPrime, hs2, hs11, hsDiv, hsFloor⟩
    · exact ⟨r, hr, hrPrime, hr2, hr11, hrDiv,
        (floor_bounds_after hb hpList r hr).2.trans (Nat.le_of_not_gt hqHi)⟩
  have hOutside := exterior_prod_le_weighted hP E (by decide : 3 ≤ 900000000000000000000)
    hLow (fun r hr => (floor_bounds_after hb hpList r hr).1) hRoot pure_prod_le
  obtain ⟨hm, he⟩ := seed_exponents_ge hP E hm4 he4 hb hCore
  have hE := abundance_eq_of_balance hP E
  rw [← Finset.prod_sdiff (f := W) hC] at hE
  have hUpper : (2 : ℚ) ≤ seedRatio 382 78 * (∏ r ∈ C, W r) *
      ((∏ r ∈ availableAfter b p, B (rootFloorAfter b p r)) * pureTailBound) := by
    rw [← hE]
    have hCorePos : 0 ≤ ∏ r ∈ C, W r :=
      Finset.prod_nonneg fun r _ => zero_le_one.trans (weight_one r)
    have hOutsidePos : 0 ≤ ∏ r ∈ P \ C, W r :=
      Finset.prod_nonneg fun r _ => zero_le_one.trans (weight_one r)
    rw [mul_comm (∏ r ∈ P \ C, W r), ← mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (seedRatio_le hm he) hCorePos) hOutside
      hOutsidePos (mul_nonneg (seedRatio_nonneg _ _) hCorePos)
  exact (not_lt_of_ge hUpper) (weighted_cap_after hb hpList)

def weightedSecondPairs (b : ℕ) : Finset (ℕ × ℕ) :=
  (independentPairs b).filter fun pq => pq.1 < 600000000000000000000 ∧ pq.2 < 900000000000000000000

private theorem pair_card_by_rows (b : ℕ) :
    (weightedSecondPairs b).card =
      ∑ p ∈ farCandidates b, ((secondCandidates b).filter fun q =>
        compatible b p q ∧ p < 600000000000000000000 ∧ q < 900000000000000000000).card := by
  simp only [weightedSecondPairs, independentPairs, Finset.filter_filter,
    Finset.card_filter, Finset.sum_product]

theorem weighted_second_pair_counts :
    (weightedSecondPairs 57541523965341613).card = 177 ∧
      (weightedSecondPairs 57541523968855453).card = 142 := by
  rw [pair_card_by_rows, pair_card_by_rows]
  exact ⟨by decide +kernel, by decide +kernel⟩

/-- Apply the weighted second cutoff to the two ordered exterior minima of n. -/
theorem weighted_second_pair_cases {n b : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let C := coreWith2179742219647188991 b
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
    ∃ p ∈ P \ C, ∃ q ∈ P \ insert p C, (p, q) ∈ weightedSecondPairs b ∧
      q < 900000000000000000000 ∧
      (∀ r ∈ P \ C, p ≤ r) ∧ (∀ r ∈ P \ insert p C, q ≤ r) := by
  obtain ⟨p, hp, q, hq, hPair, hFirst, hSecond⟩ :=
    weighted_pair_cases h hS hm4 he4 hb hCore hAbsent
  obtain ⟨hRefined, hpHi⟩ := Finset.mem_filter.mp hPair
  have hIndependent : (p,q) ∈ independentPairs b := (Finset.mem_filter.mp hRefined).1
  have hpCandidates : p ∈ farCandidates b :=
    (Finset.mem_product.mp (Finset.mem_filter.mp hIndependent).1).1
  have hpList : p ∈ farFirsts b := Finset.mem_filter.mpr ⟨hpCandidates, hpHi⟩
  obtain ⟨hP, E, hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  obtain ⟨r, hr, hrHi⟩ := second_exterior_lt_of_balance hP E hm4 he4 hb hCoreP
    (Finset.mem_sdiff.mp hp).1 hpList
  have hqHi := (hSecond r hr).trans_lt hrHi
  exact ⟨p, hp, q, hq, Finset.mem_filter.mpr ⟨hIndependent, hpHi, hqHi⟩, hqHi, hFirst, hSecond⟩

end OMA.Erdos1052Z11WeightedSecondExteriorAfterCore45
