import Erdos1052Z11ExcludeSupplyingPairAfterCore45
import Erdos1052Z11ExteriorCapWithPureBound
import Erdos1052Z11FinitePureTailAtLargeFloor
import Erdos1052Z11RefinedCore45Caps
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11RefinedExteriorPairsAfterCore45

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11ExteriorCore45Certificates (available_count seed_exponents_ge)
open OMA.Erdos1052Z11ExteriorPaths (availableCoreFactors)
open OMA.Erdos1052Z11Core45FarSieveTable (farCandidates)
open OMA.Erdos1052Z11SecondCoreSieve (secondCandidates)
open OMA.Erdos1052Z11FarExteriorPairsAfterCore45 (independentPairs)
open OMA.Erdos1052Z11ExcludeSupplyingPairAfterCore45 (independent_pair_cases_of_balance)
open OMA.Erdos1052Z11FinitePureTailAtLargeFloor (pure_prod_le)
open OMA.Erdos1052Z11RefinedCore45Caps (bands first_cap second_cap)
open OMA.Erdos1052Z11ExteriorCapWithPureBound
  (exists_exterior_lt_of_pure_cap exists_exterior_after_insert_lt_of_pure_cap)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open private compatible from Erdos1052Z11FarExteriorPairsAfterCore45

set_option maxRecDepth 18000
set_option maxHeartbeats 6500000

/-- The lower bound for the first prime and the corresponding upper bound for the second. -/
def cutoffBand (p : ℕ) : ℕ × ℕ :=
  if 333000000000000000000 ≤ p then (333000000000000000000, 1149339649797187947662)
  else if 100000000000000000000 ≤ p then (100000000000000000000, 1400000000000000000000)
  else if 69000000000000000000 ≤ p then (69000000000000000000, 1600000000000000000000)
  else (58922351164924629223, 1700000000000000000000)

private theorem band_mem_and_floor {p : ℕ} (hp : 58922351164924629223 ≤ p) :
    cutoffBand p ∈ bands ∧ (cutoffBand p).1 ≤ p := by
  unfold cutoffBand
  split_ifs <;> exact ⟨by decide, by assumption⟩

private theorem band_bounds (p : ℕ) :
    0 < (cutoffBand p).1 ∧ 1149339649797187947662 ≤ (cutoffBand p).2 ∧
      (cutoffBand p).2 ≤ 1700000000000000000000 := by
  unfold cutoffBand
  split_ifs <;> decide

def refinedPairs (b : ℕ) : Finset (ℕ × ℕ) :=
  (independentPairs b).filter fun pq =>
    pq.1 < 1149339649797187947662 ∧ pq.2 < (cutoffBand pq.1).2

private theorem refined_card_by_rows (b : ℕ) :
    (refinedPairs b).card =
      ∑ p ∈ farCandidates b, ((secondCandidates b).filter fun q =>
        compatible b p q ∧ p < 1149339649797187947662 ∧ q < (cutoffBand p).2).card := by
  simp only [refinedPairs, independentPairs, Finset.filter_filter, Finset.card_filter, Finset.sum_product]

/-- The sizes of the two pair sets after applying the stricter cutoffs. -/
theorem refined_pair_counts :
    (refinedPairs 57541523965341613).card = 272 ∧
      (refinedPairs 57541523968855453).card = 228 := by
  rw [refined_card_by_rows, refined_card_by_rows]
  exact ⟨by decide +kernel, by decide +kernel⟩

/-- In either 45-prime core there is an exterior prime below the new first cutoff. -/
theorem first_exterior_lt_of_balance {m e b : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hb : b ∈ partners)
    (hCore : coreWith2179742219647188991 b ⊆ P) :
    ∃ p ∈ P \ coreWith2179742219647188991 b, p < 1149339649797187947662 := by
  obtain ⟨hm, he⟩ := seed_exponents_ge hP E hm4 he4 hb hCore
  have hCap := first_cap hb
  rw [← available_count b hb] at hCap
  exact exists_exterior_lt_of_pure_cap hP E hCore hm he (by decide)
    (pure_prod_le (L := 1149339649797187947662) le_rfl) hCap

/-- Apply the more precise first and second cutoffs to the ordered pairs. -/
theorem refined_pair_cases_of_balance {m e b : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hb : b ∈ partners)
    (hCore : coreWith2179742219647188991 b ⊆ P)
    (hAbsent : ∀ c ∈ closePrimes, c ∉ P) :
    let C := coreWith2179742219647188991 b
    ∃ p ∈ P \ C, ∃ q ∈ P \ insert p C, (p, q) ∈ refinedPairs b ∧
      q < 1700000000000000000000 ∧
      (∀ r ∈ P \ C, p ≤ r) ∧ (∀ r ∈ P \ insert p C, q ≤ r) := by
  obtain ⟨p, hp, q, hq, hPair, hFirst, hSecond⟩ :=
    independent_pair_cases_of_balance hP E hm4 he4 hb hCore hAbsent
  obtain ⟨r, hr, hrHi⟩ := first_exterior_lt_of_balance hP E hm4 he4 hb hCore
  have hpHi := (hFirst r hr).trans_lt hrHi
  have hpList : p ∈ farCandidates b :=
    (Finset.mem_product.mp (Finset.mem_filter.mp hPair).1).1
  have hFloor : ∀ b ∈ partners, ∀ p ∈ farCandidates b, 58922351164924629223 ≤ p := by
    decide +kernel
  obtain ⟨hbMem, hpFloor⟩ := band_mem_and_floor (hFloor b hb p hpList)
  obtain ⟨hLo, hLower, hUpper⟩ := band_bounds p
  obtain ⟨hm, he⟩ := seed_exponents_ge hP E hm4 he4 hb hCore
  obtain ⟨hpP, hpOut⟩ := Finset.mem_sdiff.mp hp
  have hN : (availableCoreFactors (coreWith2179742219647188991 b)).card + 1 ≤ 18 := by
    rw [available_count b hb]
  obtain ⟨s, hs, hsHi⟩ := exists_exterior_after_insert_lt_of_pure_cap
    hP E hCore hpP hpOut hLo hpFloor hN hm he ((by decide : 3 ≤ 1149339649797187947662).trans hLower)
    (pure_prod_le hLower) (second_cap hb hbMem)
  have hqHi := (hSecond s hs).trans_lt hsHi
  exact ⟨p, hp, q, hq, Finset.mem_filter.mpr ⟨hPair, hpHi, hqHi⟩,
    hqHi.trans_le hUpper, hFirst, hSecond⟩

/-- Both sharper exterior cutoffs apply to the simple prime divisors of n. -/
theorem refined_pair_cases {n b : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let C := coreWith2179742219647188991 b
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
    ∃ p ∈ P \ C, ∃ q ∈ P \ insert p C, (p, q) ∈ refinedPairs b ∧
      q < 1700000000000000000000 ∧
      (∀ r ∈ P \ C, p ≤ r) ∧ (∀ r ∈ P \ insert p C, q ≤ r) := by
  have hn := h.2.ne'
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated hn hS
  obtain ⟨hP, E⟩ := kernel_balance_one h (Nat.mem_primeFactors.mpr ⟨by decide, hzn, hn⟩) (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
  have hCoreData : ∀ b ∈ partners,
      2 ∉ coreWith2179742219647188991 b ∧ 11 ∉ coreWith2179742219647188991 b := by decide +kernel
  obtain ⟨hTwo, hEleven⟩ := hCoreData b hb
  have hCoreP : coreWith2179742219647188991 b ⊆ P := fun r hr =>
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨(fun eq => hTwo (eq ▸ hr)), hCore hr⟩,
      by simpa using (show r ≠ 11 from fun eq => hEleven (eq ▸ hr))⟩
  have hAbsentP : ∀ c ∈ closePrimes, c ∉ P := by
    intro c hc hcP
    exact hAbsent c hc (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hcP).1))
  exact refined_pair_cases_of_balance hP E hm4 he4 hb hCoreP hAbsentP

end OMA.Erdos1052Z11RefinedExteriorPairsAfterCore45
