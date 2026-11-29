import Erdos1052Z11FarExteriorPairsAfterCore45
import Erdos1052Z11ExteriorAbundanceWithPureBound
import Erdos1052Z11PureSuccessorsAtSupplyingPair
import Erdos1052Z11SupplyingPairCaps
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11ExcludeSupplyingPairAfterCore45

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11ExteriorCore45Certificates (seed_exponents_ge)
open OMA.Erdos1052Z11ExteriorSeedBounds (seedRatio seedRatio_nonneg seedRatio_le abundance_eq_of_balance)
open OMA.Erdos1052Z11PureSuccessorTail (tailDelta pure_successor_prod_le)
open OMA.Erdos1052Z11FarExteriorPairsAfterCore45
  (independentPairs far_pair_cases_of_balance)
open OMA.Erdos1052Z11SuppliesFirstSieve (pairCandidates)
open OMA.Erdos1052Z11ExteriorAbundanceWithPureBound (exterior_prod_le_with_pure_bound)
open OMA.Erdos1052Z11PureSuccessorsAtSupplyingPair (finitePureCandidates mem_finitePureCandidates)
open OMA.Erdos1052Z11SupplyingPairCaps (extendedCore available_count tailDelta_lt_one abundance_cap)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one B_nonneg one_add_le_B)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open private W B weight_one from Erdos1052Z11Without240283

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

/-- Combine the finite pure-successor sieve with the geometric bound beyond its window. -/
private theorem pure_prod_bound (R : Finset ℕ)
    (hR : ∀ p ∈ R, p.Prime ∧ 1149339649797187947662 ≤ p)
    (hShape : ∀ p ∈ R, ∃ a j : ℕ, p + 1 = 2 ^ a * 11 ^ j) :
    (∏ p ∈ R, B p) ≤
      (∏ r ∈ finitePureCandidates, B r) * (1 / (1 - tailDelta 100000000000000000000000 23)) := by
  let small := R.filter (fun p => p < 100000000000000000000000)
  let large := R.filter (fun p => ¬ p < 100000000000000000000000)
  have hSub : small ⊆ finitePureCandidates := by
    intro p hp
    obtain ⟨hpR, hpHi⟩ := Finset.mem_filter.mp hp
    obtain ⟨hPrime, hpLo⟩ := hR p hpR
    exact mem_finitePureCandidates hPrime hpLo hpHi (hShape p hpR)
  have hFiniteLo : ∀ r ∈ finitePureCandidates, 2 ≤ r := by decide +kernel
  have hSmall : (∏ p ∈ small, B p) ≤ ∏ r ∈ finitePureCandidates, B r :=
    Finset.prod_le_prod_of_subset_of_one_le hSub
      (fun r hr => B_nonneg ((by decide : 1 ≤ 2).trans (hFiniteLo r (hSub hr))))
      (fun r hr _ => (weight_one r).trans (one_add_le_B (hFiniteLo r hr)))
  have hLarge : (∏ p ∈ large, B p) ≤ 1 / (1 - tailDelta 100000000000000000000000 23) :=
    pure_successor_prod_le (by decide) (fun _ hp => Nat.le_of_not_gt (Finset.mem_filter.mp hp).2)
      (fun p hp => hShape p (Finset.mem_filter.mp hp).1) tailDelta_lt_one
  have hLargePos : 0 ≤ ∏ p ∈ large, B p :=
    Finset.prod_nonneg fun p hp => B_nonneg (by
      have h := (hR p (Finset.mem_filter.mp hp).1).2
      omega)
  have hFinitePos : 0 ≤ ∏ p ∈ finitePureCandidates, B p :=
    Finset.prod_nonneg fun p hp => B_nonneg ((by decide : 1 ≤ 2).trans (hFiniteLo p hp))
  rw [← Finset.prod_filter_mul_prod_filter_not R (fun p => p < 100000000000000000000000) B]
  exact mul_le_mul hSmall hLarge hLargePos hFinitePos

/-- The extended core has insufficient abundance if every remaining simple prime exceeds q. -/
theorem supplying_pair_contradiction_of_balance {m e b : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hb : b ∈ partners)
    (hCore : coreWith2179742219647188991 b ⊆ P)
    (hExt : extendedCore b ⊆ P)
    (hFloor : ∀ p ∈ P \ extendedCore b, 1149339649797187947662 ≤ p) : False := by
  obtain ⟨hm, he⟩ := seed_exponents_ge hP E hm4 he4 hb hCore
  have hOutside := exterior_prod_le_with_pure_bound hP E hExt (by decide) hFloor pure_prod_bound
  rw [available_count hb] at hOutside
  have hE := abundance_eq_of_balance hP E
  rw [← Finset.prod_sdiff (f := W) hExt] at hE
  have hUpper : (2 : ℚ) ≤ seedRatio 382 78 * (∏ r ∈ extendedCore b, W r) *
      (B 1149339649797187947662 ^ 16 *
        ((∏ r ∈ finitePureCandidates, B r) * (1 / (1 - tailDelta 100000000000000000000000 23)))) := by
    rw [← hE]
    have hCorePos : 0 ≤ ∏ r ∈ extendedCore b, W r :=
      Finset.prod_nonneg fun r _ => zero_le_one.trans (weight_one r)
    have hOutsidePos : 0 ≤ ∏ r ∈ P \ extendedCore b, W r :=
      Finset.prod_nonneg fun r _ => zero_le_one.trans (weight_one r)
    rw [mul_comm (∏ r ∈ P \ extendedCore b, W r), ← mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (seedRatio_le hm he) hCorePos) hOutside
      hOutsidePos (mul_nonneg (seedRatio_nonneg _ _) hCorePos)
  exact (not_lt_of_ge hUpper) (abundance_cap hb)

/-- The unique pair supplying the first exterior prime is excluded in both far profiles. -/
theorem independent_pair_cases_of_balance {m e b : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hb : b ∈ partners)
    (hCore : coreWith2179742219647188991 b ⊆ P)
    (hAbsent : ∀ c ∈ closePrimes, c ∉ P) :
    let C := coreWith2179742219647188991 b
    ∃ p ∈ P \ C, ∃ q ∈ P \ insert p C, (p, q) ∈ independentPairs b ∧
      (∀ r ∈ P \ C, p ≤ r) ∧ (∀ r ∈ P \ insert p C, q ≤ r) := by
  obtain ⟨p, hp, q, hq, hPair, hFirst, hSecond⟩ :=
    far_pair_cases_of_balance hP E hm4 he4 hb hCore hAbsent
  refine ⟨p, hp, q, hq, ?_, hFirst, hSecond⟩
  rcases Finset.mem_union.mp (show (p,q) ∈ independentPairs b ∪ pairCandidates b from hPair)
      with hIndependent | hSupplying
  · exact hIndependent
  · obtain ⟨rfl, rfl⟩ := (show p = 574669824898593973831 ∧ q = 1149339649797187947661 by
      simpa [pairCandidates] using hSupplying)
    have hExt : extendedCore b ⊆ P := Finset.insert_subset (Finset.mem_sdiff.mp hq).1
      (Finset.insert_subset (Finset.mem_sdiff.mp hp).1 hCore)
    have hFloor : ∀ r ∈ P \ extendedCore b, 1149339649797187947662 ≤ r := by
      intro r hr
      obtain ⟨hrP, hrOut⟩ := Finset.mem_sdiff.mp hr
      have hrSmall : r ∉ insert 574669824898593973831 (coreWith2179742219647188991 b) :=
        fun h => hrOut (Finset.mem_insert_of_mem h)
      have hrNe : r ≠ 1149339649797187947661 :=
        fun eq => hrOut (Finset.mem_insert.mpr (Or.inl eq))
      exact Nat.succ_le_of_lt (lt_of_le_of_ne (hSecond _ (Finset.mem_sdiff.mpr ⟨hrP, hrSmall⟩)) hrNe.symm)
    exact (supplying_pair_contradiction_of_balance hP E hm4 he4 hb hCore hExt hFloor).elim

/-- In both profiles with the close primes absent, the two least exterior primes
are among the independent pairs. -/
theorem independent_pair_cases {n b : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let C := coreWith2179742219647188991 b
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
    ∃ p ∈ P \ C, ∃ q ∈ P \ insert p C, (p, q) ∈ independentPairs b ∧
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
  exact independent_pair_cases_of_balance hP E hm4 he4 hb hCoreP hAbsentP

end OMA.Erdos1052Z11ExcludeSupplyingPairAfterCore45
