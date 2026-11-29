import Erdos1052Z11RequiredPairAfter1714871047
import Erdos1052Z11SieveAfter1714871047
import Erdos1052Z11ThirdDivisorAfter87093247
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11OrderedPairAfter1714871047

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAt10307263 (coreWith103)
open OMA.Erdos1052Z11CompatibilityAfter10307263 (coreWithTwo)
open OMA.Erdos1052Z11NextUpperAfter453519571 (coreWith453)
open OMA.Erdos1052Z11NextUpperAfter907039141 (coreWith907)
open OMA.Erdos1052Z11OrderedPairAfter907039141 (coreWith959)
open OMA.Erdos1052Z11NextUpperAfter1289301463 (coreWith1289)
open OMA.Erdos1052Z11SeventhAfter1289301463 (seventh_of_balance)
open OMA.Erdos1052Z11RequiredPairAfter1714871047 (coreWith1714 required_pair_of_balance)
open OMA.Erdos1052Z11SieveAfter1714871047 (interval_cases_of_balance)
open OMA.Erdos1052Z11SourcesAfter10307263
  (targets smallSources largeSourceBound unique_source_cases_of_balance)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts two_mul_le kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open private supported_eleven from Erdos1052Z11UniqueSource862117
open private not_dvd_succ_of_four_mul from Erdos1052Z11ThirdDivisorAfter87093247
open private core_primes from Erdos1052Z11LeastAfter10307263
open private prime77948683 prime87093247 from Erdos1052Z11SourcesAt46137211
open private prime453519571 from Erdos1052Z11FourthAfter453519571
open private prime907039141 from Erdos1052Z11FifthAfter907039141

set_option maxRecDepth 16384

def coreWith2147 : Finset ℕ := insert 2147477503 coreWith1714

/-- The eighth and ninth exterior primes are 2147477503 and 2147483647, in order. -/
theorem ordered_pair_of_balance {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hC : coreWith103 ⊆ P)
    (h779 : 77948683 ∈ P) (h870 : 87093247 ∈ P) (h453 : 453519571 ∈ P)
    (h907 : 907039141 ∈ P)
    (hFourth : ∀ p ∈ P, p ∉ coreWith453 → 907039141 ≤ p) :
    2147477503 ∈ P ∧ 2147483647 ∈ P ∧
      (∀ p ∈ P, p ∉ coreWith1714 → 2147477503 ≤ p) ∧
      (∀ p ∈ P, p ∉ coreWith2147 → 2147483647 ≤ p) := by
  obtain ⟨_, hSeventh⟩ := seventh_of_balance hP E hm4 he4 hC h779 h870 h453 h907 hFourth
  have hFloor (p : ℕ) (hp : p ∈ P) (hout : p ∉ coreWith1714) : 1714871047 < p := by
    have ho : p ∉ coreWith1289 := fun h => hout (Finset.mem_insert_of_mem h)
    have hne : 1714871047 ≠ p := fun h => hout (Finset.mem_insert.mpr (Or.inl h.symm))
    exact lt_of_le_of_ne (hSeventh p hp ho) hne
  obtain ⟨hA, hM⟩ := required_pair_of_balance hP E hm4 he4 hC h779 h870 h453 h907 hFloor
  have hF := facts hP (supported_eleven (e := e)) E
  have hSourceCut : ∀ c ∈ ({87093247, 77948683} : Finset ℕ),
      c ∈ targets ∧ c ∉ ({11} : Finset ℕ) ∧
      (∀ r ∈ smallSources c, 2147483648 ≤ r) ∧ 2147483648 ≤ largeSourceBound c := by
    decide +kernel
  have hCases (p : ℕ) (hp : p ∈ P) (hpout : p ∉ coreWith1714) (hpHi : p < 2147483648) :
      p = 2147477503 ∨ p = 2147483647 := by
    have hpCore : p ∉ coreWith103 := fun h => hpout
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem h)))))))
    have hFactors (c : ℕ) (hc : c.Prime) (hc2 : c ≠ 2) (hc11 : c ≠ 11)
        (hcd : c ∣ p + 1) : c ∈ coreWith103 := by
      have hcP := hF.1 c hc hc2 (by simpa using hc11) p hp hcd
      have hcSmall := two_mul_le hc hc2 (hP p hp).1 (hP p hp).2 hcd
      have hcSet : c ∈ coreWith1714 := by
        by_contra hx
        have hcLo := hFloor c hcP hx
        omega
      by_contra hcOut
      have hcNe1714 : c ≠ 1714871047 := by
        intro heq
        omega
      have hcNe1289 : c ≠ 1289301463 := by
        intro heq
        omega
      have hcNe959 : c ≠ 959512447 := by
        rintro rfl
        exact not_dvd_succ_of_four_mul (hP p hp).1 (hP p hp).2 hc hc2 (by omega)
          (Nat.not_prime_of_dvd_of_lt (by decide : 3593 ∣ 1919024893) (by decide) (by decide)) hcd
      have hcNe907 : c ≠ 907039141 := by
        rintro rfl
        exact not_dvd_succ_of_four_mul (hP p hp).1 (hP p hp).2 hc hc2 (by omega)
          (Nat.not_prime_of_dvd_of_lt (by decide : 43 ∣ 1814078281) (by decide) (by decide)) hcd
      have hcNe453 : c ≠ 453519571 := by
        rintro rfl
        have heq := hF.2.2.1 453519571 hc hc2 (by decide) p hp 907039141 h907 hcd (by decide)
        exact hpout (heq.symm ▸ (by decide : 907039141 ∈ coreWith1714))
      have hcExtra : c ∈ ({87093247, 77948683} : Finset ℕ) := by
        simpa only [coreWith1714, coreWith1289, coreWith959, coreWith907, coreWith453, coreWithTwo,
          Finset.mem_insert, Finset.mem_singleton, hcNe1714, hcNe1289, hcNe959, hcNe907, hcNe453,
          hcOut, false_or, or_false] using hcSet
      obtain ⟨hcT, hcK, hSrcSmall, hSrcLarge⟩ := hSourceCut c hcExtra
      obtain ⟨r, ⟨hr, hrd, hcase⟩, _⟩ :=
        unique_source_cases_of_balance hP E hm4 he4 hC hcP hcT
      have heq := hF.2.2.1 c hc hc2 hcK p hp r hr hcd hrd
      have hrLo := hcase.elim (hSrcSmall r) (fun h => hSrcLarge.trans h)
      exact (not_le_of_gt hpHi) (heq.symm ▸ hrLo)
    exact interval_cases_of_balance hP E hm4 he4 hC hp hpCore hFactors (hFloor p hp hpout) hpHi
  refine ⟨hA, hM, ?_, ?_⟩
  · intro p hp hout
    by_cases hhi : p < 2147483648
    · rcases hCases p hp hout hhi with rfl | rfl <;> decide
    · omega
  · intro p hp hout
    have hout' : p ∉ coreWith1714 := fun h => hout (Finset.mem_insert_of_mem h)
    by_cases hhi : p < 2147483648
    · rcases hCases p hp hout' hhi with rfl | rfl
      · exact (hout (Finset.mem_insert_self _ _)).elim
      · exact le_rfl
    · omega

/-- The ordered pair of least exterior simple divisors, directly on n. -/
theorem ordered_pair_divisors {n : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hD : ∀ q ∈ coreWith103, q ∣ n) (h779 : 77948683 ∣ n) (h870 : 87093247 ∣ n)
    (h453 : 453519571 ∣ n) (h907 : 907039141 ∣ n)
    (hFourth : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ n →
      q ∉ coreWith453 → 907039141 ≤ q) :
    2147477503 ∣ n ∧ 2147483647 ∣ n ∧
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ n → q ∉ coreWith1714 → 2147477503 ≤ q) ∧
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ n → q ∉ coreWith2147 → 2147483647 ≤ q) := by
  have hn := h.2.ne'
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated hn hS
  obtain ⟨hP, E⟩ := kernel_balance_one h
    (Nat.mem_primeFactors.mpr ⟨by decide, hzn, hn⟩) (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
  have hmem {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp11 : p ≠ 11) (hd : p ∣ n) : p ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hp2, Nat.mem_primeFactors.mpr ⟨hp, hd, hn⟩⟩,
      by simpa using hp11⟩
  have hpd {p : ℕ} (hp : p ∈ P) : p ∣ n :=
    Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1)
  have hC : coreWith103 ⊆ P := by
    intro q hq
    obtain ⟨hqPrime, hq2, hq11⟩ := core_primes q hq
    exact hmem hqPrime hq2 hq11 (hD q hq)
  have hmin (q : ℕ) (hq : q ∈ P) (hqo : q ∉ coreWith453) : 907039141 ≤ q := by
    have hq11 : q ≠ 11 := by simpa using (Finset.mem_filter.mp hq).2
    exact hFourth q (hP q hq).1 (hP q hq).2 hq11 (hpd hq) hqo
  obtain ⟨hA, hM, h8, h9⟩ := ordered_pair_of_balance hP E hm4 he4 hC
    (hmem prime77948683 (by decide) (by decide) h779) (hmem prime87093247 (by decide) (by decide) h870)
    (hmem prime453519571 (by decide) (by decide) h453)
    (hmem prime907039141 (by decide) (by decide) h907) hmin
  exact ⟨hpd hA, hpd hM, fun q hq hq2 hq11 hqd => h8 q (hmem hq hq2 hq11 hqd),
    fun q hq hq2 hq11 hqd => h9 q (hmem hq hq2 hq11 hqd)⟩

end OMA.Erdos1052Z11OrderedPairAfter1714871047
