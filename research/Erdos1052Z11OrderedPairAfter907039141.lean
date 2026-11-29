import Erdos1052Z11RequiredPairAfter907039141
import Erdos1052Z11FifthAfter907039141
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11OrderedPairAfter907039141

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAt10307263 (coreWith103)
open OMA.Erdos1052Z11CompatibilityAfter10307263 (coreWithTwo)
open OMA.Erdos1052Z11NextUpperAfter453519571 (coreWith453)
open OMA.Erdos1052Z11NextUpperAfter907039141 (coreWith907)
open OMA.Erdos1052Z11FifthAfter907039141 (fifth_cases_of_balance)
open OMA.Erdos1052Z11RequiredPairAfter907039141 (required_pair_of_balance)
open OMA.Erdos1052Z11SourcesAfter10307263
  (targets smallSources largeSourceBound unique_source_cases_of_balance)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts two_mul_le kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open private supported_eleven from Erdos1052Z11UniqueSource862117
open private supported_interval_cases from Erdos1052Z11SieveAfter10307263
open private core_primes from Erdos1052Z11LeastAfter10307263
open private prime77948683 prime87093247 from Erdos1052Z11SourcesAt46137211
open private prime453519571 from Erdos1052Z11FourthAfter453519571
open private prime907039141 from Erdos1052Z11FifthAfter907039141

set_option maxRecDepth 16384

def coreWith959 : Finset ℕ := insert 959512447 coreWith907

/-- In the branch with 907039141 fourth, both of the next two primes are forced in order. -/
theorem ordered_pair_of_balance {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hC : coreWith103 ⊆ P)
    (h779 : 77948683 ∈ P) (h870 : 87093247 ∈ P) (h453 : 453519571 ∈ P)
    (h907 : 907039141 ∈ P)
    (hFourth : ∀ p ∈ P, p ∉ coreWith453 → 907039141 ≤ p) :
    959512447 ∈ P ∧ 1289301463 ∈ P ∧
      (∀ p ∈ P, p ∉ coreWith907 → 959512447 ≤ p) ∧
      (∀ p ∈ P, p ∉ coreWith959 → 1289301463 ≤ p) := by
  obtain ⟨s, hsc, _, _, hsmin⟩ := fifth_cases_of_balance hP E hm4 he4 hC h779 h870 h453 h907 hFourth
  have hsLo : 959512447 ≤ s :=
    (by decide : ∀ q ∈ OMA.Erdos1052Z11FifthAfter907039141.candidates, 959512447 ≤ q) s hsc
  have hFar (p : ℕ) (hp : p ∈ P) (hout : p ∉ coreWith907) : 959512447 ≤ p :=
    hsLo.trans (hsmin p hp hout)
  obtain ⟨h959, h1289⟩ := required_pair_of_balance hP E hm4 he4 hC h779 h870 h453 h907 hFar
  refine ⟨h959, h1289, hFar, ?_⟩
  intro p hp hpout
  have hp907 : p ∉ coreWith907 := fun h => hpout (Finset.mem_insert_of_mem h)
  have hpNe : p ≠ 959512447 := fun h => hpout (Finset.mem_insert.mpr (Or.inl h))
  have hpLo := lt_of_le_of_ne (hFar p hp hp907) hpNe.symm
  by_contra! hpHi
  have hpCore : p ∉ coreWith103 :=
    fun h => hp907 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))))
  have hpNe907 : p ≠ 907039141 := fun h => hp907 (Finset.mem_insert.mpr (Or.inl h))
  have hF := facts hP (supported_eleven (e := e)) E
  have hSourceCut : ∀ c ∈ ({87093247, 77948683} : Finset ℕ),
      c ∈ targets ∧ c ∉ ({11} : Finset ℕ) ∧
      (∀ r ∈ smallSources c, 1289301463 ≤ r) ∧ 1289301463 ≤ largeSourceBound c := by decide +kernel
  have hFactors (c : ℕ) (hc : c.Prime) (hc2 : c ≠ 2) (hc11 : c ≠ 11)
      (hcd : c ∣ p + 1) : c ∈ coreWith103 := by
    have hcP := hF.1 c hc hc2 (by simpa using hc11) p hp hcd
    have hcSmall := two_mul_le hc hc2 (hP p hp).1 (hP p hp).2 hcd
    have hcSet : c ∈ coreWith907 := by
      by_contra hx
      have := hFar c hcP hx
      omega
    by_contra hcOut
    have hcNe907 : c ≠ 907039141 := by
      intro heq
      rw [heq] at hcSmall
      omega
    have hcNe453 : c ≠ 453519571 := by
      intro heq
      subst c
      exact hpNe907 (hF.2.2.1 453519571 hc hc2 (by decide) p hp 907039141 h907 hcd (by decide))
    have hcExtra : c ∈ ({87093247, 77948683} : Finset ℕ) := by
      simpa only [coreWith907, coreWith453, coreWithTwo, Finset.mem_insert, Finset.mem_singleton,
        hcNe907, hcNe453, hcOut, false_or, or_false] using hcSet
    obtain ⟨hcT, hcK, hSrcSmall, hSrcLarge⟩ := hSourceCut c hcExtra
    obtain ⟨r, ⟨hr, hrd, hcase⟩, _⟩ :=
      unique_source_cases_of_balance hP E hm4 he4 hC hcP hcT
    have heq := hF.2.2.1 c hc hc2 hcK p hp r hr hcd hrd
    have hrLo := hcase.elim (hSrcSmall r) (fun h => hSrcLarge.trans h)
    exact (not_le_of_gt hpHi) (heq.symm ▸ hrLo)
  have hmem := supported_interval_cases hP E hm4 he4 hC hp hpCore hFactors
    (by omega) (by omega)
  have hChecked : ∀ r ∈ insert 46137211 OMA.Erdos1052Z11SieveAfter10307263.candidates,
      959512447 < r → 1289301463 ≤ r := by decide
  exact (not_le_of_gt hpHi) (hChecked p hmem hpLo)

/-- The fifth and sixth least simple divisors are 959512447 and 1289301463, directly on n. -/
theorem fifth_and_sixth_divisors {n : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hD : ∀ q ∈ coreWith103, q ∣ n) (h779 : 77948683 ∣ n) (h870 : 87093247 ∣ n)
    (h453 : 453519571 ∣ n) (h907 : 907039141 ∣ n)
    (hFourth : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ n →
      q ∉ coreWith453 → 907039141 ≤ q) :
    959512447 ∣ n ∧ 1289301463 ∣ n ∧
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ n → q ∉ coreWith907 → 959512447 ≤ q) ∧
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ n → q ∉ coreWith959 → 1289301463 ≤ q) := by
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
  obtain ⟨h959, h1289, h5, h6⟩ := ordered_pair_of_balance hP E hm4 he4 hC
    (hmem prime77948683 (by decide) (by decide) h779) (hmem prime87093247 (by decide) (by decide) h870)
    (hmem prime453519571 (by decide) (by decide) h453)
    (hmem prime907039141 (by decide) (by decide) h907) hmin
  refine ⟨hpd h959, hpd h1289, ?_, ?_⟩
  · intro q hq hq2 hq11 hqd hqo
    exact h5 q (hmem hq hq2 hq11 hqd) hqo
  · intro q hq hq2 hq11 hqd hqo
    exact h6 q (hmem hq hq2 hq11 hqd) hqo

end OMA.Erdos1052Z11OrderedPairAfter907039141
