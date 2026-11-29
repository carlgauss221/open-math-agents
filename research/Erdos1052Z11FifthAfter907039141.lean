import Erdos1052Z11NextUpperAfter907039141
import Erdos1052Z11FourthAfter453519571
import Erdos1052Z11LeastAfter10307263
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FifthAfter907039141

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAt10307263 (coreWith103)
open OMA.Erdos1052Z11CompatibilityAfter10307263 (coreWithTwo)
open OMA.Erdos1052Z11NextUpperAfter453519571 (coreWith453)
open OMA.Erdos1052Z11NextUpperAfter907039141 (coreWith907 impossible_all_further_far)
open private prime19813 prime453519571 from Erdos1052Z11FourthAfter453519571
open OMA.Erdos1052Z11SourcesAfter10307263
  (targets smallSources largeSourceBound unique_source_cases_of_balance)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts two_mul_le kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open private supported_eleven from Erdos1052Z11UniqueSource862117
open private supported_interval_cases from Erdos1052Z11SieveAfter10307263
open private core_primes from Erdos1052Z11LeastAfter10307263
open private prime77948683 prime87093247 from Erdos1052Z11SourcesAt46137211
open private prime_of_lucas_list from Erdos1052PrimeIndexCertificates

set_option maxRecDepth 16384

def candidates : Finset ℕ := {959512447, 1289301463}

/-- With 907039141 fourth, the next exterior prime is 959512447 or 1289301463. -/
theorem fifth_cases_of_balance {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hC : coreWith103 ⊆ P)
    (h779 : 77948683 ∈ P) (h870 : 87093247 ∈ P) (h453 : 453519571 ∈ P)
    (h907 : 907039141 ∈ P)
    (hFourth : ∀ p ∈ P, p ∉ coreWith453 → 907039141 ≤ p) :
    ∃ p ∈ candidates, p ∈ P ∧ p ∉ coreWith907 ∧ ∀ q ∈ P, q ∉ coreWith907 → p ≤ q := by
  classical
  have hSmall : ∃ q ∈ P, q ∉ coreWith907 ∧ q < 1289301464 := by
    by_contra! h
    exact impossible_all_further_far hP E hm4 he4 hC h779 h870 h453 h907 h
  obtain ⟨q, hq, hqout, hqHi⟩ := hSmall
  have hex : ∃ p, p ∈ P ∧ p ∉ coreWith907 := ⟨q, hq, hqout⟩
  let p := Nat.find hex
  obtain ⟨hp, hpout⟩ := Nat.find_spec hex
  have hmin (r : ℕ) (hr : r ∈ P) (hro : r ∉ coreWith907) : p ≤ r :=
    Nat.find_min' hex ⟨hr, hro⟩
  have hpHi := (hmin q hq hqout).trans_lt hqHi
  have hp453 : p ∉ coreWith453 := fun h => hpout (Finset.mem_insert_of_mem h)
  have hpNe : p ≠ 907039141 := fun h => hpout (Finset.mem_insert.mpr (Or.inl h))
  have hpLo := lt_of_le_of_ne (hFourth p hp hp453) hpNe.symm
  have hpCore : p ∉ coreWith103 :=
    fun h => hp453 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)))
  have hF := facts hP (supported_eleven (e := e)) E
  have hSourceCut : ∀ c ∈ ({87093247, 77948683} : Finset ℕ),
      c ∈ targets ∧ c ∉ ({11} : Finset ℕ) ∧
      (∀ r ∈ smallSources c, 1289301464 ≤ r) ∧ 1289301464 ≤ largeSourceBound c := by decide +kernel
  have hFactors (c : ℕ) (hc : c.Prime) (hc2 : c ≠ 2) (hc11 : c ≠ 11)
      (hcd : c ∣ p + 1) : c ∈ coreWith103 := by
    have hcP := hF.1 c hc hc2 (by simpa using hc11) p hp hcd
    have hcSmall := two_mul_le hc hc2 (hP p hp).1 (hP p hp).2 hcd
    have hcLt : c < p := by have := hc.two_le; omega
    have hcSet : c ∈ coreWith907 := by
      by_contra hx
      exact (not_le_of_gt hcLt) (hmin c hcP hx)
    by_contra hcOut
    have hcNe907 : c ≠ 907039141 := by
      intro heq
      rw [heq] at hcSmall
      omega
    have hcNe453 : c ≠ 453519571 := by
      intro heq
      subst c
      exact hpNe (hF.2.2.1 453519571 hc hc2 (by decide) p hp 907039141 h907 hcd (by decide))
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
    (by omega) (hpHi.trans (by decide))
  have hChecked : ∀ r ∈ insert 46137211 OMA.Erdos1052Z11SieveAfter10307263.candidates,
      907039141 < r → r < 1289301464 → r ∈ candidates := by decide
  exact ⟨p, hChecked p hmem hpLo hpHi, hp, hpout, hmin⟩

private theorem prime907039141 : Nat.Prime 907039141 := by
  apply prime_of_lucas_list (a := 2) (fuel := 30) (by decide)
    [2, 2, 3, 5, 7, 109, 19813] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime19813 | norm_num

/-- If 907039141 is fourth, the two alternatives for the fifth hold on n. -/
theorem fifth_divisor_cases {n : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hD : ∀ q ∈ coreWith103, q ∣ n) (h779 : 77948683 ∣ n) (h870 : 87093247 ∣ n)
    (h453 : 453519571 ∣ n) (h907 : 907039141 ∣ n)
    (hFourth : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ n →
      q ∉ coreWith453 → 907039141 ≤ q) :
    ∃ p ∈ candidates, p.Prime ∧ p ∣ n ∧ p ∉ coreWith907 ∧
      ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ n → q ∉ coreWith907 → p ≤ q := by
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
  obtain ⟨p, hpc, hp, hpo, hnext⟩ := fifth_cases_of_balance hP E hm4 he4 hC
    (hmem prime77948683 (by decide) (by decide) h779) (hmem prime87093247 (by decide) (by decide) h870)
    (hmem prime453519571 (by decide) (by decide) h453)
    (hmem prime907039141 (by decide) (by decide) h907) hmin
  refine ⟨p, hpc, (hP p hp).1, hpd hp, hpo, ?_⟩
  intro q hq hq2 hq11 hqd hqo
  exact hnext q (hmem hq hq2 hq11 hqd) hqo

end OMA.Erdos1052Z11FifthAfter907039141
