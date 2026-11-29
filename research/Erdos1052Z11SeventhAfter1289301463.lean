import Erdos1052Z11NextUpperAfter1289301463
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SeventhAfter1289301463

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAt10307263 (coreWith103)
open OMA.Erdos1052Z11CompatibilityAfter10307263 (coreWithTwo)
open OMA.Erdos1052Z11NextUpperAfter453519571 (coreWith453)
open OMA.Erdos1052Z11NextUpperAfter907039141 (coreWith907)
open OMA.Erdos1052Z11OrderedPairAfter907039141 (coreWith959 ordered_pair_of_balance)
open OMA.Erdos1052Z11NextUpperAfter1289301463 (coreWith1289 impossible_all_further_far)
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

/-- The next prime following 1289301463 in this chain is exactly 1714871047. -/
theorem seventh_of_balance {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hC : coreWith103 ⊆ P)
    (h779 : 77948683 ∈ P) (h870 : 87093247 ∈ P) (h453 : 453519571 ∈ P)
    (h907 : 907039141 ∈ P)
    (hFourth : ∀ p ∈ P, p ∉ coreWith453 → 907039141 ≤ p) :
    1714871047 ∈ P ∧ ∀ p ∈ P, p ∉ coreWith1289 → 1714871047 ≤ p := by
  classical
  obtain ⟨_, _, _, hSixth⟩ := ordered_pair_of_balance hP E hm4 he4 hC h779 h870 h453 h907 hFourth
  have hSmall : ∃ q ∈ P, q ∉ coreWith1289 ∧ q < 1714871048 := by
    by_contra! h
    exact impossible_all_further_far hP E hm4 he4 hC h779 h870 h453 h907 h
  obtain ⟨q, hq, hqout, hqHi⟩ := hSmall
  have hex : ∃ p, p ∈ P ∧ p ∉ coreWith1289 := ⟨q, hq, hqout⟩
  let p := Nat.find hex
  obtain ⟨hp, hpout⟩ := Nat.find_spec hex
  have hmin (r : ℕ) (hr : r ∈ P) (hro : r ∉ coreWith1289) : p ≤ r :=
    Nat.find_min' hex ⟨hr, hro⟩
  have hpHi := (hmin q hq hqout).trans_lt hqHi
  have hp959 : p ∉ coreWith959 := fun h => hpout (Finset.mem_insert_of_mem h)
  have hp907 : p ∉ coreWith907 := fun h => hp959 (Finset.mem_insert_of_mem h)
  have hpNe907 : p ≠ 907039141 := fun h => hp907 (Finset.mem_insert.mpr (Or.inl h))
  have hpNe1289 : p ≠ 1289301463 := fun h => hpout (Finset.mem_insert.mpr (Or.inl h))
  have hpLo := lt_of_le_of_ne (hSixth p hp hp959) hpNe1289.symm
  have hpCore : p ∉ coreWith103 :=
    fun h => hp907 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))))
  have hF := facts hP (supported_eleven (e := e)) E
  have hSourceCut : ∀ c ∈ ({87093247, 77948683} : Finset ℕ),
      c ∈ targets ∧ c ∉ ({11} : Finset ℕ) ∧
      (∀ r ∈ smallSources c, 1714871048 ≤ r) ∧ 1714871048 ≤ largeSourceBound c := by decide +kernel
  have hFactors (c : ℕ) (hc : c.Prime) (hc2 : c ≠ 2) (hc11 : c ≠ 11)
      (hcd : c ∣ p + 1) : c ∈ coreWith103 := by
    have hcP := hF.1 c hc hc2 (by simpa using hc11) p hp hcd
    have hcSmall := two_mul_le hc hc2 (hP p hp).1 (hP p hp).2 hcd
    have hcLt : c < p := by have := hc.two_le; omega
    have hcSet : c ∈ coreWith1289 := by
      by_contra hx
      exact (not_le_of_gt hcLt) (hmin c hcP hx)
    by_contra hcOut
    have hcNe1289 : c ≠ 1289301463 := by
      intro heq
      rw [heq] at hcSmall
      omega
    have hcNe959 : c ≠ 959512447 := by
      intro heq
      rw [heq] at hcSmall
      omega
    have hcNe907 : c ≠ 907039141 := by
      intro heq
      rw [heq] at hcSmall
      omega
    have hcNe453 : c ≠ 453519571 := by
      intro heq
      subst c
      exact hpNe907 (hF.2.2.1 453519571 hc hc2 (by decide) p hp 907039141 h907 hcd (by decide))
    have hcExtra : c ∈ ({87093247, 77948683} : Finset ℕ) := by
      simpa only [coreWith1289, coreWith959, coreWith907, coreWith453, coreWithTwo,
        Finset.mem_insert, Finset.mem_singleton, hcNe1289, hcNe959, hcNe907, hcNe453,
        hcOut, false_or, or_false] using hcSet
    obtain ⟨hcT, hcK, hSrcSmall, hSrcLarge⟩ := hSourceCut c hcExtra
    obtain ⟨r, ⟨hr, hrd, hcase⟩, _⟩ :=
      unique_source_cases_of_balance hP E hm4 he4 hC hcP hcT
    have heq := hF.2.2.1 c hc hc2 hcK p hp r hr hcd hrd
    have hrLo := hcase.elim (hSrcSmall r) (fun h => hSrcLarge.trans h)
    exact (not_le_of_gt hpHi) (heq.symm ▸ hrLo)
  have hmem := supported_interval_cases hP E hm4 he4 hC hp hpCore hFactors
    (by omega) (by omega)
  have hpNe1319 : p ≠ 1319329663 := by
    intro heq
    have hp' : 1319329663 ∈ P := heq ▸ hp
    have h103 : 10307263 ∈ P := hC (by decide)
    have eq := hF.2.2.1 10307263 (hP 10307263 h103).1 (by decide) (by decide)
      1319329663 hp' 453519571 h453 (by decide) (by decide)
    exact (by decide : 1319329663 ≠ 453519571) eq
  have hChecked : ∀ r ∈ insert 46137211 OMA.Erdos1052Z11SieveAfter10307263.candidates,
      1289301463 < r → r < 1714871048 → r ≠ 1319329663 → r = 1714871047 := by decide
  have heq := hChecked p hmem hpLo hpHi hpNe1319
  change p ∈ P at hp
  rw [heq] at hp hmin
  exact ⟨hp, hmin⟩

/-- The seventh least simple divisor is 1714871047, directly on n. -/
theorem seventh_divisor {n : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hD : ∀ q ∈ coreWith103, q ∣ n) (h779 : 77948683 ∣ n) (h870 : 87093247 ∣ n)
    (h453 : 453519571 ∣ n) (h907 : 907039141 ∣ n)
    (hFourth : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ n →
      q ∉ coreWith453 → 907039141 ≤ q) :
    1714871047 ∣ n ∧
      ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ n → q ∉ coreWith1289 → 1714871047 ≤ q := by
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
  obtain ⟨h1714, h7⟩ := seventh_of_balance hP E hm4 he4 hC
    (hmem prime77948683 (by decide) (by decide) h779) (hmem prime87093247 (by decide) (by decide) h870)
    (hmem prime453519571 (by decide) (by decide) h453)
    (hmem prime907039141 (by decide) (by decide) h907) hmin
  refine ⟨hpd h1714, ?_⟩
  intro q hq hq2 hq11 hqd hqo
  exact h7 q (hmem hq hq2 hq11 hqd) hqo

end OMA.Erdos1052Z11SeventhAfter1289301463
