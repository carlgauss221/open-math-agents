import Erdos1052Z11SourceSupportAtCore33
import Erdos1052Z11WideAssignedSourcesAfterCore33
import Erdos1052Z11AssignedSource959512447
import Erdos1052Z11DivisorsAfterCore33
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11UniqueSourcesAtCore33

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAt10307263 (coreWith103)
open OMA.Erdos1052Z11CompatibilityAfter10307263 (coreWithTwo)
open OMA.Erdos1052Z11AfterMissing1714871047 (coreThroughTwelfth ordered_divisors_and_cutoff)
open OMA.Erdos1052Z11DivisorsAfterCore33 (coreThroughTwelfth_primes coreWith16240345087And27437936767)
open OMA.Erdos1052Z11SourceSupportAtCore33
  (minimal_factor_of_bounded_source unique_simple_source_of_mod_four)
open OMA.Erdos1052Z11WideAssignedSourcesAfterCore33
open OMA.Erdos1052Z11AssignedSource959512447 (assigned_source959512447_cases)
open OMA.Erdos1052Z11CloseFourth907039141 (fourth_divisor)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open private prime16240345087 prime27437936767 from Erdos1052Z11DivisorsAfterCore33
open private prime_of_lucas_list from Erdos1052PrimeIndexCertificates
open private lower_bound_of_extension from Erdos1052Z11After676147At493567Third

set_option maxRecDepth 20000
set_option maxHeartbeats 3500000

def sourceTargets : Finset ℕ := {959512447, 1289301463, 2147477503, 2147483647}

def sourceExceptions : ℕ → Finset ℕ
  | 959512447 => {168874190671, 675496762687}
  | 1289301463 => {165030587263}
  | 2147477503 => {6047296648447, 70368542818303}
  | 2147483647 => {519691042573, 45732811746511, 96757023199231}
  | _ => ∅

private def cofactorLimit (c : ℕ) : ℕ := if c = 959512447 then 2662 else 32768

def sourceCutoff (c : ℕ) : ℕ := 2 * c * cofactorLimit c - 1

private theorem assigned_cases {c p : ℕ} (hc : c ∈ sourceTargets)
    (hp : p.Prime) (hp2 : p ≠ 2) (hd : c ∣ p + 1)
    (hmin : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({11} : Finset ℕ) → q ∣ p + 1 → c ≤ q) :
    p ∈ sourceExceptions c ∨ sourceCutoff c ≤ p := by
  simp only [sourceTargets, Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl | rfl | rfl
  · simpa only [sourceExceptions, Finset.mem_insert, Finset.mem_singleton, or_assoc,
      show sourceCutoff 959512447 = 5108444267827 by decide]
      using assigned_source959512447_cases hp hp2 hd hmin
  · simpa only [sourceExceptions, Finset.mem_singleton,
      show sourceCutoff 1289301463 = 84495660679167 by decide]
      using assigned_source1289301463_cases hp hp2 hd hmin
  · simpa only [sourceExceptions, Finset.mem_insert, Finset.mem_singleton, or_assoc,
      show sourceCutoff 2147477503 = 140737085636607 by decide]
      using assigned_source2147477503_cases hp hp2 hd hmin
  · simpa only [sourceExceptions, Finset.mem_insert, Finset.mem_singleton, or_assoc,
      show sourceCutoff 2147483647 = 140737488289791 by decide]
      using assigned_source2147483647_cases hp hp2 hd hmin

/-- The arithmetic windows apply to every simple supplier in the 33-prime core. -/
theorem source_cases_of_balance {m e c p : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hCore : coreThroughTwelfth ⊆ P)
    (hc : c ∈ sourceTargets) (hp : p ∈ P) (hd : c ∣ p + 1) :
    p ∈ sourceExceptions c ∨ sourceCutoff c ≤ p := by
  by_cases hLarge : sourceCutoff c ≤ p
  · exact Or.inr hLarge
  have hIn : sourceTargets ⊆ coreThroughTwelfth := by decide
  have hNoCore : ∀ c ∈ sourceTargets, ∀ p ∈ coreThroughTwelfth, ¬ c ∣ p + 1 := by decide +kernel
  have hWindow : ∀ c ∈ sourceTargets, cofactorLimit c ≤ 228223 := by decide
  have hpOut : p ∉ coreThroughTwelfth := fun h => hNoCore c hc p h hd
  have hMin := minimal_factor_of_bounded_source hP E hm4 he4 hCore (hCore (hIn hc)) hp hpOut hd
    (hWindow c hc) (lt_of_not_ge hLarge)
  exact assigned_cases hc (hP p hp).1 (hP p hp).2 hd hMin

/-- Every target has a unique simple supplier with the stated exceptions or cutoff. -/
theorem unique_source_of_balance {m e c : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hCore : coreThroughTwelfth ⊆ P)
    (hc : c ∈ sourceTargets) :
    ∃! p, p ∈ P ∧ c ∣ p + 1 ∧ (p ∈ sourceExceptions c ∨ sourceCutoff c ≤ p) := by
  have hIn : sourceTargets ⊆ coreThroughTwelfth := by decide
  have hFacts : ∀ c ∈ sourceTargets, c ≠ 11 ∧ c % 4 = 3 := by decide
  obtain ⟨p, ⟨hp, hd⟩, hu⟩ := unique_simple_source_of_mod_four hP E (hCore (hIn hc))
    (hFacts c hc).1 (hFacts c hc).2 (by omega) (by omega)
  exact ⟨p, ⟨hp, hd, source_cases_of_balance hP E hm4 he4 hCore hc hp hd⟩,
    fun q hq => hu q ⟨hq.1, hq.2.1⟩⟩

def coreWithSmall1289301463Source : Finset ℕ :=
  insert 165030587263 coreWith16240345087And27437936767

private theorem prime213217813 : (213217813 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 28) (by decide)
    [2, 2, 3, 3, 3, 1974239] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private theorem prime165030587263 : (165030587263 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 3) (fuel := 38) (by decide)
    [2, 3, 3, 43, 213217813] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact prime213217813 | norm_num

/-- The unique sources on n and the product cutoff after the small source of 1289301463. -/
theorem sources_and_cutoff {n : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hD : ∀ q ∈ coreWith103, q ∣ n) (h779 : 77948683 ∣ n) (h870 : 87093247 ∣ n)
    (h453 : 453519571 ∣ n)
    (hThird : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ n →
      q ∉ coreWithTwo → 453519571 ≤ q)
    (hNo1714 : ¬ 1714871047 ∣ n) :
    (∀ c ∈ sourceTargets, ∃! p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ≠ 11 ∧ p ∣ n ∧ c ∣ p + 1 ∧
      (p ∈ sourceExceptions c ∨ sourceCutoff c ≤ p)) ∧
    (16240345087 ∣ n → 27437936767 ∣ n → 165030587263 ∣ n →
      ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 11 → p ∣ n →
        p ∉ coreWithSmall1289301463Source → 946965165806 ≤ p) := by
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
  obtain ⟨h738, _, _, _⟩ := fourth_divisor h hS hm4 he4 hD h779 h870 h453 hThird
  have hD33 := (ordered_divisors_and_cutoff h hS hm4 he4 hD h779 h870 h453 hThird hNo1714).2.1
  have hCore : coreThroughTwelfth ⊆ P := by
    intro q hq
    obtain ⟨hqPrime, hq2, hq11⟩ := coreThroughTwelfth_primes h738 hq
    exact hmem hqPrime hq2 hq11 (hD33 q hq)
  constructor
  · intro c hc
    obtain ⟨s, ⟨hsP, hsd, hCases⟩, hu⟩ := unique_source_of_balance hP E hm4 he4 hCore hc
    have hs11 : s ≠ 11 := by simpa using (Finset.mem_filter.mp hsP).2
    refine ⟨s, ⟨(hP s hsP).1, (hP s hsP).2, hs11, hpd hsP, hsd, hCases⟩, ?_⟩
    intro q hq
    obtain ⟨hqPrime, hq2, hq11, hqn, hqd, hqC⟩ := hq
    exact hu q ⟨hmem hqPrime hq2 hq11 hqn, hqd, hqC⟩
  · intro h1624 h2743 h165 p hp hp2 hp11 hd hout
    have hExtra : coreWithSmall1289301463Source ⊆ P :=
      Finset.insert_subset (hmem prime165030587263 (by decide) (by decide) h165)
        (Finset.insert_subset (hmem prime27437936767 (by decide) (by decide) h2743)
          (Finset.insert_subset (hmem prime16240345087 (by decide) (by decide) h1624) hCore))
    exact lower_bound_of_extension hP E hExtra (by decide +kernel) (hmem hp hp2 hp11 hd) hout

end OMA.Erdos1052Z11UniqueSourcesAtCore33
