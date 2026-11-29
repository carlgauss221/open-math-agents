import Erdos1052Z11RequiredAfter738197503
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NextAfter738197503

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAt10307263 (coreWith103)
open OMA.Erdos1052Z11CompatibilityAfter10307263 (coreWithTwo)
open OMA.Erdos1052Z11NextUpperAfter453519571 (coreWith453)
open OMA.Erdos1052Z11SieveAfter738197503 (coreWith738 small_cases_of_balance)
open OMA.Erdos1052Z11RequiredAfter738197503 (required_pair_of_balance)
open OMA.Erdos1052Z11CloseFourth907039141 (fourth_divisor)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open private core_primes from Erdos1052Z11LeastAfter10307263
open private prime77948683 prime87093247 from Erdos1052Z11SourcesAt46137211
open private prime453519571 from Erdos1052Z11FourthAfter453519571
open private prime907039141 from Erdos1052Z11FifthAfter907039141

set_option maxRecDepth 16384

def coreWith959 : Finset ℕ := insert 959512447 coreWith738

theorem next_cases_of_balance {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hC : coreWith103 ⊆ P)
    (h779 : 77948683 ∈ P) (h870 : 87093247 ∈ P) (h453 : 453519571 ∈ P)
    (hFourth : ∀ p ∈ P, p ∉ coreWith453 → 738197503 ≤ p) :
    (907039141 ∈ P ∧ ∀ p ∈ P, p ∉ coreWith738 → 907039141 ≤ p) ∨
    (907039141 ∉ P ∧ 959512447 ∈ P ∧ 1289301463 ∈ P ∧
      (∀ p ∈ P, p ∉ coreWith738 → 959512447 ≤ p) ∧
      (∀ p ∈ P, p ∉ coreWith959 → 1289301463 ≤ p)) := by
  have hCases {p : ℕ} (hp : p ∈ P) (hout : p ∉ coreWith738) (hHi : p ≤ 1289301463) :
      p = 907039141 ∨ p = 959512447 ∨ p = 1289301463 :=
    small_cases_of_balance hP E hm4 he4 hC h779 h870 h453 hFourth hp hout hHi
  by_cases h907 : 907039141 ∈ P
  · left
    refine ⟨h907, ?_⟩
    intro p hp hout
    by_cases hHi : p ≤ 1289301463
    · rcases hCases hp hout hHi with rfl | rfl | rfl <;> decide
    · omega
  · right
    have hFar (p : ℕ) (hp : p ∈ P) (hout : p ∉ coreWith738) : 738197504 ≤ p := by
      have hlo := hFourth p hp (fun h => hout (Finset.mem_insert_of_mem h))
      have hne : p ≠ 738197503 := fun h => hout (Finset.mem_insert.mpr (Or.inl h))
      omega
    obtain ⟨h959, h1289⟩ := required_pair_of_balance hP E hm4 he4 hC h779 h870 h453 h907 hFar
    refine ⟨h907, h959, h1289, ?_, ?_⟩
    · intro p hp hout
      by_cases hHi : p ≤ 1289301463
      · rcases hCases hp hout hHi with rfl | rfl | rfl
        · exact (h907 hp).elim
        · exact le_rfl
        · decide
      · omega
    · intro p hp hout
      have hout' : p ∉ coreWith738 := fun h => hout (Finset.mem_insert_of_mem h)
      by_cases hHi : p ≤ 1289301463
      · rcases hCases hp hout' hHi with rfl | rfl | rfl
        · exact (h907 hp).elim
        · exact (hout (Finset.mem_insert_self _ _)).elim
        · exact le_rfl
      · omega

/-- After the third divisor 453519571 and fourth divisor 738197503, the next
least divisor is 907039141 or the ordered pair 959512447, 1289301463. -/
theorem next_divisors {n : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hD : ∀ q ∈ coreWith103, q ∣ n) (h779 : 77948683 ∣ n) (h870 : 87093247 ∣ n)
    (h453 : 453519571 ∣ n)
    (hThird : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ n →
      q ∉ coreWithTwo → 453519571 ≤ q) :
    (907039141 ∣ n ∧
      ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ n → q ∉ coreWith738 → 907039141 ≤ q) ∨
    (¬ 907039141 ∣ n ∧ 959512447 ∣ n ∧ 1289301463 ∣ n ∧
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ n → q ∉ coreWith738 → 959512447 ≤ q) ∧
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ n → q ∉ coreWith959 → 1289301463 ≤ q)) := by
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
  obtain ⟨_, _, _, hFourth⟩ := fourth_divisor h hS hm4 he4 hD h779 h870 h453 hThird
  have hFloor (q : ℕ) (hq : q ∈ P) (hqo : q ∉ coreWith453) : 738197503 ≤ q := by
    have hq11 : q ≠ 11 := by simpa using (Finset.mem_filter.mp hq).2
    exact hFourth q (hP q hq).1 (hP q hq).2 hq11 (hpd hq) hqo
  rcases next_cases_of_balance hP E hm4 he4 hC
    (hmem prime77948683 (by decide) (by decide) h779)
    (hmem prime87093247 (by decide) (by decide) h870)
    (hmem prime453519571 (by decide) (by decide) h453) hFloor with
    ⟨h907, h5⟩ | ⟨h907, h959, h1289, h5, h6⟩
  · exact Or.inl ⟨hpd h907, fun q hq hq2 hq11 hqd => h5 q (hmem hq hq2 hq11 hqd)⟩
  · exact Or.inr ⟨fun hd => h907 (hmem prime907039141 (by decide) (by decide) hd),
      hpd h959, hpd h1289, fun q hq hq2 hq11 hqd => h5 q (hmem hq hq2 hq11 hqd),
      fun q hq hq2 hq11 hqd => h6 q (hmem hq hq2 hq11 hqd)⟩

end OMA.Erdos1052Z11NextAfter738197503
