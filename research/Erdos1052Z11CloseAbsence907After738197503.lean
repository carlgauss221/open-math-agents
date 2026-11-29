import Erdos1052Z11NextAfter738197503
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11CloseAbsence907After738197503

open OMA.Erdos1052Z11DivisorsAt10307263 (coreWith103)
open OMA.Erdos1052Z11CompatibilityAfter10307263 (coreWithTwo)
open OMA.Erdos1052Z11NextUpperAfter453519571 (coreWith453)
open OMA.Erdos1052Z11SieveAfter738197503 (coreWith738)
open OMA.Erdos1052Z11CloseFourth907039141 (fourth_divisor)
open OMA.Erdos1052Z11RequiredAfter738197503 (impossible_of_balance)
open OMA.Erdos1052Z11NextAfter738197503 (next_divisors)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open private core_primes from Erdos1052Z11LeastAfter10307263
open private prime77948683 prime87093247 from Erdos1052Z11SourcesAt46137211
open private prime453519571 from Erdos1052Z11FourthAfter453519571

set_option maxRecDepth 16384

theorem absence_impossible {n : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hD : ∀ q ∈ coreWith103, q ∣ n) (h779 : 77948683 ∣ n) (h870 : 87093247 ∣ n)
    (h453 : 453519571 ∣ n)
    (hThird : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ n →
      q ∉ coreWithTwo → 453519571 ≤ q)
    (hNo907 : ¬ 907039141 ∣ n) : False := by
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
  have hFar (q : ℕ) (hq : q ∈ P) (hqo : q ∉ coreWith738) : 738197504 ≤ q := by
    have hq11 : q ≠ 11 := by simpa using (Finset.mem_filter.mp hq).2
    have hne : q ≠ 738197503 := fun heq => hqo (Finset.mem_insert.mpr (Or.inl heq))
    have hOut : q ∉ coreWith453 := fun hc => hqo (Finset.mem_insert_of_mem hc)
    have hlo := hFourth q (hP q hq).1 (hP q hq).2 hq11 (hpd hq) hOut
    exact Nat.succ_le_of_lt (lt_of_le_of_ne hlo hne.symm)
  exact impossible_of_balance hP E hm4 he4 hC
    (hmem prime77948683 (by decide) (by decide) h779)
    (hmem prime87093247 (by decide) (by decide) h870)
    (hmem prime453519571 (by decide) (by decide) h453)
    (fun hp => hNo907 (hpd hp)) hFar

/-- With 453519571 third, the fifth exterior simple divisor is 907039141. -/
theorem fifth_divisor {n : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hD : ∀ q ∈ coreWith103, q ∣ n) (h779 : 77948683 ∣ n) (h870 : 87093247 ∣ n)
    (h453 : 453519571 ∣ n)
    (hThird : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ n →
      q ∉ coreWithTwo → 453519571 ≤ q) :
    907039141 ∣ n ∧
      ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ n → q ∉ coreWith738 → 907039141 ≤ q := by
  rcases next_divisors h hS hm4 he4 hD h779 h870 h453 hThird with hFifth | ⟨hNo907, _⟩
  · exact hFifth
  · exact (absence_impossible h hS hm4 he4 hD h779 h870 h453 hThird hNo907).elim

end OMA.Erdos1052Z11CloseAbsence907After738197503
