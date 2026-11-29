import Erdos1052Z11OrderedPairAfter1714871047
import Erdos1052Z11WeightedLeavesThroughTwelve
import Erdos1052Z11Fourth738197503After453519571
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11CloseFourth907039141

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAt10307263 (coreWith103)
open OMA.Erdos1052Z11CompatibilityAfter10307263 (coreWithTwo)
open OMA.Erdos1052Z11NextUpperAfter453519571 (coreWith453)
open OMA.Erdos1052Z11RequiredPairAfter1714871047 (coreWith1714)
open OMA.Erdos1052Z11OrderedPairAfter1714871047 (ordered_pair_of_balance)
open OMA.Erdos1052Z11WeightedLeavesThroughTwelve (tailBound leaf_product)
open OMA.Erdos1052Z11Fourth738197503After453519571 (fourth_divisor_of_no_907039141)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open private abundance_bound leafCap from Erdos1052Z11RequiredPairAfter1714871047
open private core_primes from Erdos1052Z11LeastAfter10307263
open private prime77948683 prime87093247 from Erdos1052Z11SourcesAt46137211
open private prime453519571 from Erdos1052Z11FourthAfter453519571
open private prime907039141 from Erdos1052Z11FifthAfter907039141

set_option maxRecDepth 20000
set_option maxHeartbeats 4500000

private theorem abundance_cap :
    (1 + 1 / (2 : ℚ) ^ 99) * (1 + 1 / (11 : ℚ) ^ 19) * leafCap false false tailBound <
      (19999999999 : ℚ) / 10000000000 := by
  decide +kernel

/-- The fourth simple prime 907039141 is incompatible with the balance. -/
theorem impossible_fourth_of_balance {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hC : coreWith103 ⊆ P)
    (h779 : 77948683 ∈ P) (h870 : 87093247 ∈ P) (h453 : 453519571 ∈ P)
    (h907 : 907039141 ∈ P)
    (hFourth : ∀ p ∈ P, p ∉ coreWith453 → 907039141 ≤ p) : False := by
  obtain ⟨_, _, h8, _⟩ := ordered_pair_of_balance hP E hm4 he4 hC h779 h870 h453 h907 hFourth
  have hFar (p : ℕ) (hp : p ∈ P) (hout : p ∉ coreWith1714) : 1714871048 ≤ p :=
    (by decide : 1714871048 ≤ 2147477503).trans (h8 p hp hout)
  have hLower := abundance_bound false false hP E hm4 he4 hC h779 h870 h453 h907 hFar
    (by simp) (by simp) tailBound (by decide +kernel) (@leaf_product)
  exact (not_lt_of_ge hLower) (abundance_cap.trans (by norm_num))

/-- The same contradiction for the prime divisors of n. -/
theorem impossible_fourth_divisor {n : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hD : ∀ q ∈ coreWith103, q ∣ n) (h779 : 77948683 ∣ n) (h870 : 87093247 ∣ n)
    (h453 : 453519571 ∣ n) (h907 : 907039141 ∣ n)
    (hFourth : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ n →
      q ∉ coreWith453 → 907039141 ≤ q) : False := by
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
  exact impossible_fourth_of_balance hP E hm4 he4 hC
    (hmem prime77948683 (by decide) (by decide) h779)
    (hmem prime87093247 (by decide) (by decide) h870)
    (hmem prime453519571 (by decide) (by decide) h453)
    (hmem prime907039141 (by decide) (by decide) h907) hmin

/-- With 453519571 third, 738197503 is the fourth exterior simple divisor. -/
theorem fourth_divisor {n : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hD : ∀ q ∈ coreWith103, q ∣ n) (h779 : 77948683 ∣ n) (h870 : 87093247 ∣ n)
    (h453 : 453519571 ∣ n)
    (hThird : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ n →
      q ∉ coreWithTwo → 453519571 ≤ q) :
    (738197503 : ℕ).Prime ∧ 738197503 ∣ n ∧ 738197503 ∉ coreWith453 ∧
      ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ n → q ∉ coreWith453 → 738197503 ≤ q :=
  fourth_divisor_of_no_907039141 h hS hm4 he4 hD h779 h870 h453 hThird
    (impossible_fourth_divisor h hS hm4 he4 hD h779 h870 h453)

end OMA.Erdos1052Z11CloseFourth907039141
