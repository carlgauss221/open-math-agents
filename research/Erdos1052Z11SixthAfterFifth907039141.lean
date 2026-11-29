import Erdos1052Z11CloseAbsence907After738197503
import Erdos1052Z11SieveAfterFifth907039141
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SixthAfterFifth907039141

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAt10307263 (coreWith103)
open OMA.Erdos1052Z11CompatibilityAfter10307263 (coreWithTwo)
open OMA.Erdos1052Z11NextUpperAfter453519571 (coreWith453)
open OMA.Erdos1052Z11SieveAfter738197503 (coreWith738)
open OMA.Erdos1052Z11SieveAfterFifth907039141 (coreWithFifth coreWithSixth)
open OMA.Erdos1052Z11RequiredAfter738197503 (sixth_and_required_primes_of_balance)
open OMA.Erdos1052Z11CloseFourth907039141 (fourth_divisor)
open OMA.Erdos1052Z11CloseAbsence907After738197503 (fifth_divisor)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open private core_primes from Erdos1052Z11LeastAfter10307263
open private prime77948683 prime87093247 from Erdos1052Z11SourcesAt46137211
open private prime453519571 from Erdos1052Z11FourthAfter453519571
open private prime907039141 from Erdos1052Z11FifthAfter907039141

set_option maxRecDepth 16384

def coreWithSeventh (r : ℕ) : Finset ℕ := insert 1714871047 (coreWithSixth r)
def coreWithEighth (r : ℕ) : Finset ℕ := insert 2147477503 (coreWithSeventh r)

/-- The sixth divisor and the three following divisors when one sixth candidate is absent. -/
theorem continuation_of_balance {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hC : coreWith103 ⊆ P)
    (h779 : 77948683 ∈ P) (h870 : 87093247 ∈ P) (h453 : 453519571 ∈ P)
    (h907 : 907039141 ∈ P)
    (hFourth : ∀ p ∈ P, p ∉ coreWith453 → 738197503 ≤ p) :
    ∃ r, (r = 959512447 ∨ r = 1289301463) ∧ r ∈ P ∧
      (∀ p ∈ P, p ∉ coreWithFifth → r ≤ p) ∧
      ((959512447 ∉ P ∨ 1289301463 ∉ P) →
        1714871047 ∈ P ∧ 2147477503 ∈ P ∧ 2147483647 ∈ P ∧
        (∀ p ∈ P, p ∉ coreWithSixth r → 1714871047 ≤ p) ∧
        (∀ p ∈ P, p ∉ coreWithSeventh r → 2147477503 ≤ p) ∧
        (∀ p ∈ P, p ∉ coreWithEighth r → 2147483647 ≤ p)) := by
  have hFar (q : ℕ) (hq : q ∈ P) (hqo : q ∉ coreWith738) : 738197504 ≤ q := by
    have hne : q ≠ 738197503 := fun heq => hqo (Finset.mem_insert.mpr (Or.inl heq))
    have hout : q ∉ coreWith453 := fun hc => hqo (Finset.mem_insert_of_mem hc)
    exact Nat.succ_le_of_lt (lt_of_le_of_ne (hFourth q hq hout) hne.symm)
  obtain ⟨hAtLeast, hRequired⟩ :=
    sixth_and_required_primes_of_balance hP E hm4 he4 hC h779 h870 h453 hFar
  let r := if 959512447 ∈ P then 959512447 else 1289301463
  have hr : r = 959512447 ∨ r = 1289301463 := by
    dsimp [r]
    split_ifs <;> simp
  have hrMem : r ∈ P := by
    dsimp [r]
    split_ifs with h
    · exact h
    · exact hAtLeast.resolve_left h
  have hrLe : r ≤ 1289301463 :=
    hr.elim (fun heq => heq.symm ▸ (by decide : 959512447 ≤ 1289301463))
      (fun heq => heq.symm ▸ (le_rfl : 1289301463 ≤ 1289301463))
  refine ⟨r, hr, hrMem, ?_, ?_⟩
  · intro p hp hout
    have hout' : p ∉ coreWith738 := fun h => hout (Finset.mem_insert_of_mem h)
    by_cases hHi : p ≤ 1289301463
    · rcases OMA.Erdos1052Z11SieveAfter738197503.small_cases_of_balance
        hP E hm4 he4 hC h779 h870 h453 hFourth hp hout' hHi with rfl | rfl | rfl
      · exact (hout (Finset.mem_insert_self _ _)).elim
      · simp [r, hp]
      · exact hrLe
    · exact hrLe.trans (Nat.le_of_lt (lt_of_not_ge hHi))
  · intro hEither
    have hProfile :
        (r = 959512447 ∧ 1289301463 ∉ P) ∨ (r = 1289301463 ∧ 959512447 ∉ P) := by
      by_cases h959 : 959512447 ∈ P
      · exact Or.inl ⟨by simp [r, h959], hEither.resolve_left (fun h => h h959)⟩
      · exact Or.inr ⟨by simp [r, h959], h959⟩
    have hCases {p : ℕ} (hp : p ∈ P) (hout : p ∉ coreWithSixth r) (hHi : p ≤ 2147483647) :
        p = 1714871047 ∨ p = 2147477503 ∨ p = 2147483647 :=
      OMA.Erdos1052Z11SieveAfterFifth907039141.small_cases_of_balance
        hP E hm4 he4 hC h779 h870 h453 hFourth h907 hProfile hp hout hHi
    have hSet := hRequired hEither
    refine ⟨hSet 1714871047 (by decide), hSet 2147477503 (by decide),
      hSet 2147483647 (by decide), ?_, ?_, ?_⟩
    · intro p hp hout
      by_cases hHi : p ≤ 2147483647
      · rcases hCases hp hout hHi with rfl | rfl | rfl <;> decide
      · omega
    · intro p hp hout
      have hx : p ∉ coreWithSixth r := fun h => hout (Finset.mem_insert_of_mem h)
      by_cases hHi : p ≤ 2147483647
      · rcases hCases hp hx hHi with rfl | rfl | rfl
        · exact (hout (Finset.mem_insert_self _ _)).elim
        · exact le_rfl
        · decide
      · omega
    · intro p hp hout
      have hx : p ∉ coreWithSixth r := fun h =>
        hout (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
      by_cases hHi : p ≤ 2147483647
      · rcases hCases hp hx hHi with rfl | rfl | rfl
        · exact (hout (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))).elim
        · exact (hout (Finset.mem_insert_self _ _)).elim
        · exact le_rfl
      · omega

/-- The sixth and conditional seventh through ninth exterior simple divisors, directly on n. -/
theorem continuation_divisors {n : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hD : ∀ q ∈ coreWith103, q ∣ n) (h779 : 77948683 ∣ n) (h870 : 87093247 ∣ n)
    (h453 : 453519571 ∣ n)
    (hThird : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ n →
      q ∉ coreWithTwo → 453519571 ≤ q) :
    ∃ r, (r = 959512447 ∨ r = 1289301463) ∧ r.Prime ∧ r ∣ n ∧
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ n → q ∉ coreWithFifth → r ≤ q) ∧
      ((¬ 959512447 ∣ n ∨ ¬ 1289301463 ∣ n) →
        1714871047 ∣ n ∧ 2147477503 ∣ n ∧ 2147483647 ∣ n ∧
        (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ n → q ∉ coreWithSixth r → 1714871047 ≤ q) ∧
        (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ n → q ∉ coreWithSeventh r → 2147477503 ≤ q) ∧
        (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ n → q ∉ coreWithEighth r → 2147483647 ≤ q)) := by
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
  obtain ⟨h907, _⟩ := fifth_divisor h hS hm4 he4 hD h779 h870 h453 hThird
  have hFloor (q : ℕ) (hq : q ∈ P) (hqo : q ∉ coreWith453) : 738197503 ≤ q := by
    have hq11 : q ≠ 11 := by simpa using (Finset.mem_filter.mp hq).2
    exact hFourth q (hP q hq).1 (hP q hq).2 hq11 (hpd hq) hqo
  obtain ⟨r, hrCase, hr, h6, hTriple⟩ := continuation_of_balance hP E hm4 he4 hC
    (hmem prime77948683 (by decide) (by decide) h779)
    (hmem prime87093247 (by decide) (by decide) h870)
    (hmem prime453519571 (by decide) (by decide) h453)
    (hmem prime907039141 (by decide) (by decide) h907) hFloor
  refine ⟨r, hrCase, (hP r hr).1, hpd hr, fun q hq hq2 hq11 hqd => h6 q (hmem hq hq2 hq11 hqd), ?_⟩
  intro hEither
  obtain ⟨hp7, hp8, hp9, h7, h8, h9⟩ :=
    hTriple (hEither.elim (fun h => Or.inl (fun hp => h (hpd hp))) (fun h => Or.inr (fun hp => h (hpd hp))))
  exact ⟨hpd hp7, hpd hp8, hpd hp9, fun q hq hq2 hq11 hqd => h7 q (hmem hq hq2 hq11 hqd),
    fun q hq hq2 hq11 hqd => h8 q (hmem hq hq2 hq11 hqd),
    fun q hq hq2 hq11 hqd => h9 q (hmem hq hq2 hq11 hqd)⟩

end OMA.Erdos1052Z11SixthAfterFifth907039141
