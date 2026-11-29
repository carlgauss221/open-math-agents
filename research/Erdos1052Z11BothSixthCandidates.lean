import Erdos1052Z11CloseAbsence907After738197503
import Erdos1052Z11RequiredAfter738197503
import Erdos1052Z11SieveAfterFifth907039141
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11BothSixthCandidates

open OMA.Erdos1052Z11DivisorsAt10307263 (coreWith103)
open OMA.Erdos1052Z11CompatibilityAfter10307263 (coreWithTwo)
open OMA.Erdos1052Z11NextUpperAfter453519571 (coreWith453)
open OMA.Erdos1052Z11SieveAfter738197503 (coreWith738)
open OMA.Erdos1052Z11SieveAfterFifth907039141
  (coreWithFifth coreWithSixth coreWithBothCandidates small_cases_with_both_of_balance
    further_ge_after_fifth_of_balance further_ge_after_959512447_of_balance)
open OMA.Erdos1052Z11RequiredAfter738197503
  (sixth_and_required_primes_of_balance required_if_1714871047_absent_of_balance)
open OMA.Erdos1052Z11CloseFourth907039141 (fourth_divisor)
open OMA.Erdos1052Z11CloseAbsence907After738197503 (fifth_divisor)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open private core_primes from Erdos1052Z11LeastAfter10307263
open private prime77948683 prime87093247 from Erdos1052Z11SourcesAt46137211
open private prime453519571 from Erdos1052Z11FourthAfter453519571
open private prime907039141 from Erdos1052Z11FifthAfter907039141

set_option maxRecDepth 16384

/-- The core through the eighth divisor when 1714871047 is absent. -/
def coreWithout1714871047ThroughEighth : Finset ℕ :=
  insert 2147477503 coreWithBothCandidates

/-- The sixth and seventh positions are ordered when both candidates occur.
Beyond them, 1714871047 is the eighth when present. Its absence forces both
candidates, the ordered eighth and ninth, and two further prime divisors. -/
theorem continuation_divisors {n : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hD : ∀ q ∈ coreWith103, q ∣ n) (h779 : 77948683 ∣ n) (h870 : 87093247 ∣ n)
    (h453 : 453519571 ∣ n)
    (hThird : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ n →
      q ∉ coreWithTwo → 453519571 ≤ q) :
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 11 → p ∣ n → p ∉ coreWithFifth → 959512447 ≤ p) ∧
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 11 → p ∣ n → p ∉ coreWithSixth 959512447 → 1289301463 ≤ p) ∧
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 11 → p ∣ n → p ∉ coreWithBothCandidates → 1714871047 ≤ p) ∧
    (¬ 1714871047 ∣ n → 959512447 ∣ n ∧ 1289301463 ∣ n ∧ 2147477503 ∣ n ∧ 2147483647 ∣ n ∧
      2618044087 ∣ n ∧ 3429742051 ∣ n ∧
      (∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 11 → p ∣ n → p ∉ coreWithBothCandidates → 2147477503 ≤ p) ∧
      (∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 11 → p ∣ n →
        p ∉ coreWithout1714871047ThroughEighth → 2147483647 ≤ p)) := by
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
  have h779Mem := hmem prime77948683 (by decide) (by decide) h779
  have h870Mem := hmem prime87093247 (by decide) (by decide) h870
  have h453Mem := hmem prime453519571 (by decide) (by decide) h453
  obtain ⟨_, _, _, hFourth⟩ := fourth_divisor h hS hm4 he4 hD h779 h870 h453 hThird
  obtain ⟨h907, _⟩ := fifth_divisor h hS hm4 he4 hD h779 h870 h453 hThird
  have h907Mem := hmem prime907039141 (by decide) (by decide) h907
  have hFloor (p : ℕ) (hp : p ∈ P) (hout : p ∉ coreWith453) : 738197503 ≤ p := by
    have hp11 : p ≠ 11 := by simpa using (Finset.mem_filter.mp hp).2
    exact hFourth p (hP p hp).1 (hP p hp).2 hp11 (hpd hp) hout
  have hFar (p : ℕ) (hp : p ∈ P) (hout : p ∉ coreWith738) : 738197504 ≤ p := by
    have hne : p ≠ 738197503 := fun heq => hout (Finset.mem_insert.mpr (Or.inl heq))
    exact Nat.succ_le_of_lt (lt_of_le_of_ne
      (hFloor p hp (fun hc => hout (Finset.mem_insert_of_mem hc))) hne.symm)
  have hCases {p : ℕ} (hp : p ∈ P) (hout : p ∉ coreWithBothCandidates) (hHi : p ≤ 2147483647) :
      p = 1714871047 ∨ p = 2147477503 ∨ p = 2147483647 :=
    small_cases_with_both_of_balance hP E hm4 he4 hC h779Mem h870Mem h453Mem hFloor h907Mem hp hout hHi
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp hp2 hp11 hd hout
    exact further_ge_after_fifth_of_balance hP E hm4 he4 hC h779Mem h870Mem h453Mem
      hFloor (hmem hp hp2 hp11 hd) hout
  · intro p hp hp2 hp11 hd hout
    exact further_ge_after_959512447_of_balance hP E hm4 he4 hC h779Mem h870Mem h453Mem
      hFloor (hmem hp hp2 hp11 hd) hout
  · intro p hp hp2 hp11 hd hout
    by_cases hHi : p ≤ 2147483647
    · rcases hCases (hmem hp hp2 hp11 hd) hout hHi with rfl | rfl | rfl <;> decide
    · exact (by decide : 1714871047 ≤ 2147483647).trans (Nat.le_of_lt (lt_of_not_ge hHi))
  · intro hNo
    have hNoMem : 1714871047 ∉ P := fun hp => hNo (hpd hp)
    obtain ⟨_, hRequires1714⟩ :=
      sixth_and_required_primes_of_balance hP E hm4 he4 hC h779Mem h870Mem h453Mem hFar
    have h959 : 959512447 ∈ P := by
      by_contra hn959
      exact hNoMem (hRequires1714 (Or.inl hn959) 1714871047 (by decide))
    have h1289 : 1289301463 ∈ P := by
      by_contra hn1289
      exact hNoMem (hRequires1714 (Or.inr hn1289) 1714871047 (by decide))
    have hReq := required_if_1714871047_absent_of_balance hP E hm4 he4 hC
      h779Mem h870Mem h453Mem hFar hNoMem
    refine ⟨hpd h959, hpd h1289, hpd (hReq (by decide : 2147477503 ∈ _)),
      hpd (hReq (by decide : 2147483647 ∈ _)), hpd (hReq (by decide : 2618044087 ∈ _)),
      hpd (hReq (by decide : 3429742051 ∈ _)), ?_, ?_⟩
    · intro p hp hp2 hp11 hd hout
      by_cases hHi : p ≤ 2147483647
      · rcases hCases (hmem hp hp2 hp11 hd) hout hHi with rfl | rfl | rfl
        · exact (hNo hd).elim
        · exact le_rfl
        · decide
      · exact (by decide : 2147477503 ≤ 2147483647).trans (Nat.le_of_lt (lt_of_not_ge hHi))
    · intro p hp hp2 hp11 hd hout
      by_cases hHi : p ≤ 2147483647
      · have houtBoth : p ∉ coreWithBothCandidates :=
          fun hc => hout (Finset.mem_insert_of_mem hc)
        rcases hCases (hmem hp hp2 hp11 hd) houtBoth hHi with rfl | rfl | rfl
        · exact (hNo hd).elim
        · exact (hout (Finset.mem_insert_self _ _)).elim
        · exact le_rfl
      · exact Nat.le_of_lt (lt_of_not_ge hHi)

end OMA.Erdos1052Z11BothSixthCandidates
