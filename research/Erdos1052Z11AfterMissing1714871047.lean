import Erdos1052Z11BothSixthCandidates
import Erdos1052Z11ClosePrimesAfter2147483647
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11AfterMissing1714871047

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAt10307263 (coreWith103)
open OMA.Erdos1052Z11CompatibilityAfter10307263 (coreWithTwo)
open OMA.Erdos1052Z11NextUpperAfter453519571 (coreWith453)
open OMA.Erdos1052Z11SieveAfter738197503 (coreWith738)
open OMA.Erdos1052Z11SieveAfterFifth907039141 (coreWithBothCandidates)
open OMA.Erdos1052Z11BothSixthCandidates (continuation_divisors coreWithout1714871047ThroughEighth)
open OMA.Erdos1052Z11RequiredAfter738197503
  (closeSources required3832102867_if_1714871047_absent_of_balance)
open OMA.Erdos1052Z11ClosePrimesAfter2147483647 (small_cases_above_2147483647_of_balance)
open OMA.Erdos1052Z11CloseFourth907039141 (fourth_divisor)
open OMA.Erdos1052Z11CloseAbsence907After738197503 (fifth_divisor)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open private core_primes from Erdos1052Z11LeastAfter10307263
open private prime77948683 prime87093247 from Erdos1052Z11SourcesAt46137211
open private prime453519571 from Erdos1052Z11FourthAfter453519571
open private prime907039141 from Erdos1052Z11FifthAfter907039141
open private supported_eleven from Erdos1052Z11UniqueSource862117
open private prime_of_lucas_list from Erdos1052PrimeIndexCertificates
open private prime1714871047 prime2147477503 prime2147483647 prime2618044087 prime3429742051
  prime3429742093 from Erdos1052Z11LowerCutAtSixth959512447
open private W from Erdos1052Z11Without240283
open private lower_bound_of_extension from Erdos1052Z11After676147At493567Third

set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

def coreThroughNinth : Finset ℕ := insert 2147483647 coreWithout1714871047ThroughEighth

def coreThroughTenth : Finset ℕ := insert 2618044087 coreThroughNinth

def coreThroughEleventh : Finset ℕ := insert 3429742051 coreThroughTenth

def coreThroughTwelfth : Finset ℕ := insert 3832102867 coreThroughEleventh

theorem coreThroughTwelfth_card : coreThroughTwelfth.card = 33 := by decide +kernel

private theorem prime17768749 : (17768749 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 25) (by decide)
    [2, 2, 3, 547, 2707] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num

private theorem prime959512447 : (959512447 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 30) (by decide)
    [2, 3, 3, 3, 17768749] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact prime17768749 | norm_num

private theorem prime1289301463 : (1289301463 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 3) (fuel := 31) (by decide)
    [2, 3, 3, 3, 3, 47, 313, 541] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

/-- The product of the 33 required simple prime factors forces this lower bound
for all other simple factors. -/
theorem further_ge_of_balance {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hCore : coreThroughTwelfth ⊆ P) (hp : p ∈ P) (hout : p ∉ coreThroughTwelfth) :
    9511451597 ≤ p :=
  lower_bound_of_extension hP E hCore (by decide +kernel) hp hout

/-- When 1714871047 is absent, the tenth through twelfth simple exterior divisors
are 2618044087, 3429742051, and 3832102867 in order, followed by the stated cutoff. -/
theorem ordered_divisors_and_cutoff {n : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hD : ∀ q ∈ coreWith103, q ∣ n) (h779 : 77948683 ∣ n) (h870 : 87093247 ∣ n)
    (h453 : 453519571 ∣ n)
    (hThird : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ n →
      q ∉ coreWithTwo → 453519571 ≤ q)
    (hNo1714 : ¬ 1714871047 ∣ n) :
    (¬ 3429742093 ∣ n) ∧ (∀ q ∈ coreThroughTwelfth, q ∣ n) ∧
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 11 → p ∣ n → p ∉ coreThroughNinth → 2618044087 ≤ p) ∧
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 11 → p ∣ n → p ∉ coreThroughTenth → 3429742051 ≤ p) ∧
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 11 → p ∣ n → p ∉ coreThroughEleventh → 3832102867 ≤ p) ∧
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 11 → p ∣ n → p ∉ coreThroughTwelfth → 9511451597 ≤ p) := by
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
  obtain ⟨h738Prime, h738, _, hFourth⟩ := fourth_divisor h hS hm4 he4 hD h779 h870 h453 hThird
  obtain ⟨h907, _⟩ := fifth_divisor h hS hm4 he4 hD h779 h870 h453 hThird
  have h907Mem := hmem prime907039141 (by decide) (by decide) h907
  have hFloor (p : ℕ) (hp : p ∈ P) (hout : p ∉ coreWith453) : 738197503 ≤ p := by
    have hp11 : p ≠ 11 := by simpa using (Finset.mem_filter.mp hp).2
    exact hFourth p (hP p hp).1 (hP p hp).2 hp11 (hpd hp) hout
  have hFar (p : ℕ) (hp : p ∈ P) (hout : p ∉ coreWith738) : 738197504 ≤ p := by
    have hne : p ≠ 738197503 := fun heq => hout (Finset.mem_insert.mpr (Or.inl heq))
    exact Nat.succ_le_of_lt (lt_of_le_of_ne
      (hFloor p hp (fun hc => hout (Finset.mem_insert_of_mem hc))) hne.symm)
  have hNo1714Mem : 1714871047 ∉ P := fun hq => hNo1714 (hpd hq)
  have hNo3429 : 3429742093 ∉ P := fun hq =>
    hNo1714Mem ((facts hP (supported_eleven (e := n.factorization 11)) E).1
      1714871047 prime1714871047 (by decide) (by decide) 3429742093 hq (by decide))
  have h3832 := required3832102867_if_1714871047_absent_of_balance hP E hm4 he4 hC
    h779Mem h870Mem h453Mem hFar hNo1714Mem hNo3429
  have hPrior := (continuation_divisors h hS hm4 he4 hD h779 h870 h453 hThird).2.2.2 hNo1714
  obtain ⟨h959, h1289, h2147A, h2147M, h2618, h3421, _, hNinth⟩ := hPrior
  have hC453 : coreWith453 ⊆ P :=
    Finset.insert_subset h453Mem (Finset.insert_subset h870Mem (Finset.insert_subset h779Mem hC))
  have hC738 : coreWith738 ⊆ P := Finset.insert_subset
    (hmem h738Prime (by decide) (by decide) h738) hC453
  have hCBoth : coreWithBothCandidates ⊆ P :=
    Finset.insert_subset (hmem prime1289301463 (by decide) (by decide) h1289)
      (Finset.insert_subset (hmem prime959512447 (by decide) (by decide) h959)
        (Finset.insert_subset h907Mem hC738))
  have hC9 : coreThroughNinth ⊆ P :=
    Finset.insert_subset (hmem prime2147483647 (by decide) (by decide) h2147M)
      (Finset.insert_subset (hmem prime2147477503 (by decide) (by decide) h2147A) hCBoth)
  have hC12 : coreThroughTwelfth ⊆ P :=
    Finset.insert_subset h3832 (Finset.insert_subset (hmem prime3429742051 (by decide) (by decide) h3421)
      (Finset.insert_subset (hmem prime2618044087 (by decide) (by decide) h2618) hC9))
  have hCases {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp11 : p ≠ 11) (hd : p ∣ n)
      (hout : p ∉ coreThroughNinth) (hHi : p ≤ 3832102867) :
      p = 2618044087 ∨ p = 3429742051 ∨ p = 3832102867 := by
    have hM : p ≠ 2147483647 := fun eq => hout (Finset.mem_insert.mpr (Or.inl eq))
    have hLo := lt_of_le_of_ne
      (hNinth p hp hp2 hp11 hd (fun hc => hout (Finset.mem_insert_of_mem hc))) hM.symm
    have hSet := small_cases_above_2147483647_of_balance hP E hm4 he4 hC h779Mem h870Mem h453Mem
      hFloor h907Mem (hmem hp hp2 hp11 hd) hLo
      (fun hc => hout ((by decide : coreWith738 ⊆ coreThroughNinth) hc))
      (fun eq => hout (eq.symm ▸ (by decide : 907039141 ∈ coreThroughNinth))) hHi
    simp only [closeSources, Finset.mem_insert, Finset.mem_singleton] at hSet
    rcases hSet with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact (hNo3429 (hmem hp hp2 hp11 hd)).elim
    · exact Or.inr (Or.inr rfl)
  refine ⟨fun hd => hNo3429 (hmem prime3429742093 (by decide) (by decide) hd),
    fun q hq => hpd (hC12 hq), ?_, ?_, ?_, ?_⟩
  · intro p hp hp2 hp11 hd hout
    by_cases hHi : p ≤ 3832102867
    · rcases hCases hp hp2 hp11 hd hout hHi with rfl | rfl | rfl <;> decide
    · exact (by decide : 2618044087 ≤ 3832102867).trans (Nat.le_of_lt (lt_of_not_ge hHi))
  · intro p hp hp2 hp11 hd hout
    by_cases hHi : p ≤ 3832102867
    · rcases hCases hp hp2 hp11 hd (fun hc => hout (Finset.mem_insert_of_mem hc)) hHi with rfl | rfl | rfl
      · exact (hout (Finset.mem_insert_self _ _)).elim
      · exact le_rfl
      · decide
    · exact (by decide : 3429742051 ≤ 3832102867).trans (Nat.le_of_lt (lt_of_not_ge hHi))
  · intro p hp hp2 hp11 hd hout
    by_cases hHi : p ≤ 3832102867
    · have hOut9 : p ∉ coreThroughNinth := fun hc =>
        hout (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hc))
      rcases hCases hp hp2 hp11 hd hOut9 hHi with rfl | rfl | rfl
      · exact (hout (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))).elim
      · exact (hout (Finset.mem_insert_self _ _)).elim
      · exact le_rfl
    · exact Nat.le_of_lt (lt_of_not_ge hHi)
  · intro p hp hp2 hp11 hd hout
    exact further_ge_of_balance hP E hC12 (hmem hp hp2 hp11 hd) hout

end OMA.Erdos1052Z11AfterMissing1714871047
