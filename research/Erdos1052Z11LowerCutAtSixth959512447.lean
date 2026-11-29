import Erdos1052Z11SixthAfterFifth907039141
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11LowerCutAtSixth959512447

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAt10307263 (coreWith103)
open OMA.Erdos1052Z11CompatibilityAfter10307263 (coreWithTwo)
open OMA.Erdos1052Z11NextUpperAfter453519571 (coreWith453)
open OMA.Erdos1052Z11SixthAfterFifth907039141 (coreWithEighth continuation_divisors)
open OMA.Erdos1052Z11CloseFourth907039141 (fourth_divisor)
open OMA.Erdos1052Z11CloseAbsence907After738197503 (fifth_divisor)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open private core_primes from Erdos1052Z11LeastAfter10307263
open private prime77948683 prime87093247 from Erdos1052Z11SourcesAt46137211
open private prime453519571 from Erdos1052Z11FourthAfter453519571
open private prime907039141 from Erdos1052Z11FifthAfter907039141
open private prime_of_lucas_list from Erdos1052PrimeIndexCertificates
open private W from Erdos1052Z11Without240283
open private lower_bound_of_extension from Erdos1052Z11After676147At493567Third

set_option maxRecDepth 20000
set_option maxHeartbeats 3500000

/-- The core with the nine ordered exterior primes ending at 2147483647. -/
def coreWithNine : Finset ℕ := insert 2147483647 (coreWithEighth 959512447)

/-- The ordered core with the four specified simple sources. -/
def coreWithFourSources : Finset ℕ :=
  insert 3832102867 (insert 3429742093 (insert 3429742051 (insert 2618044087 coreWithNine)))

theorem coreWithFourSources_card : coreWithFourSources.card = 34 := by decide +kernel

/-- Any additional prime outside this core must be at least 165319885331. -/
theorem further_ge_of_balance {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hCore : coreWithFourSources ⊆ P) (hp : p ∈ P) (hOut : p ∉ coreWithFourSources) :
    165319885331 ≤ p :=
  lower_bound_of_extension hP E hCore (by decide +kernel) hp hOut

private theorem prime17443 : (17443 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 15) (by decide)
    [2, 3, 3, 3, 17, 19] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private theorem prime272201 : (272201 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 3) (fuel := 19) (by decide)
    [2, 2, 2, 5, 5, 1361] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private theorem prime544403 : (544403 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 20) (by decide)
    [2, 272201] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl <;> first | exact prime272201 | norm_num

private theorem prime1064473 : (1064473 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 10) (fuel := 21) (by decide)
    [2, 2, 2, 3, 17, 2609] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private theorem prime1088807 : (1088807 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 21) (by decide)
    [2, 544403] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl <;> first | exact prime544403 | norm_num

private theorem prime3280757 : (3280757 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 22) (by decide)
    [2, 2, 103, 7963] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> norm_num

private theorem prime63868381 : (63868381 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 10) (fuel := 26) (by decide)
    [2, 2, 3, 5, 1064473] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact prime1064473 | norm_num

private theorem prime638683811 : (638683811 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 30) (by decide)
    [2, 5, 63868381] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first | exact prime63868381 | norm_num

private theorem prime1714871047 : (1714871047 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 3) (fuel := 31) (by decide)
    [2, 3, 7, 43, 47, 89, 227] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private theorem prime2147477503 : (2147477503 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 31) (by decide)
    [2, 3, 17, 17, 71, 17443] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime17443 | norm_num

private theorem prime2147483647 : (2147483647 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 7) (fuel := 31) (by decide)
    [2, 3, 3, 7, 11, 31, 151, 331] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private theorem prime2618044087 : (2618044087 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 3) (fuel := 32) (by decide)
    [2, 3, 7, 19, 3280757] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact prime3280757 | norm_num

private theorem prime3429742051 : (3429742051 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 12) (fuel := 32) (by decide)
    [2, 3, 3, 5, 5, 7, 1088807] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1088807 | norm_num

private theorem prime3429742093 : (3429742093 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 32) (by decide)
    [2, 2, 3, 7, 43, 47, 89, 227] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private theorem prime3832102867 : (3832102867 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 32) (by decide)
    [2, 3, 638683811] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first | exact prime638683811 | norm_num

theorem core_subset_of_conditions {n : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hD : ∀ q ∈ coreWith103, q ∣ n) (h779 : 77948683 ∣ n) (h870 : 87093247 ∣ n)
    (h453 : 453519571 ∣ n)
    (hThird : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ n →
      q ∉ coreWithTwo → 453519571 ≤ q)
    (hNo1289 : ¬ 1289301463 ∣ n)
    (h2618 : 2618044087 ∣ n) (h3425 : 3429742051 ∣ n)
    (h3429 : 3429742093 ∣ n) (h3832 : 3832102867 ∣ n) :
    coreWithFourSources ⊆ (n.primeFactors.erase 2).filter (fun q => ¬ q ∈ ({11} : Finset ℕ)) := by
  have hn := h.2.ne'
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
  have hmem {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp11 : p ≠ 11) (hd : p ∣ n) : p ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hp2, Nat.mem_primeFactors.mpr ⟨hp, hd, hn⟩⟩,
      by simpa using hp11⟩
  have hC103 : coreWith103 ⊆ P := by
    intro q hq
    obtain ⟨hqPrime, hq2, hq11⟩ := core_primes q hq
    exact hmem hqPrime hq2 hq11 (hD q hq)
  obtain ⟨h738Prime, h738, _, _⟩ := fourth_divisor h hS hm4 he4 hD h779 h870 h453 hThird
  obtain ⟨h907, _⟩ := fifth_divisor h hS hm4 he4 hD h779 h870 h453 hThird
  obtain ⟨r, hrCase, hrPrime, hrD, _, hMore⟩ :=
    continuation_divisors h hS hm4 he4 hD h779 h870 h453 hThird
  have hrEq := hrCase.resolve_right (fun heq => hNo1289 (heq ▸ hrD))
  subst r
  obtain ⟨h1714, h2147A, h2147M, _, _, _⟩ := hMore (Or.inr hNo1289)
  have hCtwo : coreWithTwo ⊆ P :=
    Finset.insert_subset (hmem prime87093247 (by decide) (by decide) h870)
      (Finset.insert_subset (hmem prime77948683 (by decide) (by decide) h779) hC103)
  have hC453 : coreWith453 ⊆ P :=
    Finset.insert_subset (hmem prime453519571 (by decide) (by decide) h453) hCtwo
  have hCNine : coreWithNine ⊆ P :=
    Finset.insert_subset (hmem prime2147483647 (by decide) (by decide) h2147M)
      (Finset.insert_subset (hmem prime2147477503 (by decide) (by decide) h2147A)
        (Finset.insert_subset (hmem prime1714871047 (by decide) (by decide) h1714)
          (Finset.insert_subset (hmem hrPrime (by decide) (by decide) hrD)
            (Finset.insert_subset (hmem prime907039141 (by decide) (by decide) h907)
              (Finset.insert_subset (hmem h738Prime (by decide) (by decide) h738) hC453)))))
  have hCore : coreWithFourSources ⊆ P :=
    Finset.insert_subset (hmem prime3832102867 (by decide) (by decide) h3832)
      (Finset.insert_subset (hmem prime3429742093 (by decide) (by decide) h3429)
        (Finset.insert_subset (hmem prime3429742051 (by decide) (by decide) h3425)
          (Finset.insert_subset (hmem prime2618044087 (by decide) (by decide) h2618) hCNine)))
  exact hCore

/-- In the profile with 959512447 sixth and all four sources present, every further
simple prime divisor of n is at least 165319885331. -/
theorem further_divisors_ge {n : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hD : ∀ q ∈ coreWith103, q ∣ n) (h779 : 77948683 ∣ n) (h870 : 87093247 ∣ n)
    (h453 : 453519571 ∣ n)
    (hThird : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ n →
      q ∉ coreWithTwo → 453519571 ≤ q)
    (hNo1289 : ¬ 1289301463 ∣ n)
    (h2618 : 2618044087 ∣ n) (h3425 : 3429742051 ∣ n)
    (h3429 : 3429742093 ∣ n) (h3832 : 3832102867 ∣ n) :
    ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 11 → p ∣ n → p ∉ coreWithFourSources → 165319885331 ≤ p := by
  have hn := h.2.ne'
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated hn hS
  obtain ⟨hP, E⟩ := kernel_balance_one h
    (Nat.mem_primeFactors.mpr ⟨by decide, hzn, hn⟩) (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
  have hmem {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp11 : p ≠ 11) (hd : p ∣ n) : p ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hp2, Nat.mem_primeFactors.mpr ⟨hp, hd, hn⟩⟩,
      by simpa using hp11⟩
  have hCore : coreWithFourSources ⊆ P :=
    core_subset_of_conditions h hS hm4 he4 hD h779 h870 h453 hThird hNo1289 h2618 h3425 h3429 h3832
  intro p hp hp2 hp11 hd hOut
  exact further_ge_of_balance hP E hCore (hmem hp hp2 hp11 hd) hOut

end OMA.Erdos1052Z11LowerCutAtSixth959512447
