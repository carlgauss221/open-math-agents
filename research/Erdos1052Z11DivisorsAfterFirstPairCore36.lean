import Erdos1052Z11SupportedSieveAfterCore38
import Erdos1052Z11DivisorsAfterSmall1289301463Source
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11DivisorsAfterFirstPairCore36

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAt10307263 (coreWith103)
open OMA.Erdos1052Z11CompatibilityAfter10307263 (coreWithTwo)
open OMA.Erdos1052Z11AfterMissing1714871047 (coreThroughTwelfth ordered_divisors_and_cutoff)
open OMA.Erdos1052Z11DivisorsAfterCore33 (coreThroughTwelfth_primes)
open OMA.Erdos1052Z11SupportedSieveAfterCore38 (coreWithFirstPair closePrimes interval_cases_of_balance)
open OMA.Erdos1052Z11CloseFourth907039141 (fourth_divisor)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open private prime16240345087 prime27437936767 from Erdos1052Z11DivisorsAfterCore33
open private prime165030587263 from Erdos1052Z11UniqueSourcesAtCore33
open private prime1965081755647 prime2078764168447 factors_in_core_of_lt_twice_floor
  from Erdos1052Z11DivisorsAfterSmall1289301463Source
open private prime_of_lucas_list from Erdos1052PrimeIndexCertificates
open private W from Erdos1052Z11Without240283
open private lower_bound_of_extension from Erdos1052Z11After676147At493567Third

set_option maxRecDepth 20000
set_option maxHeartbeats 4500000

theorem coreWithFirstPair_card : coreWithFirstPair.card = 38 := by decide +kernel

/-- Outside the 38-prime core, the five candidates exhaust the first interval. -/
theorem floor_and_cases_of_balance {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hCore : coreWithFirstPair ⊆ P) :
    ∀ p ∈ P, p ∉ coreWithFirstPair →
      16630113370111 ≤ p ∧ (p ≤ 30273067504290 → p ∈ closePrimes) := by
  have hInitial (p : ℕ) (hp : p ∈ P) (hout : p ∉ coreWithFirstPair) :
      15136533752146 ≤ p :=
    lower_bound_of_extension hP E hCore (by decide +kernel) hp hout
  intro p hp hout
  have hCases (hHi : p ≤ 30273067504290) : p ∈ closePrimes := by
    have hFac := factors_in_core_of_lt_twice_floor hP E hInitial hp
      ((Nat.succ_le_succ hHi).trans_lt (by decide : 30273067504291 < 2 * 15136533752146))
    exact interval_cases_of_balance hP E hm4 he4 hCore hp hout hFac (hInitial p hp hout) hHi
  refine ⟨?_, hCases⟩
  by_cases hHi : p ≤ 30273067504290
  · exact (by decide : ∀ q ∈ closePrimes, 16630113370111 ≤ q) p (hCases hHi)
  · exact (by decide : 16630113370111 ≤ 30273067504290).trans (Nat.le_of_lt (lt_of_not_ge hHi))

def candidateCutoffs : Finset (ℕ × ℕ) :=
  {(16630113370111, 168536226191679),
   (18259946919103, 88490471186251),
   (20402115663907, 58648278108092),
   (28096443473053, 32815256749748),
   (29045383358287, 31609114915774)}

/-- The abundance product with the selected candidate forces the next lower bound. -/
theorem further_ge_after_candidate_of_balance {m e c N p : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hCore : coreWithFirstPair ⊆ P) (hCase : (c, N) ∈ candidateCutoffs) (hc : c ∈ P)
    (hp : p ∈ P) (hout : p ∉ insert c coreWithFirstPair) :
    N ≤ p := by
  have hCap : ∀ t ∈ candidateCutoffs,
      (2 : ℚ) ≤ W (t.2 - 1) * ∏ q ∈ insert t.1 coreWithFirstPair, W q := by decide +kernel
  exact lower_bound_of_extension hP E (Finset.insert_subset hc hCore)
    (hCap (c, N) hCase) hp hout

theorem at_most_one_of_balance {m e a b : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hCore : coreWithFirstPair ⊆ P)
    (ha : a ∈ closePrimes) (hb : b ∈ closePrimes) (hab : a ≠ b) (haP : a ∈ P) (hbP : b ∈ P) :
    False := by
  have hCuts : ∀ a ∈ closePrimes, ∃ t ∈ candidateCutoffs, t.1 = a ∧ 30273067504290 < t.2 := by decide
  obtain ⟨⟨a', N⟩, hCase, rfl, hN⟩ := hCuts a ha
  have hOutside : ∀ b ∈ closePrimes, b ∉ coreWithFirstPair := by decide
  have hOut : b ∉ insert a' coreWithFirstPair := by
    intro hIn
    exact (Finset.mem_insert.mp hIn).elim (fun h => hab h.symm) (hOutside b hb)
  have hFloor := further_ge_after_candidate_of_balance hP E hCore hCase haP hbP hOut
  have hHi : b ≤ 30273067504290 := (by decide : ∀ b ∈ closePrimes, b ≤ 30273067504290) b hb
  exact (not_le_of_gt hN) (hFloor.trans hHi)

private theorem prime16630113370111 : (16630113370111 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 44) (by decide)
    [2, 3, 5, 743, 3881, 192239] (by decide) _ (by decide) (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private theorem prime14991746239 : (14991746239 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 7) (fuel := 34) (by decide)
    [2, 3, 3, 7, 191, 622943] (by decide) _ (by decide) (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private theorem prime18259946919103 : (18259946919103 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 7) (fuel := 45) (by decide)
    [2, 3, 7, 29, 14991746239] (by decide) _ (by decide) (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> first | exact prime14991746239 | norm_num

private theorem prime1291673 : (1291673 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 3) (fuel := 21) (by decide)
    [2, 2, 2, 161459] (by decide) _ (by decide) (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> norm_num

private theorem prime18083423 : (18083423 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 25) (by decide)
    [2, 7, 1291673] (by decide) _ (by decide) (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> first | exact prime1291673 | norm_num

private theorem prime20402115663907 : (20402115663907 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 3) (fuel := 45) (by decide)
    [2, 3, 3, 3, 17, 1229, 18083423] (by decide) _ (by decide) (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime18083423 | norm_num

private theorem prime28096443473053 : (28096443473053 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 45) (by decide)
    [2, 2, 3, 43, 443, 3187, 38567] (by decide) _ (by decide) (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private theorem prime49906156973 : (49906156973 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 36) (by decide)
    [2, 2, 7, 15661, 113809] (by decide) _ (by decide) (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num

private theorem prime29045383358287 : (29045383358287 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 3) (fuel := 45) (by decide)
    [2, 3, 97, 49906156973] (by decide) _ (by decide) (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> first | exact prime49906156973 | norm_num

private theorem closePrimes_prime (p : ℕ) (hp : p ∈ closePrimes) :
    p.Prime ∧ p ≠ 2 ∧ p ≠ 11 := by
  simp only [closePrimes, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime16630113370111, by decide, by decide⟩
  · exact ⟨prime18259946919103, by decide, by decide⟩
  · exact ⟨prime20402115663907, by decide, by decide⟩
  · exact ⟨prime28096443473053, by decide, by decide⟩
  · exact ⟨prime29045383358287, by decide, by decide⟩

/-- The least further simple divisors after the first pair and their individual cutoffs, on n. -/
theorem cases_and_cutoffs {n : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hD : ∀ q ∈ coreWith103, q ∣ n) (h779 : 77948683 ∣ n) (h870 : 87093247 ∣ n)
    (h453 : 453519571 ∣ n)
    (hThird : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ n →
      q ∉ coreWithTwo → 453519571 ≤ q)
    (hNo1714 : ¬ 1714871047 ∣ n)
    (h1624 : 16240345087 ∣ n) (h2743 : 27437936767 ∣ n) (h165 : 165030587263 ∣ n)
    (h1965 : 1965081755647 ∣ n) (h2078 : 2078764168447 ∣ n) :
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 11 → p ∣ n → p ∉ coreWithFirstPair →
      16630113370111 ≤ p ∧ (p ≤ 30273067504290 → p ∈ closePrimes)) ∧
    (∀ a ∈ closePrimes, ∀ b ∈ closePrimes, a ≠ b → a ∣ n → ¬ b ∣ n) ∧
    (∀ c N : ℕ, (c, N) ∈ candidateCutoffs → c ∣ n →
      ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 11 → p ∣ n → p ∉ insert c coreWithFirstPair → N ≤ p) := by
  have hn := h.2.ne'
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated hn hS
  obtain ⟨hP, E⟩ := kernel_balance_one h
    (Nat.mem_primeFactors.mpr ⟨by decide, hzn, hn⟩) (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
  have hmem {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp11 : p ≠ 11) (hd : p ∣ n) : p ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hp2, Nat.mem_primeFactors.mpr ⟨hp, hd, hn⟩⟩,
      by simpa using hp11⟩
  obtain ⟨h738, _, _, _⟩ := fourth_divisor h hS hm4 he4 hD h779 h870 h453 hThird
  have hD33 := (ordered_divisors_and_cutoff h hS hm4 he4 hD h779 h870 h453 hThird hNo1714).2.1
  have hCore33 : coreThroughTwelfth ⊆ P := by
    intro q hq
    obtain ⟨hqPrime, hq2, hq11⟩ := coreThroughTwelfth_primes h738 hq
    exact hmem hqPrime hq2 hq11 (hD33 q hq)
  have hCore : coreWithFirstPair ⊆ P :=
    Finset.insert_subset (hmem prime1965081755647 (by decide) (by decide) h1965)
      (Finset.insert_subset (hmem prime2078764168447 (by decide) (by decide) h2078)
        (Finset.insert_subset (hmem prime165030587263 (by decide) (by decide) h165)
          (Finset.insert_subset (hmem prime27437936767 (by decide) (by decide) h2743)
            (Finset.insert_subset (hmem prime16240345087 (by decide) (by decide) h1624) hCore33))))
  have hClose {q : ℕ} (hq : q ∈ closePrimes) (hd : q ∣ n) : q ∈ P := by
    obtain ⟨hqp, hq2, hq11⟩ := closePrimes_prime q hq
    exact hmem hqp hq2 hq11 hd
  refine ⟨?_, ?_, ?_⟩
  · intro p hp hp2 hp11 hd hout
    exact floor_and_cases_of_balance hP E hm4 he4 hCore p (hmem hp hp2 hp11 hd) hout
  · intro a ha b hb hab had hbd
    exact at_most_one_of_balance hP E hCore ha hb hab (hClose ha had) (hClose hb hbd)
  · intro c N hCase hDvd p hp hp2 hp11 hd hout
    have hc : c ∈ closePrimes :=
      (by decide : ∀ t ∈ candidateCutoffs, t.1 ∈ closePrimes) (c, N) hCase
    exact further_ge_after_candidate_of_balance hP E hCore hCase
      (hClose hc hDvd) (hmem hp hp2 hp11 hd) hout

end OMA.Erdos1052Z11DivisorsAfterFirstPairCore36
