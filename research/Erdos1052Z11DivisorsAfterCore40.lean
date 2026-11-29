import Erdos1052Z11SupportedSieveAfterCore40
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11DivisorsAfterCore40

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAt10307263 (coreWith103)
open OMA.Erdos1052Z11CompatibilityAfter10307263 (coreWithTwo)
open OMA.Erdos1052Z11DivisorsAfter16630113370111 (coreWith237406436816383 core_subset_of_conditions)
open OMA.Erdos1052Z11SupportedSieveAfterCore40 (closePrimes interval_cases_of_balance)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (lower_kill)
open private prime237406436816383 from Erdos1052Z11DivisorsAfter16630113370111
open private factors_in_core_of_lt_twice_floor from Erdos1052Z11DivisorsAfterSmall1289301463Source
open private prime_of_lucas_list from Erdos1052PrimeIndexCertificates
open private lower_bound_of_extension from Erdos1052Z11After676147At493567Third
open private supported_eleven from Erdos1052Z11UniqueSource862117
open private W from Erdos1052Z11Without240283

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

def candidateCutoffs : Finset (ℕ × ℕ) :=
  {(599713149831883, 18589815406699472),
   (615566369853247, 10337354057743145),
   (803437664411293, 2098173021702614),
   (899086221811711, 1641991986333329),
   (980207516334337, 1426402047823733),
   (1064327255687167, 1279269515219771)}

/-- Up through twice the product floor, the six candidates exhaust the interval. -/
theorem floor_and_cases_of_balance {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hCore : coreWith237406436816383 ⊆ P) :
    ∀ p ∈ P, p ∉ coreWith237406436816383 →
      599713149831883 ≤ p ∧ (p ≤ 1161941703726794 → p ∈ closePrimes) := by
  have hFloor (p : ℕ) (hp : p ∈ P) (hout : p ∉ coreWith237406436816383) :
      580970851863398 ≤ p :=
    lower_bound_of_extension hP E hCore (by decide +kernel) hp hout
  intro p hp hout
  have hCases (hHi : p ≤ 1161941703726794) : p ∈ closePrimes := by
    have hFac := factors_in_core_of_lt_twice_floor hP E hFloor hp
      ((Nat.succ_le_succ hHi).trans_lt (by decide : 1161941703726795 < 2 * 580970851863398))
    exact interval_cases_of_balance hP E hm4 he4 hCore hp hout hFac (hFloor p hp hout) hHi
  refine ⟨?_, hCases⟩
  by_cases hHi : p ≤ 1161941703726794
  · exact (by decide : ∀ q ∈ closePrimes, 599713149831883 ≤ q) p (hCases hHi)
  · exact (by decide : 599713149831883 ≤ 1161941703726794).trans (Nat.le_of_lt (lt_of_not_ge hHi))

/-- Each candidate forces the specified product floor for every other simple divisor. -/
theorem further_ge_after_candidate_of_balance {m e c N p : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hCore : coreWith237406436816383 ⊆ P) (hCase : (c, N) ∈ candidateCutoffs) (hc : c ∈ P)
    (hp : p ∈ P) (hout : p ∉ insert c coreWith237406436816383) :
    N ≤ p := by
  have hCap : ∀ t ∈ candidateCutoffs,
      (2 : ℚ) ≤ W (t.2 - 1) * ∏ q ∈ insert t.1 coreWith237406436816383, W q := by decide +kernel
  exact lower_bound_of_extension hP E (Finset.insert_subset hc hCore)
    (hCap (c, N) hCase) hp hout

theorem at_most_one_of_balance {m e a b : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hCore : coreWith237406436816383 ⊆ P)
    (ha : a ∈ closePrimes) (hb : b ∈ closePrimes) (hab : a ≠ b) (haP : a ∈ P) (hbP : b ∈ P) :
    False := by
  have hCap : ∀ a ∈ closePrimes, ∀ b ∈ closePrimes, a ≠ b →
      (2 : ℚ) ≤ ∏ q ∈ insert a (insert b coreWith237406436816383), W q := by decide +kernel
  exact lower_kill hP (by decide : Nat.Prime 11) E
    (Finset.insert_subset haP (Finset.insert_subset hbP hCore)) (hCap a ha b hb hab)

/-- The smallest candidate is the common simple source of 228223 and 493567. -/
theorem shared_simple_source_of_balance {m e p c : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hCore : coreWith237406436816383 ⊆ P)
    (hc : c ∈ ({228223, 493567} : Finset ℕ)) (hShared : 599713149831883 ∈ P)
    (hp : p ∈ P) (hd : c ∣ p + 1) :
    p = 599713149831883 := by
  have hTargets : ∀ q ∈ ({228223, 493567} : Finset ℕ),
      q ∈ coreWith237406436816383 ∧ q ∉ ({11} : Finset ℕ) ∧ q ∣ 599713149831883 + 1 := by decide
  obtain ⟨hcMem, hc11, hcSource⟩ := hTargets c hc
  obtain ⟨hcPrime, hc2⟩ := hP c (hCore hcMem)
  exact (facts hP (supported_eleven (e := e)) E).2.2.1 c hcPrime hc2 hc11 p hp
    599713149831883 hShared hd hcSource

private theorem prime135982531 : (135982531 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 10) (fuel := 28) (by decide)
    [2, 3, 3, 3, 5, 67, 7517] (by decide) _ (by decide) (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private theorem prime599713149831883 : (599713149831883 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 50) (by decide)
    [2, 3, 73, 10069, 135982531] (by decide) _ (by decide) (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> first | exact prime135982531 | norm_num

private theorem prime44278979273 : (44278979273 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 36) (by decide)
    [2, 2, 2, 11, 43, 43, 272131] (by decide) _ (by decide) (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private theorem prime615566369853247 : (615566369853247 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 3) (fuel := 50) (by decide)
    [2, 3, 7, 331, 44278979273] (by decide) _ (by decide) (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> first | exact prime44278979273 | norm_num

private theorem prime1347877 : (1347877 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 21) (by decide)
    [2, 2, 3, 3, 37441] (by decide) _ (by decide) (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num

private theorem prime803437664411293 : (803437664411293 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 50) (by decide)
    [2, 2, 3, 2837, 17509, 1347877] (by decide) _ (by decide) (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1347877 | norm_num

private theorem prime1005413 : (1005413 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 20) (by decide)
    [2, 2, 251353] (by decide) _ (by decide) (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> norm_num

private theorem prime899086221811711 : (899086221811711 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 12) (fuel := 50) (by decide)
    [2, 3, 3, 3, 3, 5, 41, 26927, 1005413] (by decide) _ (by decide) (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1005413 | norm_num

private theorem prime1276311870227 : (1276311870227 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 41) (by decide)
    [2, 53, 197, 379, 161267] (by decide) _ (by decide) (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num

private theorem prime980207516334337 : (980207516334337 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 50) (by decide)
    [2, 2, 2, 2, 2, 2, 2, 2, 3, 1276311870227] (by decide) _ (by decide) (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1276311870227 | norm_num

private theorem prime7689557 : (7689557 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 23) (by decide)
    [2, 2, 7, 274627] (by decide) _ (by decide) (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> norm_num

private theorem prime23068673 : (23068673 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 3) (fuel := 25) (by decide)
    [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 11] (by decide) _ (by decide) (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private theorem prime1064327255687167 : (1064327255687167 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 3) (fuel := 50) (by decide)
    [2, 3, 7689557, 23068673] (by decide) _ (by decide) (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> first | exact prime7689557 | exact prime23068673 | norm_num

private theorem closePrimes_prime (p : ℕ) (hp : p ∈ closePrimes) :
    p.Prime ∧ p ≠ 2 ∧ p ≠ 11 := by
  simp only [closePrimes, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime599713149831883, by decide, by decide⟩
  · exact ⟨prime615566369853247, by decide, by decide⟩
  · exact ⟨prime803437664411293, by decide, by decide⟩
  · exact ⟨prime899086221811711, by decide, by decide⟩
  · exact ⟨prime980207516334337, by decide, by decide⟩
  · exact ⟨prime1064327255687167, by decide, by decide⟩

/-- The 40-prime interval and the floor for each possible extension, on n. -/
theorem cases_cutoffs_and_shared_source {n : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hD : ∀ q ∈ coreWith103, q ∣ n) (h779 : 77948683 ∣ n) (h870 : 87093247 ∣ n)
    (h453 : 453519571 ∣ n)
    (hThird : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ n →
      q ∉ coreWithTwo → 453519571 ≤ q)
    (hNo1714 : ¬ 1714871047 ∣ n)
    (h1624 : 16240345087 ∣ n) (h2743 : 27437936767 ∣ n) (h165 : 165030587263 ∣ n)
    (h1965 : 1965081755647 ∣ n) (h2078 : 2078764168447 ∣ n) (h1663 : 16630113370111 ∣ n)
    (h237 : 237406436816383 ∣ n) :
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 11 → p ∣ n → p ∉ coreWith237406436816383 →
      599713149831883 ≤ p ∧ (p ≤ 1161941703726794 → p ∈ closePrimes)) ∧
    (∀ a ∈ closePrimes, ∀ b ∈ closePrimes, a ≠ b → a ∣ n → ¬ b ∣ n) ∧
    (∀ c N : ℕ, (c, N) ∈ candidateCutoffs → c ∣ n →
      ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 11 → p ∣ n → p ∉ insert c coreWith237406436816383 → N ≤ p) ∧
    (599713149831883 ∣ n → ∀ c ∈ ({228223, 493567} : Finset ℕ),
      ∃! p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ≠ 11 ∧ p ∣ n ∧ c ∣ p + 1) := by
  have hn := h.2.ne'
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated hn hS
  obtain ⟨hP, E⟩ := kernel_balance_one h
    (Nat.mem_primeFactors.mpr ⟨by decide, hzn, hn⟩) (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
  have hmem {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp11 : p ≠ 11) (hd : p ∣ n) : p ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hp2, Nat.mem_primeFactors.mpr ⟨hp, hd, hn⟩⟩,
      by simpa using hp11⟩
  have hCore : coreWith237406436816383 ⊆ P :=
    Finset.insert_subset (hmem prime237406436816383 (by decide) (by decide) h237)
      (core_subset_of_conditions h hS hm4 he4 hD h779 h870 h453 hThird hNo1714
        h1624 h2743 h165 h1965 h2078 h1663)
  have hClose {q : ℕ} (hq : q ∈ closePrimes) (hd : q ∣ n) : q ∈ P := by
    obtain ⟨hqp, hq2, hq11⟩ := closePrimes_prime q hq
    exact hmem hqp hq2 hq11 hd
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp hp2 hp11 hd hout
    exact floor_and_cases_of_balance hP E hm4 he4 hCore p (hmem hp hp2 hp11 hd) hout
  · intro a ha b hb hab had hbd
    exact at_most_one_of_balance hP E hCore ha hb hab (hClose ha had) (hClose hb hbd)
  · intro c N hCase hDvd p hp hp2 hp11 hd hout
    have hc : c ∈ closePrimes :=
      (by decide : ∀ t ∈ candidateCutoffs, t.1 ∈ closePrimes) (c, N) hCase
    exact further_ge_after_candidate_of_balance hP E hCore hCase
      (hClose hc hDvd) (hmem hp hp2 hp11 hd) hout
  · intro hShared c hc
    have hd : c ∣ 599713149831883 + 1 :=
      (by decide : ∀ c ∈ ({228223, 493567} : Finset ℕ), c ∣ 599713149831883 + 1) c hc
    refine ⟨599713149831883, ⟨prime599713149831883, by decide, by decide, hShared, hd⟩, ?_⟩
    intro p hp
    obtain ⟨hpPrime, hp2, hp11, hpDvd, hpSource⟩ := hp
    exact shared_simple_source_of_balance hP E hCore hc
      (hmem prime599713149831883 (by decide) (by decide) hShared)
      (hmem hpPrime hp2 hp11 hpDvd) hpSource

end OMA.Erdos1052Z11DivisorsAfterCore40
