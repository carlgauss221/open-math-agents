import Erdos1052Z11SupportedSieveAfterCore41
import Erdos1052Z11DivisorsAfterCore40
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11DivisorsAfterCore41

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAt10307263 (coreWith103)
open OMA.Erdos1052Z11CompatibilityAfter10307263 (coreWithTwo)
open OMA.Erdos1052Z11DivisorsAfter16630113370111 (coreWith237406436816383 core_subset_of_conditions)
open OMA.Erdos1052Z11SupportedSieveAfterCore41 (coreWith599713149831883 closePrimes interval_cases_of_balance)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (lower_kill)
open private prime237406436816383 from Erdos1052Z11DivisorsAfter16630113370111
open private prime599713149831883 from Erdos1052Z11DivisorsAfterCore40
open private factors_in_core_of_lt_twice_floor from Erdos1052Z11DivisorsAfterSmall1289301463Source
open private prime_of_lucas_list from Erdos1052PrimeIndexCertificates
open private lower_bound_of_extension from Erdos1052Z11After676147At493567Third
open private supported_eleven from Erdos1052Z11UniqueSource862117
open private W from Erdos1052Z11Without240283

set_option maxRecDepth 20000
set_option maxHeartbeats 10000000

/-- A first sieve raises the product floor, allowing the second interval. -/
theorem floor_and_cases_of_balance {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hCore : coreWith599713149831883 ⊆ P) :
    (∀ p ∈ P, p ∉ coreWith599713149831883 → 28770761984442367 ≤ p) ∧
    (∀ p ∈ P, p ∉ coreWith599713149831883 → p ≤ 57541523968884732 → p ∈ closePrimes) := by
  have hInitial (p : ℕ) (hp : p ∈ P) (hout : p ∉ coreWith599713149831883) :
      18589815406699472 ≤ p :=
    lower_bound_of_extension hP E hCore (by decide +kernel) hp hout
  have hFloor (p : ℕ) (hp : p ∈ P) (hout : p ∉ coreWith599713149831883) :
      28770761984442367 ≤ p := by
    by_contra h
    have hHi : p ≤ 28770761984442366 := Nat.le_of_lt_succ (lt_of_not_ge h)
    have hFac := factors_in_core_of_lt_twice_floor hP E hInitial hp
      ((Nat.succ_le_succ hHi).trans_lt (by decide : 28770761984442367 < 2 * 18589815406699472))
    have hpCase := interval_cases_of_balance hP E hm4 he4 hCore hp hout hFac
      (hInitial p hp hout) (hHi.trans (by decide))
    exact h ((by decide : ∀ q ∈ closePrimes, 28770761984442367 ≤ q) p hpCase)
  refine ⟨hFloor, ?_⟩
  intro p hp hout hHi
  have hFac := factors_in_core_of_lt_twice_floor hP E hFloor hp
    ((Nat.succ_le_succ hHi).trans_lt (by decide : 57541523968884733 < 2 * 28770761984442367))
  exact interval_cases_of_balance hP E hm4 he4 hCore hp hout hFac (hInitial p hp hout) hHi

/-- These are the ordered pairs left by the abundance and shared-source obstructions. -/
def compatiblePairs : Finset (ℕ × ℕ) :=
  {(28770761984442367, 57541523965341613),
   (28770761984442367, 57541523968855453),
   (30435183178022911, 57541523965341613),
   (30435183178022911, 57541523968855453),
   (32195899484536831, 46830399228428287),
   (32195899484536831, 57541523965341613),
   (32195899484536831, 57541523968855453),
   (39559792410060031, 40895899768469503),
   (39559792410060031, 41848381068258511),
   (39559792410060031, 46830399228428287),
   (39559792410060031, 57541523965341613),
   (39559792410060031, 57541523968855453),
   (40895899768469503, 41848381068258511),
   (40895899768469503, 46830399228428287),
   (40895899768469503, 57541523965341613),
   (40895899768469503, 57541523968855453),
   (41848381068258511, 46830399228428287),
   (41848381068258511, 57541523965341613),
   (46830399228428287, 57541523965341613),
   (46830399228428287, 57541523968855453),
   (57541523965341613, 57541523968855453)}

theorem compatiblePairs_card : compatiblePairs.card = 21 := by decide +kernel

/-- An ordered pair of distinct candidates in the core must belong to the finite list. -/
theorem pair_mem_of_balance {m e a b : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hCore : coreWith599713149831883 ⊆ P)
    (ha : a ∈ closePrimes) (hb : b ∈ closePrimes) (hab : a < b)
    (haP : a ∈ P) (hbP : b ∈ P) : (a, b) ∈ compatiblePairs := by
  by_contra h
  have hCheck : ∀ a ∈ closePrimes, ∀ b ∈ closePrimes, a < b → (a, b) ∉ compatiblePairs →
      ((2 : ℚ) ≤ ∏ q ∈ insert a (insert b coreWith599713149831883), W q) ∨
        (1965081755647 ∣ a + 1 ∧ 1965081755647 ∣ b + 1) := by decide +kernel
  rcases hCheck a ha b hb hab h with hCap | ⟨had, hbd⟩
  · exact lower_kill hP (by decide : Nat.Prime 11) E
      (Finset.insert_subset haP (Finset.insert_subset hbP hCore)) hCap
  · have hPrime := (hP 1965081755647 (hCore (by decide))).1
    have hEq := (facts hP (supported_eleven (e := e)) E).2.2.1
      1965081755647 hPrime (by decide) (by decide) a haP b hbP had hbd
    exact (ne_of_lt hab) hEq

/-- No three distinct candidates can occur, in increasing order. -/
theorem no_three_of_balance {m e a b c : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hCore : coreWith599713149831883 ⊆ P)
    (ha : a ∈ closePrimes) (hb : b ∈ closePrimes) (hc : c ∈ closePrimes)
    (hab : a < b) (hbc : b < c) (haP : a ∈ P) (hbP : b ∈ P) (hcP : c ∈ P) :
    False := by
  have hCap : ∀ a ∈ closePrimes, ∀ b ∈ closePrimes, ∀ c ∈ closePrimes,
      a < b → b < c →
      (2 : ℚ) ≤ ∏ p ∈ insert a (insert b (insert c coreWith599713149831883)), W p := by
    decide +kernel
  exact lower_kill hP (by decide : Nat.Prime 11) E
    (Finset.insert_subset haP (Finset.insert_subset hbP (Finset.insert_subset hcP hCore)))
    (hCap a ha b hb c hc hab hbc)

def smallestPairCutoffs : Finset (ℕ × ℕ) :=
  {(57541523965341613, 603633960318795348), (57541523968855453, 603633959932102097)}

theorem further_ge_after_smallest_pair_of_balance {m e b N p : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hCore : coreWith599713149831883 ⊆ P)
    (hSmallest : 28770761984442367 ∈ P) (hb : b ∈ P) (hPair : (b, N) ∈ smallestPairCutoffs)
    (hp : p ∈ P) (hout : p ∉ insert b (insert 28770761984442367 coreWith599713149831883)) :
    N ≤ p := by
  have hCap : ∀ t ∈ smallestPairCutoffs,
      (2 : ℚ) ≤ W (t.2 - 1) *
        ∏ q ∈ insert t.1 (insert 28770761984442367 coreWith599713149831883), W q := by decide +kernel
  exact lower_bound_of_extension hP E (Finset.insert_subset hb (Finset.insert_subset hSmallest hCore))
    (hCap (b, N) hPair) hp hout

private theorem prime28770761984442367 : (28770761984442367 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 55) (by decide)
    [2, 3, 7, 73, 103, 257, 2131, 166351] (by decide) _ (by decide) (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private theorem prime49149101 : (49149101 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 3) (fuel := 26) (by decide)
    [2, 2, 5, 5, 7, 11, 13, 491] (by decide) _ (by decide) (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private theorem prime30435183178022911 : (30435183178022911 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 55) (by decide)
    [2, 3, 5, 7, 7, 7, 7, 8597, 49149101] (by decide) _ (by decide) (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime49149101 | norm_num

private theorem prime4375093 : (4375093 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 23) (by decide)
    [2, 2, 3, 19, 31, 619] (by decide) _ (by decide) (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private theorem prime32195899484536831 : (32195899484536831 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 12) (fuel := 55) (by decide)
    [2, 3, 5, 7, 29, 751, 1609, 4375093] (by decide) _ (by decide) (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime4375093 | norm_num

private theorem prime17700421 : (17700421 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 25) (by decide)
    [2, 2, 3, 5, 295007] (by decide) _ (by decide) (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num

private theorem prime106202527 : (106202527 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 3) (fuel := 27) (by decide)
    [2, 3, 17700421] (by decide) _ (by decide) (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> first | exact prime17700421 | norm_num

private theorem prime39559792410060031 : (39559792410060031 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 56) (by decide)
    [2, 3, 3, 3, 3, 5, 577, 797, 106202527] (by decide) _ (by decide) (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime106202527 | norm_num

private theorem prime4392499 : (4392499 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 10) (fuel := 23) (by decide)
    [2, 3, 11, 66553] (by decide) _ (by decide) (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> norm_num

private theorem prime79064983 : (79064983 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 27) (by decide)
    [2, 3, 3, 4392499] (by decide) _ (by decide) (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> first | exact prime4392499 | norm_num

private theorem prime2271994431581639 : (2271994431581639 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 7) (fuel := 52) (by decide)
    [2, 23, 89, 7019, 79064983] (by decide) _ (by decide) (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> first | exact prime79064983 | norm_num

private theorem prime40895899768469503 : (40895899768469503 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 56) (by decide)
    [2, 3, 3, 2271994431581639] (by decide) _ (by decide) (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> first | exact prime2271994431581639 | norm_num

private theorem prime55239787 : (55239787 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 26) (by decide)
    [2, 3, 3, 3, 7, 317, 461] (by decide) _ (by decide) (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private theorem prime357953819761 : (357953819761 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 7) (fuel := 39) (by decide)
    [2, 2, 2, 2, 3, 3, 3, 3, 5, 55239787] (by decide) _ (by decide) (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime55239787 | norm_num

private theorem prime41848381068258511 : (41848381068258511 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 3) (fuel := 56) (by decide)
    [2, 3, 3, 3, 5, 433, 357953819761] (by decide) _ (by decide) (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime357953819761 | norm_num

private theorem prime2504317 : (2504317 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 22) (by decide)
    [2, 2, 3, 181, 1153] (by decide) _ (by decide) (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num

private theorem prime46830399228428287 : (46830399228428287 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 3) (fuel := 56) (by decide)
    [2, 3, 38219, 2504317, 81547] (by decide) _ (by decide) (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> first | exact prime2504317 | norm_num

private theorem prime1945261 : (1945261 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 21) (by decide)
    [2, 2, 3, 3, 5, 101, 107] (by decide) _ (by decide) (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private theorem prime20714539 : (20714539 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 25) (by decide)
    [2, 3, 13, 265571] (by decide) _ (by decide) (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> norm_num

private theorem prime57541523965341613 : (57541523965341613 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 11) (fuel := 56) (by decide)
    [2, 2, 3, 7, 17, 1945261, 20714539] (by decide) _ (by decide) (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1945261 | exact prime20714539 | norm_num

private theorem prime57541523968855453 : (57541523968855453 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 56) (by decide)
    [2, 2, 3, 19, 359, 766231, 917471] (by decide) _ (by decide) (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private theorem closePrimes_prime (p : ℕ) (hp : p ∈ closePrimes) :
    p.Prime ∧ p ≠ 2 ∧ p ≠ 11 := by
  simp only [closePrimes, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime28770761984442367, by decide, by decide⟩
  · exact ⟨prime30435183178022911, by decide, by decide⟩
  · exact ⟨prime32195899484536831, by decide, by decide⟩
  · exact ⟨prime39559792410060031, by decide, by decide⟩
  · exact ⟨prime40895899768469503, by decide, by decide⟩
  · exact ⟨prime41848381068258511, by decide, by decide⟩
  · exact ⟨prime46830399228428287, by decide, by decide⟩
  · exact ⟨prime57541523965341613, by decide, by decide⟩
  · exact ⟨prime57541523968855453, by decide, by decide⟩

/-- The 41-prime interval, pair restrictions and the two smallest-pair cutoffs on n. -/
theorem cases_and_pairs {n : ℕ}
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
    (h237 : 237406436816383 ∣ n) (h599 : 599713149831883 ∣ n) :
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 11 → p ∣ n → p ∉ coreWith599713149831883 →
      28770761984442367 ≤ p ∧ (p ≤ 57541523968884732 → p ∈ closePrimes)) ∧
    (∀ a ∈ closePrimes, ∀ b ∈ closePrimes, a < b → a ∣ n → b ∣ n → (a, b) ∈ compatiblePairs) ∧
    (∀ a ∈ closePrimes, ∀ b ∈ closePrimes, ∀ c ∈ closePrimes,
      a < b → b < c → a ∣ n → b ∣ n → c ∣ n → False) ∧
    (28770761984442367 ∣ n → ∀ b N : ℕ, (b, N) ∈ smallestPairCutoffs → b ∣ n →
      ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 11 → p ∣ n →
        p ∉ insert b (insert 28770761984442367 coreWith599713149831883) → N ≤ p) := by
  have hn := h.2.ne'
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated hn hS
  obtain ⟨hP, E⟩ := kernel_balance_one h
    (Nat.mem_primeFactors.mpr ⟨by decide, hzn, hn⟩) (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
  have hmem {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp11 : p ≠ 11) (hd : p ∣ n) : p ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hp2, Nat.mem_primeFactors.mpr ⟨hp, hd, hn⟩⟩,
      by simpa using hp11⟩
  have hCore : coreWith599713149831883 ⊆ P :=
    Finset.insert_subset (hmem prime599713149831883 (by decide) (by decide) h599)
      (Finset.insert_subset (hmem prime237406436816383 (by decide) (by decide) h237)
        (core_subset_of_conditions h hS hm4 he4 hD h779 h870 h453 hThird hNo1714
          h1624 h2743 h165 h1965 h2078 h1663))
  have hClose {q : ℕ} (hq : q ∈ closePrimes) (hd : q ∣ n) : q ∈ P := by
    obtain ⟨hqp, hq2, hq11⟩ := closePrimes_prime q hq
    exact hmem hqp hq2 hq11 hd
  obtain ⟨hFloor, hCases⟩ := floor_and_cases_of_balance hP E hm4 he4 hCore
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp hp2 hp11 hd hout
    have hpP := hmem hp hp2 hp11 hd
    exact ⟨hFloor p hpP hout, hCases p hpP hout⟩
  · intro a ha b hb hab had hbd
    exact pair_mem_of_balance hP E hCore ha hb hab (hClose ha had) (hClose hb hbd)
  · intro a ha b hb c hc hab hbc had hbd hcd
    exact no_three_of_balance hP E hCore ha hb hc hab hbc (hClose ha had) (hClose hb hbd) (hClose hc hcd)
  · intro hSmallest b N hPair hDvd p hp hp2 hp11 hd hout
    have hb : b ∈ closePrimes :=
      (by decide : ∀ t ∈ smallestPairCutoffs, t.1 ∈ closePrimes) (b, N) hPair
    exact further_ge_after_smallest_pair_of_balance hP E hCore (hClose (by decide) hSmallest)
      (hClose hb hDvd) hPair (hmem hp hp2 hp11 hd) hout

end OMA.Erdos1052Z11DivisorsAfterCore41
