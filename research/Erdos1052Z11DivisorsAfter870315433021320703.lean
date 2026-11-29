import Erdos1052Z11SupportedSieve870315At57541523965341613
import Erdos1052Z11SupportedSieve870315At57541523968855453
import Erdos1052Z11ValuationResiduesAfterCore43
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11DivisorsAfter870315433021320703

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAt10307263 (coreWith103)
open OMA.Erdos1052Z11CompatibilityAfter10307263 (coreWithTwo)
open OMA.Erdos1052Z11DivisorsAfter16630113370111 (core_subset_of_conditions)
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners coreWithSmallestPair)
open OMA.Erdos1052Z11ExactBalanceValuations (outside_residues_of_balance)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (lower_kill)
open private prime237406436816383 from Erdos1052Z11DivisorsAfter16630113370111
open private prime599713149831883 from Erdos1052Z11DivisorsAfterCore40
open private prime28770761984442367 prime57541523965341613 prime57541523968855453
  from Erdos1052Z11DivisorsAfterCore41
open private prime870315433021320703 from Erdos1052Z11DivisorsAfterSmallestPairsCore41
open private valuation_eq from Erdos1052Z11Core43ValuationCertificates
open private factors_in_core_of_lt_twice_floor from Erdos1052Z11DivisorsAfterSmall1289301463Source
open private prime_of_lucas_list from Erdos1052PrimeIndexCertificates
open private lower_bound_of_extension from Erdos1052Z11After676147At493567Third
open private W from Erdos1052Z11Without240283

set_option maxRecDepth 22000
set_option maxHeartbeats 6500000

def coreWith870315433021320703 (b : ℕ) : Finset ℕ :=
  insert 870315433021320703 (coreWithSmallestPair b)

def closePrimes (b : ℕ) : Finset ℕ :=
  if b = 57541523965341613 then OMA.Erdos1052Z11SupportedSieve870315At57541523965341613.closePrimes
  else OMA.Erdos1052Z11SupportedSieve870315At57541523968855453.closePrimes

def cutoffsWithoutEleven (b : ℕ) : Finset (ℕ × ℕ) :=
  if b = 57541523965341613 then
    {(2179742219647188991, 20468917610921396218), (2305843009213693951, 13523832257355846334)}
  else {(2179742219647188991, 20468917166280905138), (2305843009213693951, 13523832063258853375)}

theorem floor_and_cases_of_balance {m e b : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hb : b ∈ partners)
    (hCore : coreWith870315433021320703 b ⊆ P) :
    ∀ p ∈ P, p ∉ coreWith870315433021320703 b →
      2179742219647188991 ≤ p ∧ (p ≤ 3939920873685326188 → p ∈ closePrimes b) := by
  have hCap : ∀ b ∈ partners,
      (2 : ℚ) ≤ W (1969960436842663095 - 1) * ∏ q ∈ coreWith870315433021320703 b, W q := by decide +kernel
  have hFloor (p : ℕ) (hp : p ∈ P) (hout : p ∉ coreWith870315433021320703 b) :
      1969960436842663095 ≤ p :=
    lower_bound_of_extension hP E hCore (hCap b hb) hp hout
  intro p hp hout
  have hCases (hHi : p ≤ 3939920873685326188) : p ∈ closePrimes b := by
    have hFac := factors_in_core_of_lt_twice_floor hP E hFloor hp
      ((Nat.succ_le_succ hHi).trans_lt (by decide : 3939920873685326189 < 2 * 1969960436842663095))
    have hbCases : b = 57541523965341613 ∨ b = 57541523968855453 := by
      simpa only [partners, Finset.mem_insert, Finset.mem_singleton] using hb
    rcases hbCases with rfl | rfl
    · rw [closePrimes, if_pos rfl]
      exact OMA.Erdos1052Z11SupportedSieve870315At57541523965341613.interval_cases_of_balance
        hP E hm4 he4 hCore hp hout hFac (hFloor p hp hout) hHi
    · rw [closePrimes, if_neg (by decide : (57541523968855453 : ℕ) ≠ 57541523965341613)]
      exact OMA.Erdos1052Z11SupportedSieve870315At57541523968855453.interval_cases_of_balance
        hP E hm4 he4 hCore hp hout hFac (hFloor p hp hout) hHi
  refine ⟨?_, hCases⟩
  by_cases hHi : p ≤ 3939920873685326188
  · exact (by decide : ∀ b ∈ partners, ∀ p ∈ closePrimes b, 2179742219647188991 ≤ p) b hb p (hCases hHi)
  · exact (by decide : 2179742219647188991 ≤ 3939920873685326188).trans (Nat.le_of_lt (lt_of_not_ge hHi))

theorem at_most_one_of_balance {m e b p q : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ r ∈ P, r)
    (hb : b ∈ partners) (hCore : coreWith870315433021320703 b ⊆ P)
    (hp : p ∈ closePrimes b) (hq : q ∈ closePrimes b) (hne : p ≠ q)
    (hpP : p ∈ P) (hqP : q ∈ P) : False := by
  have hCap : ∀ b ∈ partners, ∀ p ∈ closePrimes b, ∀ q ∈ closePrimes b, p ≠ q →
      (2 : ℚ) ≤ ∏ r ∈ insert p (insert q (coreWith870315433021320703 b)), W r := by decide +kernel
  exact lower_kill hP (by decide : Nat.Prime 11) E
    (Finset.insert_subset hpP (Finset.insert_subset hqP hCore)) (hCap b hb p hp q hq hne)

private theorem core44_valuations {b : ℕ} (hb : b ∈ partners) :
    (∏ p ∈ coreWith870315433021320703 b, (p + 1)).factorization 2 = 362 ∧
    (∏ p ∈ coreWith870315433021320703 b, (p + 1)).factorization 11 =
      (if b = 57541523965341613 then 77 else 75) := by
  simp only [partners, Finset.mem_insert, Finset.mem_singleton] at hb
  rcases hb with rfl | rfl
  · constructor
    · refine valuation_eq Nat.prime_two ?_ ?_ <;> decide +kernel
    · rw [if_pos rfl]
      refine valuation_eq (by decide) ?_ ?_ <;> decide +kernel
  · constructor
    · refine valuation_eq Nat.prime_two ?_ ?_ <;> decide +kernel
    · rw [if_neg (by decide)]
      refine valuation_eq (by decide) ?_ ?_ <;> decide +kernel

/-- A further simple prime must supply 11 despite adding 870315433021320703. -/
theorem residues_and_eleven_source_of_balance {m e b : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hb : b ∈ partners) (hCore : coreWith870315433021320703 b ⊆ P) :
    let D := P \ coreWith870315433021320703 b
    (∏ p ∈ D, (p + 1)).factorization 2 % 4 = 0 ∧
    (∏ p ∈ D, (p + 1)).factorization 11 % 4 = (if b = 57541523965341613 then 1 else 3) ∧
    ∃ p ∈ D, 11 ∣ p + 1 ∧ 2678296387122728767 ≤ p := by
  let D := P \ coreWith870315433021320703 b
  obtain ⟨h2, h11⟩ := outside_residues_of_balance hP E hm4 he4 hCore
  obtain ⟨hCore2, hCore11⟩ := core44_valuations hb
  rw [hCore2] at h2
  rw [hCore11] at h11
  have hRes11 : (∏ p ∈ D, (p + 1)).factorization 11 % 4 =
      (if b = 57541523965341613 then 1 else 3) := h11.trans (by split_ifs <;> decide)
  have hPrime : Nat.Prime 11 := by decide
  have hPos : (∏ p ∈ D, (p + 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p _ => Nat.succ_ne_zero p
  have hLower := hRes11 ▸ Nat.mod_le ((∏ p ∈ D, (p + 1)).factorization 11) 4
  have hPosVal : 1 ≤ (if b = 57541523965341613 then 1 else 3) := by split_ifs <;> decide
  have hDvd := (hPrime.dvd_iff_one_le_factorization hPos).mpr (hPosVal.trans hLower)
  obtain ⟨p, hp, hp11⟩ := (hPrime.prime.dvd_finsetProd_iff (fun p => p + 1)).mp hDvd
  refine ⟨h2, hRes11, p, hp, hp11, ?_⟩
  by_cases hHi : p ≤ 3939920873685326188
  · obtain ⟨hpP, hout⟩ := Finset.mem_sdiff.mp hp
    have hCases := (floor_and_cases_of_balance hP E hm4 he4 hb hCore p hpP hout).2 hHi
    exact (by decide : ∀ b ∈ partners, ∀ p ∈ closePrimes b, 11 ∣ p + 1 → 2678296387122728767 ≤ p)
      b hb p hCases hp11
  · exact (by decide : 2678296387122728767 ≤ 3939920873685326188).trans (Nat.le_of_lt (lt_of_not_ge hHi))

private theorem prime208787568931723 : (208787568931723 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 20) (fuel := 48) (by decide)
    [2, 3, 11, 17, 41, 223063, 20347] (by decide) _ (by decide) (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private theorem prime2505450827180677 : (2505450827180677 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 52) (by decide)
    [2, 2, 3, 208787568931723] (by decide) _ (by decide) (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> first | exact prime208787568931723 | norm_num

private theorem prime2179742219647188991 : (2179742219647188991 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 61) (by decide)
    [2, 3, 5, 29, 2505450827180677] (by decide) _ (by decide) (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> first | exact prime2505450827180677 | norm_num

private theorem prime2305843009213693951 : (2305843009213693951 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 37) (fuel := 61) (by decide)
    [2, 3, 3, 5, 5, 7, 11, 13, 31, 41, 61, 151, 331, 1321] (by decide) _ (by decide) (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private theorem prime2247433 : (2247433 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 10) (fuel := 22) (by decide)
    [2, 2, 2, 3, 11, 8513] (by decide) _ (by decide) (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private theorem prime5079198581 : (5079198581 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 33) (by decide)
    [2, 2, 5, 113, 2247433] (by decide) _ (by decide) (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> first | exact prime2247433 | norm_num

private theorem prime2678296387122728767 : (2678296387122728767 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 3) (fuel := 62) (by decide)
    [2, 3, 3, 19, 73, 21121, 5079198581] (by decide) _ (by decide) (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime5079198581 | norm_num

private theorem prime751244983 : (751244983 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 30) (by decide)
    [2, 3, 1741, 71917] (by decide) _ (by decide) (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> norm_num

private theorem prime3004979933 : (3004979933 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 32) (by decide)
    [2, 2, 751244983] (by decide) _ (by decide) (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> first | exact prime751244983 | norm_num

private theorem prime42069719063 : (42069719063 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 36) (by decide)
    [2, 7, 3004979933] (by decide) _ (by decide) (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> first | exact prime3004979933 | norm_num

private theorem prime2678296388368544767 : (2678296388368544767 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 3) (fuel := 62) (by decide)
    [2, 3, 3, 53, 66733, 42069719063] (by decide) _ (by decide) (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime42069719063 | norm_num

private theorem prime1433539 : (1433539 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 21) (by decide)
    [2, 3, 3, 3, 3, 8849] (by decide) _ (by decide) (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private theorem prime83145263 : (83145263 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 27) (by decide)
    [2, 29, 1433539] (by decide) _ (by decide) (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> first | exact prime1433539 | norm_num

private theorem prime3110910636713910271 : (3110910636713910271 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 3) (fuel := 62) (by decide)
    [2, 3, 5, 19, 37, 503, 3527, 83145263] (by decide) _ (by decide) (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime83145263 | norm_num

private theorem prime1015753 : (1015753 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 20) (by decide)
    [2, 2, 2, 3, 42323] (by decide) _ (by decide) (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num

private theorem prime14192438145997 : (14192438145997 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 44) (by decide)
    [2, 2, 3, 11, 151, 701, 1015753] (by decide) _ (by decide) (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1015753 | norm_num

private theorem prime3192872809704945091 : (3192872809704945091 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 62) (by decide)
    [2, 3, 5, 7499, 14192438145997] (by decide) _ (by decide) (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> first | exact prime14192438145997 | norm_num

private theorem prime4771699 : (4771699 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 23) (by decide)
    [2, 3, 19, 19, 2203] (by decide) _ (by decide) (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num

private theorem prime3662983 : (3662983 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 3) (fuel := 22) (by decide)
    [2, 3, 3, 3, 3, 3, 7537] (by decide) _ (by decide) (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private theorem prime219778981 : (219778981 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 13) (fuel := 28) (by decide)
    [2, 2, 3, 5, 3662983] (by decide) _ (by decide) (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> first | exact prime3662983 | norm_num

private theorem prime3290880673428660223 : (3290880673428660223 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 3) (fuel := 62) (by decide)
    [2, 3, 523, 4771699, 219778981] (by decide) _ (by decide) (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> first | exact prime4771699 | exact prime219778981 | norm_num

private theorem further_prime {b p : ℕ} (hb : b ∈ partners) (hp : p ∈ closePrimes b) :
    p.Prime ∧ p ≠ 2 ∧ p ≠ 11 := by
  have hUnion : ∀ b ∈ partners, ∀ p ∈ closePrimes b,
      p = 2179742219647188991 ∨ p = 2305843009213693951 ∨ p = 2678296387122728767 ∨
      p = 2678296388368544767 ∨ p = 3110910636713910271 ∨ p = 3192872809704945091 ∨
      p = 3290880673428660223 := by decide
  rcases hUnion b hb p hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨prime2179742219647188991, by decide, by decide⟩
  · exact ⟨prime2305843009213693951, by decide, by decide⟩
  · exact ⟨prime2678296387122728767, by decide, by decide⟩
  · exact ⟨prime2678296388368544767, by decide, by decide⟩
  · exact ⟨prime3110910636713910271, by decide, by decide⟩
  · exact ⟨prime3192872809704945091, by decide, by decide⟩
  · exact ⟨prime3290880673428660223, by decide, by decide⟩

/-- The interval, the residue obstruction and its sharpened witness cutoffs on n. -/
theorem cases_and_eleven_source {n b : ℕ}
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
    (h237 : 237406436816383 ∣ n) (h599 : 599713149831883 ∣ n) (h2877 : 28770761984442367 ∣ n)
    (hb : b ∈ partners) (hbD : b ∣ n) (h870315 : 870315433021320703 ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
    let D := P \ coreWith870315433021320703 b
    (∀ p ∈ D, 2179742219647188991 ≤ p ∧ (p ≤ 3939920873685326188 → p ∈ closePrimes b)) ∧
    (∀ p ∈ closePrimes b, ∀ q ∈ closePrimes b, p ≠ q → p ∣ n → ¬ q ∣ n) ∧
    (∏ p ∈ D, (p + 1)).factorization 2 % 4 = 0 ∧
    (∏ p ∈ D, (p + 1)).factorization 11 % 4 = (if b = 57541523965341613 then 1 else 3) ∧
    (∃ p ∈ D, 11 ∣ p + 1 ∧ 2678296387122728767 ≤ p) ∧
    (∀ c N : ℕ, (c, N) ∈ cutoffsWithoutEleven b → c ∣ n →
      ∃ p ∈ P \ insert c (coreWith870315433021320703 b), 11 ∣ p + 1 ∧ N ≤ p) := by
  have hn := h.2.ne'
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated hn hS
  obtain ⟨hP, E⟩ := kernel_balance_one h
    (Nat.mem_primeFactors.mpr ⟨by decide, hzn, hn⟩) (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
  have hmem {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp11 : p ≠ 11) (hd : p ∣ n) : p ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hp2, Nat.mem_primeFactors.mpr ⟨hp, hd, hn⟩⟩,
      by simpa using hp11⟩
  have hPartner : b ∈ P := by
    have hbCases : b = 57541523965341613 ∨ b = 57541523968855453 := by
      simpa only [partners, Finset.mem_insert, Finset.mem_singleton] using hb
    rcases hbCases with rfl | rfl
    · exact hmem prime57541523965341613 (by decide) (by decide) hbD
    · exact hmem prime57541523968855453 (by decide) (by decide) hbD
  have hCore : coreWith870315433021320703 b ⊆ P :=
    Finset.insert_subset (hmem prime870315433021320703 (by decide) (by decide) h870315)
      (Finset.insert_subset hPartner
        (Finset.insert_subset (hmem prime28770761984442367 (by decide) (by decide) h2877)
          (Finset.insert_subset (hmem prime599713149831883 (by decide) (by decide) h599)
            (Finset.insert_subset (hmem prime237406436816383 (by decide) (by decide) h237)
              (core_subset_of_conditions h hS hm4 he4 hD h779 h870 h453 hThird hNo1714
                h1624 h2743 h165 h1965 h2078 h1663)))))
  have hClose {q : ℕ} (hq : q ∈ closePrimes b) (hd : q ∣ n) : q ∈ P := by
    obtain ⟨hqp, hq2, hq11⟩ := further_prime hb hq
    exact hmem hqp hq2 hq11 hd
  obtain ⟨h2, h11, hExists⟩ := residues_and_eleven_source_of_balance hP E hm4 he4 hb hCore
  refine ⟨?_, ?_, h2, h11, hExists, ?_⟩
  · intro p hp
    obtain ⟨hpP, hout⟩ := Finset.mem_sdiff.mp hp
    exact floor_and_cases_of_balance hP E hm4 he4 hb hCore p hpP hout
  · intro p hp q hq hne hpD hqD
    exact at_most_one_of_balance hP E hb hCore hp hq hne (hClose hp hpD) (hClose hq hqD)
  · intro c N hRow hcD
    have hRows : ∀ b ∈ partners, ∀ t ∈ cutoffsWithoutEleven b,
        t.1 ∈ closePrimes b ∧ ¬ 11 ∣ t.1 + 1 ∧
          (2 : ℚ) ≤ W (t.2 - 1) * ∏ q ∈ insert t.1 (coreWith870315433021320703 b), W q := by
      decide +kernel
    obtain ⟨hc, hNo11, hCap⟩ := hRows b hb (c, N) hRow
    obtain ⟨p, hp, hDvd, _⟩ := hExists
    obtain ⟨hpP, hout⟩ := Finset.mem_sdiff.mp hp
    have hout' : p ∉ insert c (coreWith870315433021320703 b) := by
      intro h
      exact (Finset.mem_insert.mp h).elim (fun heq => hNo11 (heq ▸ hDvd)) hout
    exact ⟨p, Finset.mem_sdiff.mpr ⟨hpP, hout'⟩, hDvd,
      lower_bound_of_extension hP E (Finset.insert_subset (hClose hc hcD) hCore) hCap hpP hout'⟩

end OMA.Erdos1052Z11DivisorsAfter870315433021320703
