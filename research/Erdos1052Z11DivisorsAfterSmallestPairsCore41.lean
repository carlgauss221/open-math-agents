import Erdos1052Z11SupportedSieveAfter57541523965341613
import Erdos1052Z11SupportedSieveAfter57541523968855453
import Erdos1052Z11DivisorsAfterCore41
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAt10307263 (coreWith103)
open OMA.Erdos1052Z11CompatibilityAfter10307263 (coreWithTwo)
open OMA.Erdos1052Z11DivisorsAfter16630113370111 (coreWith237406436816383 core_subset_of_conditions)
open OMA.Erdos1052Z11SupportedSieveAfterCore41 (coreWith599713149831883)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (lower_kill)
open private prime237406436816383 from Erdos1052Z11DivisorsAfter16630113370111
open private prime599713149831883 from Erdos1052Z11DivisorsAfterCore40
open private prime28770761984442367 prime57541523965341613 prime57541523968855453
  from Erdos1052Z11DivisorsAfterCore41
open private factors_in_core_of_lt_twice_floor from Erdos1052Z11DivisorsAfterSmall1289301463Source
open private prime_of_lucas_list from Erdos1052PrimeIndexCertificates
open private lower_bound_of_extension from Erdos1052Z11After676147At493567Third
open private W from Erdos1052Z11Without240283

set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

def partners : Finset ℕ := {57541523965341613, 57541523968855453}

def coreWithSmallestPair (b : ℕ) : Finset ℕ :=
  insert b (insert 28770761984442367 coreWith599713149831883)

def closePrimes (b : ℕ) : Finset ℕ :=
  if b = 57541523965341613 then OMA.Erdos1052Z11SupportedSieveAfter57541523965341613.closePrimes
  else OMA.Erdos1052Z11SupportedSieveAfter57541523968855453.closePrimes

def outsideFloor (b : ℕ) : ℕ :=
  if b = 57541523965341613 then 669574097092136191 else 749284243929300991

def candidateCutoffs (b : ℕ) : Finset (ℕ × ℕ) :=
  if b = 57541523965341613 then
    {(669574097092136191, 6129463536660635079),
      (749284243929300991, 3105338378722488616), (870315433021320703, 1969960440961117592)}
  else {(749284243929300991, 3105338368488683963), (870315433021320703, 1969960436842663095)}

/-- The two product floors give the same initial interval for the supported sieve. -/
theorem floor_and_cases_of_balance {m e b : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hb : b ∈ partners)
    (hCore : coreWithSmallestPair b ⊆ P) :
    ∀ p ∈ P, p ∉ coreWithSmallestPair b →
      outsideFloor b ≤ p ∧ (p ≤ 1207267919864204192 → p ∈ closePrimes b) := by
  have hCap : ∀ b ∈ partners,
      (2 : ℚ) ≤ W (603633959932102097 - 1) * ∏ q ∈ coreWithSmallestPair b, W q := by decide +kernel
  have hFloor (p : ℕ) (hp : p ∈ P) (hout : p ∉ coreWithSmallestPair b) :
      603633959932102097 ≤ p :=
    lower_bound_of_extension hP E hCore (hCap b hb) hp hout
  intro p hp hout
  have hCases (hHi : p ≤ 1207267919864204192) : p ∈ closePrimes b := by
    have hFac := factors_in_core_of_lt_twice_floor hP E hFloor hp
      ((Nat.succ_le_succ hHi).trans_lt (by decide : 1207267919864204193 < 2 * 603633959932102097))
    have hbCases : b = 57541523965341613 ∨ b = 57541523968855453 := by
      simpa only [partners, Finset.mem_insert, Finset.mem_singleton] using hb
    rcases hbCases with rfl | rfl
    · rw [closePrimes, if_pos rfl]
      exact OMA.Erdos1052Z11SupportedSieveAfter57541523965341613.interval_cases_of_balance
        hP E hm4 he4 hCore hp hout hFac (hFloor p hp hout) hHi
    · rw [closePrimes, if_neg (by decide : (57541523968855453 : ℕ) ≠ 57541523965341613)]
      exact OMA.Erdos1052Z11SupportedSieveAfter57541523968855453.interval_cases_of_balance
        hP E hm4 he4 hCore hp hout hFac (hFloor p hp hout) hHi
  refine ⟨?_, hCases⟩
  by_cases hHi : p ≤ 1207267919864204192
  · have hCheck : ∀ b ∈ partners, ∀ p ∈ closePrimes b, outsideFloor b ≤ p := by decide
    exact hCheck b hb p (hCases hHi)
  · have hCheck : ∀ b ∈ partners, outsideFloor b ≤ 1207267919864204192 := by decide
    exact (hCheck b hb).trans (Nat.le_of_lt (lt_of_not_ge hHi))

/-- Any two distinct candidates in the same profile are incompatible. -/
theorem at_most_one_of_balance {m e b p q : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ r ∈ P, r)
    (hb : b ∈ partners) (hCore : coreWithSmallestPair b ⊆ P)
    (hp : p ∈ closePrimes b) (hq : q ∈ closePrimes b) (hne : p ≠ q)
    (hpP : p ∈ P) (hqP : q ∈ P) : False := by
  have hCap : ∀ b ∈ partners, ∀ p ∈ closePrimes b, ∀ q ∈ closePrimes b, p ≠ q →
      (2 : ℚ) ≤ ∏ r ∈ insert p (insert q (coreWithSmallestPair b)), W r := by decide +kernel
  exact lower_kill hP (by decide : Nat.Prime 11) E
    (Finset.insert_subset hpP (Finset.insert_subset hqP hCore)) (hCap b hb p hp q hq hne)

theorem further_ge_after_candidate_of_balance {m e b c N p : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hb : b ∈ partners) (hCore : coreWithSmallestPair b ⊆ P)
    (hCase : (c, N) ∈ candidateCutoffs b) (hc : c ∈ P)
    (hp : p ∈ P) (hout : p ∉ insert c (coreWithSmallestPair b)) :
    N ≤ p := by
  have hCap : ∀ b ∈ partners, ∀ t ∈ candidateCutoffs b,
      (2 : ℚ) ≤ W (t.2 - 1) * ∏ q ∈ insert t.1 (coreWithSmallestPair b), W q := by decide +kernel
  exact lower_bound_of_extension hP E (Finset.insert_subset hc hCore)
    (hCap b hb (c, N) hCase) hp hout

private theorem prime3056791 : (3056791 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 22) (by decide)
    [2, 3, 5, 11, 59, 157] (by decide) _ (by decide) (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private theorem prime10475599 : (10475599 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 24) (by decide)
    [2, 3, 7, 249419] (by decide) _ (by decide) (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> norm_num

private theorem prime669574097092136191 : (669574097092136191 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 3) (fuel := 60) (by decide)
    [2, 3, 5, 17, 41, 3056791, 10475599] (by decide) _ (by decide) (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime3056791 | exact prime10475599 | norm_num

private theorem prime75702463 : (75702463 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 27) (by decide)
    [2, 3, 11, 17, 109, 619] (by decide) _ (by decide) (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private theorem prime887535676213 : (887535676213 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 40) (by decide)
    [2, 2, 3, 977, 75702463] (by decide) _ (by decide) (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> first | exact prime75702463 | norm_num

private theorem prime749284243929300991 : (749284243929300991 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 60) (by decide)
    [2, 3, 5, 107, 263, 887535676213] (by decide) _ (by decide) (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime887535676213 | norm_num

private theorem prime1558128653 : (1558128653 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 31) (by decide)
    [2, 2, 23, 173, 223, 439] (by decide) _ (by decide) (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private theorem prime71069364120637 : (71069364120637 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 47) (by decide)
    [2, 2, 3, 3, 7, 181, 1558128653] (by decide) _ (by decide) (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1558128653 | norm_num

private theorem prime870315433021320703 : (870315433021320703 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 3) (fuel := 60) (by decide)
    [2, 3, 13, 157, 71069364120637] (by decide) _ (by decide) (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> first | exact prime71069364120637 | norm_num

private theorem further_prime {b p : ℕ} (hb : b ∈ partners) (hp : p ∈ closePrimes b) :
    p.Prime ∧ p ≠ 2 ∧ p ≠ 11 := by
  have hUnion : ∀ b ∈ partners, ∀ p ∈ closePrimes b,
      p = 669574097092136191 ∨ p = 749284243929300991 ∨ p = 870315433021320703 := by decide
  rcases hUnion b hb p hp with rfl | rfl | rfl
  · exact ⟨prime669574097092136191, by decide, by decide⟩
  · exact ⟨prime749284243929300991, by decide, by decide⟩
  · exact ⟨prime870315433021320703, by decide, by decide⟩

/-- Both 43-prime profiles have a finite first interval with mutually exclusive candidates. -/
theorem cases_and_cutoffs {n b : ℕ}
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
    (hb : b ∈ partners) (hbD : b ∣ n) :
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 11 → p ∣ n → p ∉ coreWithSmallestPair b →
      outsideFloor b ≤ p ∧ (p ≤ 1207267919864204192 → p ∈ closePrimes b)) ∧
    (∀ p ∈ closePrimes b, ∀ q ∈ closePrimes b, p ≠ q → p ∣ n → ¬ q ∣ n) ∧
    (∀ c N : ℕ, (c, N) ∈ candidateCutoffs b → c ∣ n →
      ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 11 → p ∣ n → p ∉ insert c (coreWithSmallestPair b) → N ≤ p) := by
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
  have hCore : coreWithSmallestPair b ⊆ P :=
    Finset.insert_subset hPartner
      (Finset.insert_subset (hmem prime28770761984442367 (by decide) (by decide) h2877)
        (Finset.insert_subset (hmem prime599713149831883 (by decide) (by decide) h599)
          (Finset.insert_subset (hmem prime237406436816383 (by decide) (by decide) h237)
            (core_subset_of_conditions h hS hm4 he4 hD h779 h870 h453 hThird hNo1714
              h1624 h2743 h165 h1965 h2078 h1663))))
  have hClose {q : ℕ} (hq : q ∈ closePrimes b) (hd : q ∣ n) : q ∈ P := by
    obtain ⟨hqp, hq2, hq11⟩ := further_prime hb hq
    exact hmem hqp hq2 hq11 hd
  refine ⟨?_, ?_, ?_⟩
  · intro p hp hp2 hp11 hd hout
    exact floor_and_cases_of_balance hP E hm4 he4 hb hCore p (hmem hp hp2 hp11 hd) hout
  · intro a ha c hc hne had hcd
    exact at_most_one_of_balance hP E hb hCore ha hc hne (hClose ha had) (hClose hc hcd)
  · intro c N hCase hDvd p hp hp2 hp11 hd hout
    have hSupports : ∀ b ∈ partners, ∀ t ∈ candidateCutoffs b, t.1 ∈ closePrimes b := by decide
    exact further_ge_after_candidate_of_balance hP E hb hCore hCase
      (hClose (hSupports b hb (c, N) hCase) hDvd) (hmem hp hp2 hp11 hd) hout

end OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41
