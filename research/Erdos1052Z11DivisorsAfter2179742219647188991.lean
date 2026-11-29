import Erdos1052Z11SupportedSieve217974At57541523965341613
import Erdos1052Z11SupportedSieve217974At57541523968855453
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11DivisorsAfter2179742219647188991

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAt10307263 (coreWith103)
open OMA.Erdos1052Z11CompatibilityAfter10307263 (coreWithTwo)
open OMA.Erdos1052Z11DivisorsAfter16630113370111 (core_subset_of_conditions)
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter870315433021320703 (coreWith870315433021320703)
open OMA.Erdos1052Z11ExactBalanceValuations (outside_residues_of_balance)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (lower_kill)
open private prime237406436816383 from Erdos1052Z11DivisorsAfter16630113370111
open private prime599713149831883 from Erdos1052Z11DivisorsAfterCore40
open private prime28770761984442367 prime57541523965341613 prime57541523968855453
  from Erdos1052Z11DivisorsAfterCore41
open private prime870315433021320703 from Erdos1052Z11DivisorsAfterSmallestPairsCore41
open private prime2179742219647188991 from Erdos1052Z11DivisorsAfter870315433021320703
open private valuation_eq from Erdos1052Z11Core43ValuationCertificates
open private factors_in_core_of_lt_twice_floor from Erdos1052Z11DivisorsAfterSmall1289301463Source
open private prime_of_lucas_list from Erdos1052PrimeIndexCertificates
open private lower_bound_of_extension from Erdos1052Z11After676147At493567Third
open private W from Erdos1052Z11Without240283

set_option maxRecDepth 22000
set_option maxHeartbeats 6500000
set_option exponentiation.threshold 512

def coreWith2179742219647188991 (b : ℕ) : Finset ℕ :=
  insert 2179742219647188991 (coreWith870315433021320703 b)

def closePrimes : Finset ℕ := {25364273089539473407, 40509232342592651263}

def candidateCutoffs (b : ℕ) : Finset (ℕ × ℕ) :=
  if b = 57541523965341613 then
    {(25364273089539473407, 106055467963126275282), (40509232342592651263, 41375604645159788762)}
  else {(25364273089539473407, 106055456026397033261), (40509232342592651263, 41375602828356319859)}

theorem floor_and_cases_of_balance {m e b : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hb : b ∈ partners)
    (hCore : coreWith2179742219647188991 b ⊆ P) :
    ∀ p ∈ P, p ∉ coreWith2179742219647188991 b →
      25364273089539473407 ≤ p ∧ (p ≤ 40937834332561810274 → p ∈ closePrimes) := by
  have hCap : ∀ b ∈ partners,
      (2 : ℚ) ≤ W (20468917166280905138 - 1) * ∏ q ∈ coreWith2179742219647188991 b, W q := by decide +kernel
  have hFloor (p : ℕ) (hp : p ∈ P) (hout : p ∉ coreWith2179742219647188991 b) :
      20468917166280905138 ≤ p :=
    lower_bound_of_extension hP E hCore (hCap b hb) hp hout
  intro p hp hout
  have hCases (hHi : p ≤ 40937834332561810274) : p ∈ closePrimes := by
    have hFac := factors_in_core_of_lt_twice_floor hP E hFloor hp
      ((Nat.succ_le_succ hHi).trans_lt (by decide : 40937834332561810275 < 2 * 20468917166280905138))
    have hbCases : b = 57541523965341613 ∨ b = 57541523968855453 := by
      simpa only [partners, Finset.mem_insert, Finset.mem_singleton] using hb
    rcases hbCases with rfl | rfl
    · exact OMA.Erdos1052Z11SupportedSieve217974At57541523965341613.interval_cases_of_balance
        hP E hm4 he4 hCore hp hout hFac (hFloor p hp hout) hHi
    · exact OMA.Erdos1052Z11SupportedSieve217974At57541523968855453.interval_cases_of_balance
        hP E hm4 he4 hCore hp hout hFac (hFloor p hp hout) hHi
  refine ⟨?_, hCases⟩
  by_cases hHi : p ≤ 40937834332561810274
  · exact (by decide : ∀ p ∈ closePrimes, 25364273089539473407 ≤ p) p (hCases hHi)
  · exact (by decide : 25364273089539473407 ≤ 40937834332561810274).trans (Nat.le_of_lt (lt_of_not_ge hHi))

theorem incompatible_of_balance {m e b : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ P)
    (h253 : 25364273089539473407 ∈ P) (h405 : 40509232342592651263 ∈ P) : False := by
  have hCap : ∀ b ∈ partners,
      (2 : ℚ) ≤ ∏ q ∈ insert 25364273089539473407
        (insert 40509232342592651263 (coreWith2179742219647188991 b)), W q := by decide +kernel
  exact lower_kill hP (by decide : Nat.Prime 11) E
    (Finset.insert_subset h253 (Finset.insert_subset h405 hCore)) (hCap b hb)

theorem further_ge_after_candidate_of_balance {m e b c N p : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ P)
    (hCase : (c, N) ∈ candidateCutoffs b) (hc : c ∈ P)
    (hp : p ∈ P) (hout : p ∉ insert c (coreWith2179742219647188991 b)) :
    N ≤ p := by
  have hCap : ∀ b ∈ partners, ∀ t ∈ candidateCutoffs b,
      (2 : ℚ) ≤ W (t.2 - 1) * ∏ q ∈ insert t.1 (coreWith2179742219647188991 b), W q := by decide +kernel
  exact lower_bound_of_extension hP E (Finset.insert_subset hc hCore)
    (hCap b hb (c, N) hCase) hp hout

private theorem core46_valuations {b c : ℕ} (hb : b ∈ partners) (hc : c ∈ closePrimes) :
    (∏ p ∈ insert c (coreWith2179742219647188991 b), (p + 1)).factorization 2 = 409 ∧
    (∏ p ∈ insert c (coreWith2179742219647188991 b), (p + 1)).factorization 11 =
      (if b = 57541523965341613 then 78 else 76) := by
  let e := fun b : ℕ => if b = 57541523965341613 then 78 else 76
  have hCert : ∀ b ∈ partners, ∀ c ∈ closePrimes,
      let Q := ∏ p ∈ insert c (coreWith2179742219647188991 b), (p + 1)
      2 ^ 409 ∣ Q ∧ ¬ 2 ^ 410 ∣ Q ∧ 11 ^ e b ∣ Q ∧ ¬ 11 ^ (e b + 1) ∣ Q := by decide +kernel
  obtain ⟨h2lo, h2hi, h11lo, h11hi⟩ := hCert b hb c hc
  exact ⟨valuation_eq Nat.prime_two h2lo h2hi, valuation_eq (by decide) h11lo h11hi⟩

/-- The extra 11-adic residue persists after the candidate exactly in the second profile. -/
theorem residues_after_candidate_of_balance {m e b c : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hCore : insert c (coreWith2179742219647188991 b) ⊆ P) :
    let D := P \ insert c (coreWith2179742219647188991 b)
    (∏ p ∈ D, (p + 1)).factorization 2 % 4 = 1 ∧
    (∏ p ∈ D, (p + 1)).factorization 11 % 4 = (if b = 57541523965341613 then 0 else 2) := by
  obtain ⟨h2, h11⟩ := outside_residues_of_balance hP E hm4 he4 hCore
  obtain ⟨hCore2, hCore11⟩ := core46_valuations hb hc
  rw [hCore2] at h2
  rw [hCore11] at h11
  exact ⟨h2, h11.trans (by split_ifs <;> decide)⟩

private theorem prime4642843 : (4642843 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 23) (by decide)
    [2, 3, 29, 26683] (by decide) _ (by decide) (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> norm_num

private theorem prime109095991 : (109095991 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 11) (fuel := 27) (by decide)
    [2, 3, 5, 151, 24083] (by decide) _ (by decide) (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num

private theorem prime1409126282752192967 : (1409126282752192967 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 61) (by decide)
    [2, 13, 107, 4642843, 109095991] (by decide) _ (by decide) (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> first | exact prime4642843 | exact prime109095991 | norm_num

private theorem prime25364273089539473407 : (25364273089539473407 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 3) (fuel := 65) (by decide)
    [2, 3, 3, 1409126282752192967] (by decide) _ (by decide) (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> first | exact prime1409126282752192967 | norm_num

private theorem prime4613617 : (4613617 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 23) (by decide)
    [2, 2, 2, 2, 3, 3, 7, 23, 199] (by decide) _ (by decide) (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private theorem prime9936872885239 : (9936872885239 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 3) (fuel := 44) (by decide)
    [2, 3, 13, 53, 521, 4613617] (by decide) _ (by decide) (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime4613617 | norm_num

private theorem prime40509232342592651263 : (40509232342592651263 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 3) (fuel := 66) (by decide)
    [2, 3, 3, 23, 43, 229, 9936872885239] (by decide) _ (by decide) (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime9936872885239 | norm_num

/-- The first interval of both 45-prime cores and the residual 11-adic requirement on n. -/
theorem cases_cutoffs_and_residues {n b : ℕ}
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
    (hb : b ∈ partners) (hbD : b ∣ n) (h870315 : 870315433021320703 ∣ n) (h217974 : 2179742219647188991 ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
    (∀ p ∈ P \ coreWith2179742219647188991 b,
      25364273089539473407 ≤ p ∧ (p ≤ 40937834332561810274 → p ∈ closePrimes)) ∧
    (25364273089539473407 ∣ n → ¬ 40509232342592651263 ∣ n) ∧
    (∀ c N : ℕ, (c, N) ∈ candidateCutoffs b → c ∣ n →
      let D := P \ insert c (coreWith2179742219647188991 b)
      (∀ p ∈ D, N ≤ p) ∧
        (∏ p ∈ D, (p + 1)).factorization 2 % 4 = 1 ∧
        (∏ p ∈ D, (p + 1)).factorization 11 % 4 = (if b = 57541523965341613 then 0 else 2) ∧
        (b = 57541523968855453 → 11 ^ 2 ∣ ∏ p ∈ D, (p + 1))) := by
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
  have hCore : coreWith2179742219647188991 b ⊆ P :=
    Finset.insert_subset (hmem prime2179742219647188991 (by decide) (by decide) h217974)
      (Finset.insert_subset (hmem prime870315433021320703 (by decide) (by decide) h870315)
        (Finset.insert_subset hPartner
          (Finset.insert_subset (hmem prime28770761984442367 (by decide) (by decide) h2877)
            (Finset.insert_subset (hmem prime599713149831883 (by decide) (by decide) h599)
              (Finset.insert_subset (hmem prime237406436816383 (by decide) (by decide) h237)
                (core_subset_of_conditions h hS hm4 he4 hD h779 h870 h453 hThird hNo1714
                  h1624 h2743 h165 h1965 h2078 h1663))))))
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨hpP, hout⟩ := Finset.mem_sdiff.mp hp
    exact floor_and_cases_of_balance hP E hm4 he4 hb hCore p hpP hout
  · intro h253 h405
    exact incompatible_of_balance hP E hb hCore
      (hmem prime25364273089539473407 (by decide) (by decide) h253)
      (hmem prime40509232342592651263 (by decide) (by decide) h405)
  · intro c N hCase hcD
    let D := P \ insert c (coreWith2179742219647188991 b)
    have hCheck : ∀ b ∈ partners, ∀ t ∈ candidateCutoffs b, t.1 ∈ closePrimes := by decide
    have hc := hCheck b hb (c, N) hCase
    have hcP : c ∈ P := by
      have hCases : c = 25364273089539473407 ∨ c = 40509232342592651263 := by
        simpa only [closePrimes, Finset.mem_insert, Finset.mem_singleton] using hc
      rcases hCases with rfl | rfl
      · exact hmem prime25364273089539473407 (by decide) (by decide) hcD
      · exact hmem prime40509232342592651263 (by decide) (by decide) hcD
    obtain ⟨hRes2, hRes11⟩ := residues_after_candidate_of_balance hP E hm4 he4 hb hc
      (Finset.insert_subset hcP hCore)
    refine ⟨?_, hRes2, hRes11, ?_⟩
    · intro p hp
      obtain ⟨hpP, hout⟩ := Finset.mem_sdiff.mp hp
      exact further_ge_after_candidate_of_balance hP E hb hCore hCase hcP hpP hout
    · intro heq
      have hPos : (∏ p ∈ D, (p + 1)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun p _ => Nat.succ_ne_zero p
      have hLower := hRes11 ▸ Nat.mod_le ((∏ p ∈ D, (p + 1)).factorization 11) 4
      rw [if_neg (fun h => (by decide : (57541523968855453 : ℕ) ≠ 57541523965341613) (heq.symm.trans h))] at hLower
      exact (Nat.Prime.pow_dvd_iff_le_factorization (by decide : Nat.Prime 11) hPos).mpr hLower

end OMA.Erdos1052Z11DivisorsAfter2179742219647188991
