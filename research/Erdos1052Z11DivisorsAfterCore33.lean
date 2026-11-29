import Erdos1052Z11SupportedSieveAfterCore33
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11DivisorsAfterCore33

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAt10307263 (coreWith103)
open OMA.Erdos1052Z11CompatibilityAfter10307263 (coreWithTwo)
open OMA.Erdos1052Z11NextUpperAfter453519571 (coreWith453)
open OMA.Erdos1052Z11SieveAfter738197503 (coreWith738)
open OMA.Erdos1052Z11SieveAfterFifth907039141 (coreWithBothCandidates coreWithSixth coreWithFifth)
open OMA.Erdos1052Z11BothSixthCandidates (coreWithout1714871047ThroughEighth)
open OMA.Erdos1052Z11AfterMissing1714871047
  (coreThroughNinth coreThroughTenth coreThroughEleventh coreThroughTwelfth
    ordered_divisors_and_cutoff further_ge_of_balance)
open OMA.Erdos1052Z11SupportedSieveAfterCore33 (interval_cases_of_balance)
open OMA.Erdos1052Z11CloseFourth907039141 (fourth_divisor)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts two_mul_le kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (lower_kill)
open private core_primes from Erdos1052Z11LeastAfter10307263
open private prime77948683 prime87093247 from Erdos1052Z11SourcesAt46137211
open private prime453519571 from Erdos1052Z11FourthAfter453519571
open private prime907039141 from Erdos1052Z11FifthAfter907039141
open private prime959512447 prime1289301463 from Erdos1052Z11AfterMissing1714871047
open private prime2147477503 prime2147483647 prime2618044087 prime3429742051 prime3832102867
  from Erdos1052Z11LowerCutAtSixth959512447
open private supported_eleven two_dvd_succ from Erdos1052Z11UniqueSource862117
open private single_cofactor from Erdos1052Z11SieveAfter738197503And1289301463
open private prime_of_lucas_list from Erdos1052PrimeIndexCertificates
open private W from Erdos1052Z11Without240283
open private lower_bound_of_extension from Erdos1052Z11After676147At493567Third

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem prime16240345087 : (16240345087 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 3) (fuel := 34) (by decide)
    [2, 3, 7, 7, 97, 613, 929] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private theorem prime27437936767 : (27437936767 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 3) (fuel := 35) (by decide)
    [2, 3, 39043, 117127] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> norm_num

private theorem prime32480690173 : (32480690173 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 35) (by decide)
    [2, 2, 3, 7, 7, 97, 613, 929] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

theorem coreThroughTwelfth_primes (h738 : (738197503 : ℕ).Prime)
    {p : ℕ} (hp : p ∈ coreThroughTwelfth) : p.Prime ∧ p ≠ 2 ∧ p ≠ 11 := by
  simp only [coreThroughTwelfth, coreThroughEleventh, coreThroughTenth, coreThroughNinth,
    coreWithout1714871047ThroughEighth, coreWithBothCandidates, coreWithSixth, coreWithFifth,
    coreWith738, coreWith453, coreWithTwo, Finset.mem_insert] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hCore
  · exact ⟨prime3832102867, by decide, by decide⟩
  · exact ⟨prime3429742051, by decide, by decide⟩
  · exact ⟨prime2618044087, by decide, by decide⟩
  · exact ⟨prime2147483647, by decide, by decide⟩
  · exact ⟨prime2147477503, by decide, by decide⟩
  · exact ⟨prime1289301463, by decide, by decide⟩
  · exact ⟨prime959512447, by decide, by decide⟩
  · exact ⟨prime907039141, by decide, by decide⟩
  · exact ⟨h738, by decide, by decide⟩
  · exact ⟨prime453519571, by decide, by decide⟩
  · exact ⟨prime87093247, by decide, by decide⟩
  · exact ⟨prime77948683, by decide, by decide⟩
  · exact core_primes p hCore

private theorem first_window_factor_bound {c : ℕ} (hc : 2 * c ≤ 19022903193) :
    c < 9511451597 := by omega

private theorem second_window_factor_bound {c : ℕ} (hc : 2 * c ≤ 38045806385) :
    c ≤ 19022903192 := by omega

/-- In the first interval, an outside factor of p+1 would be below the product cutoff. -/
theorem first_window_of_balance {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hCore : coreThroughTwelfth ⊆ P)
    (hp : p ∈ P) (hout : p ∉ coreThroughTwelfth) (hHi : p ≤ 19022903192) :
    p = 16240345087 := by
  have hF := facts hP (supported_eleven (e := e)) E
  have hFactors (c : ℕ) (hc : c.Prime) (hc2 : c ≠ 2) (hc11 : c ≠ 11) (hd : c ∣ p + 1) :
      c ∈ coreThroughTwelfth := by
    have hcP := hF.1 c hc hc2 (by simpa using hc11) p hp hd
    have hc2le := two_mul_le hc hc2 (hP p hp).1 (hP p hp).2 hd
    have hcLt := first_window_factor_bound (hc2le.trans (Nat.succ_le_succ hHi))
    by_contra hOut
    exact (not_le_of_gt hcLt) (further_ge_of_balance hP E hCore hcP hOut)
  rcases interval_cases_of_balance hP E hm4 he4 hCore hp hout hFactors
    (further_ge_of_balance hP E hCore hp hout) (hHi.trans (by decide)) with rfl | rfl
  · rfl
  · exact ((by decide : ¬ 27437936767 ≤ 19022903192) hHi).elim

/-- The second interval permits one additional outside factor in p+1, namely 16240345087. -/
theorem small_cases_of_balance {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hCore : coreThroughTwelfth ⊆ P)
    (hp : p ∈ P) (hout : p ∉ coreThroughTwelfth) (hHi : p ≤ 38045806384) :
    p = 16240345087 ∨ p = 27437936767 ∨ p = 32480690173 := by
  by_cases hp3248 : p = 32480690173
  · exact Or.inr (Or.inr hp3248)
  have hF := facts hP (supported_eleven (e := e)) E
  have hFactors (c : ℕ) (hc : c.Prime) (hc2 : c ≠ 2) (hc11 : c ≠ 11) (hd : c ∣ p + 1) :
      c ∈ coreThroughTwelfth := by
    by_contra hOut
    have hcP := hF.1 c hc hc2 (by simpa using hc11) p hp hd
    have hc2le := two_mul_le hc hc2 (hP p hp).1 (hP p hp).2 hd
    have hcHi := second_window_factor_bound (hc2le.trans (Nat.succ_le_succ hHi))
    have hcEq := first_window_of_balance hP E hm4 he4 hCore hcP hOut hcHi
    subst c
    have hp2 := two_dvd_succ ((hP p hp).1.odd_of_ne_two (hP p hp).2)
    obtain ⟨k, hk⟩ := (by decide : Nat.Coprime 2 16240345087).mul_dvd_of_dvd_of_dvd hp2 hd
    have heq := single_cofactor
      ((Nat.succ_le_succ hHi).trans_lt (by decide : 38045806385 < 2 * (2 * 16240345087))) hk
    exact hp3248 heq
  exact (interval_cases_of_balance hP E hm4 he4 hCore hp hout hFactors
    (further_ge_of_balance hP E hCore hp hout) hHi).imp id Or.inl

def coreWith16240345087 : Finset ℕ := insert 16240345087 coreThroughTwelfth

def coreWith16240345087And27437936767 : Finset ℕ := insert 27437936767 coreWith16240345087

def coreWith16240345087And32480690173 : Finset ℕ := insert 32480690173 coreWith16240345087

/-- The tight interval on simple divisors of n, implications among the three possibilities,
and further product cutoffs for the compatible pairs. -/
theorem divisor_cases {n : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hD : ∀ q ∈ coreWith103, q ∣ n) (h779 : 77948683 ∣ n) (h870 : 87093247 ∣ n)
    (h453 : 453519571 ∣ n)
    (hThird : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ n →
      q ∉ coreWithTwo → 453519571 ≤ q)
    (hNo1714 : ¬ 1714871047 ∣ n) :
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 11 → p ∣ n → p ∉ coreThroughTwelfth →
      p ≤ 38045806384 → p = 16240345087 ∨ p = 27437936767 ∨ p = 32480690173) ∧
    (32480690173 ∣ n → 16240345087 ∣ n) ∧
    (16240345087 ∣ n → 27437936767 ∣ n → ¬ 32480690173 ∣ n) ∧
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 11 → p ∣ n → p ∉ coreThroughTwelfth → 16240345087 ≤ p) ∧
    (¬ 16240345087 ∣ n → ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 11 → p ∣ n →
      p ∉ coreThroughTwelfth → 27437936767 ≤ p) ∧
    (16240345087 ∣ n → 27437936767 ∣ n → ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 11 → p ∣ n →
      p ∉ coreWith16240345087And27437936767 → 140538502058 ≤ p) ∧
    (32480690173 ∣ n → ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 11 → p ∣ n →
      p ∉ coreWith16240345087And32480690173 → 78284910556 ≤ p) := by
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
  obtain ⟨h738, _, _, _⟩ := fourth_divisor h hS hm4 he4 hD h779 h870 h453 hThird
  have hCoreD := (ordered_divisors_and_cutoff h hS hm4 he4 hD h779 h870 h453 hThird hNo1714).2.1
  have hCore : coreThroughTwelfth ⊆ P := by
    intro q hq
    obtain ⟨hqPrime, hq2, hq11⟩ := coreThroughTwelfth_primes h738 hq
    exact hmem hqPrime hq2 hq11 (hCoreD q hq)
  have hCases (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hp11 : p ≠ 11) (hd : p ∣ n)
      (hout : p ∉ coreThroughTwelfth) (hHi : p ≤ 38045806384) :
      p = 16240345087 ∨ p = 27437936767 ∨ p = 32480690173 :=
    small_cases_of_balance hP E hm4 he4 hCore (hmem hp hp2 hp11 hd) hout hHi
  have hForces1624 (h3248 : 32480690173 ∣ n) : 16240345087 ∣ n :=
    hpd ((facts hP (supported_eleven (e := n.factorization 11)) E).1
      16240345087 prime16240345087 (by decide) (by decide) 32480690173
      (hmem prime32480690173 (by decide) (by decide) h3248) (by decide))
  have hC1624 (h1624 : 16240345087 ∣ n) : coreWith16240345087 ⊆ P :=
    Finset.insert_subset (hmem prime16240345087 (by decide) (by decide) h1624) hCore
  have hC2743 (h1624 : 16240345087 ∣ n) (h2743 : 27437936767 ∣ n) :
      coreWith16240345087And27437936767 ⊆ P := Finset.insert_subset
    (hmem prime27437936767 (by decide) (by decide) h2743) (hC1624 h1624)
  refine ⟨hCases, hForces1624, ?_, ?_, ?_, ?_, ?_⟩
  · intro h1624 h2743 h3248
    exact lower_kill hP (by decide : Nat.Prime 11) E
      (Finset.insert_subset (hmem prime32480690173 (by decide) (by decide) h3248) (hC2743 h1624 h2743))
      (by decide +kernel)
  · intro p hp hp2 hp11 hd hout
    by_cases hHi : p ≤ 38045806384
    · rcases hCases p hp hp2 hp11 hd hout hHi with rfl | rfl | rfl <;> decide
    · exact (by decide : 16240345087 ≤ 38045806384).trans (Nat.le_of_lt (lt_of_not_ge hHi))
  · intro hNo1624 p hp hp2 hp11 hd hout
    by_cases hHi : p ≤ 38045806384
    · rcases hCases p hp hp2 hp11 hd hout hHi with rfl | rfl | rfl
      · exact (hNo1624 hd).elim
      · exact le_rfl
      · exact (hNo1624 (hForces1624 hd)).elim
    · exact (by decide : 27437936767 ≤ 38045806384).trans (Nat.le_of_lt (lt_of_not_ge hHi))
  · intro h1624 h2743 p hp hp2 hp11 hd hout
    exact lower_bound_of_extension hP E (hC2743 h1624 h2743) (by decide +kernel)
      (hmem hp hp2 hp11 hd) hout
  · intro h3248 p hp hp2 hp11 hd hout
    have hCore3248 : coreWith16240345087And32480690173 ⊆ P :=
      Finset.insert_subset (hmem prime32480690173 (by decide) (by decide) h3248) (hC1624 (hForces1624 h3248))
    exact lower_bound_of_extension hP E hCore3248 (by decide +kernel) (hmem hp hp2 hp11 hd) hout

end OMA.Erdos1052Z11DivisorsAfterCore33
