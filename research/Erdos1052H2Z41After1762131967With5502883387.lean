import Erdos1052H2Z41SmallSource550Forks

namespace OMA.Erdos1052Z41With26407

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private prime_of_lucas_list from Erdos1052PrimeIndexCertificates
open private source3361 from Erdos1052H2Z41SmallSource550Forks

/-- The core where 1762131967 is the smallest additional prime. -/
def coreWith1762131967 : Finset ℕ := insert 1762131967 coreWith5502883387

/-- The core with 1762131967 raises the simple-prime lower bound. -/
theorem simple_prime_cutoff_after_1762131967 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ q ∈ P, q)
    (hCore : coreWith1762131967 ⊆ P)
    (hp : p ∈ P) (hout : p ∉ coreWith1762131967) :
    5084654311 ≤ p := by
  have hcap : (2 : ℚ) ≤ (1 + 1 / (5084654310 : ℚ)) *
      ∏ q ∈ coreWith1762131967, (1 + 1 / (q : ℚ)) := by
    norm_num [coreWith1762131967, coreWith5502883387, coreWith33554167, coreWith131071,
      Finset.prod_insert, Finset.prod_singleton]
  exact Nat.succ_le_of_lt
    (OMA.Erdos1052Z83.lower_prod_cutoff hP (by norm_num) E hCore hcap p hp hout)

set_option maxRecDepth 4096 in
private theorem prime_4434685951 : (4434685951 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 3) (fuel := 33) (by decide)
    [2, 3, 5, 5, 1987, 14879] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private theorem classify_remaining :
    ∀ q ∈ smallAdditionalPrimesWith5502883387, 5084654311 ≤ q →
      q = 35477487607 ∨ q ∈ source3361 ∨
      q ∈ ({7414796863, 11005766773, 45979404571, 55379492863} : Finset ℕ) := by decide

/-- When 1762131967 is present, only four further simple primes can occur
below 60000000000. -/
theorem simple_prime_cases_after_1762131967 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (he : 32 ≤ e) (hCore : coreWith1762131967 ⊆ P)
    (hp : p ∈ P) (hout : p ∉ coreWith1762131967) (hsmall : p < 60000000000) :
    p ∈ ({7414796863, 11005766773, 45979404571, 55379492863} : Finset ℕ) := by
  have hBase : coreWith5502883387 ⊆ P := fun _ h => hCore (Finset.mem_insert_of_mem h)
  have hlo := simple_prime_cutoff_after_1762131967 hP E hCore hp hout
  have hcase := simple_prime_cases_with_5502883387 hP E hm4 he hBase hp
    (fun h => hout (Finset.mem_insert_of_mem h)) hsmall
  have hz : Nat.Prime 41 := by norm_num
  have hK : ∀ c : ℕ, c.Prime → c ∣ 41 ^ e → c ∈ ({41} : Finset ℕ) :=
    fun c hc hcd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hcd))
  obtain ⟨F1, _, F3, _, _, _, _, _⟩ := facts hP hK E
  rcases classify_remaining p hcase hlo with rfl | h3361 | h
  · have hp' := F1 4434685951 prime_4434685951 (by decide) (by decide) 35477487607 hp (by decide)
    have hlo' := simple_prime_cutoff_after_1762131967 hP E hCore hp'
      (by decide : 4434685951 ∉ coreWith1762131967)
    omega
  · have hdiv : ∀ q ∈ source3361, 3361 ∣ q + 1 := by decide
    have heq := F3 3361 (hP _ (hBase (by decide))).1 (by decide) (by decide)
      p hp 1762131967 (hCore (by decide)) (hdiv p h3361) (by decide)
    exact (hout (heq.symm ▸ (by decide : 1762131967 ∈ coreWith1762131967))).elim
  · exact h

/-- The two least remaining candidates cannot both occur after 1762131967. -/
theorem incompatible_7414796863_and_11005766773_with_1762131967 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ q ∈ P, q)
    (hCore : coreWith1762131967 ⊆ P) (h741 : 7414796863 ∈ P) : 11005766773 ∉ P := by
  intro h110
  have hcap : (2 : ℚ) ≤ (1 + 1 / (11005766773 : ℚ)) *
      ∏ q ∈ insert 7414796863 coreWith1762131967, (1 + 1 / (q : ℚ)) := by
    norm_num [coreWith1762131967, coreWith5502883387, coreWith33554167, coreWith131071,
      Finset.prod_insert, Finset.prod_singleton]
  have hlt := OMA.Erdos1052Z83.lower_prod_cutoff hP (by norm_num) E
    (Finset.insert_subset h741 hCore) hcap 11005766773 h110
    (by decide : 11005766773 ∉ insert 7414796863 coreWith1762131967)
  exact Nat.lt_irrefl 11005766773 hlt

end OMA.Erdos1052Z41With26407
