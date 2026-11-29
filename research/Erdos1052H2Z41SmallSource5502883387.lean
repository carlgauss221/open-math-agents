import Erdos1052H2Z41NoSharedSourceDivisibility

namespace OMA.Erdos1052Z41With26407

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private even_supplier_multiplier cofactor_exponents_below from Erdos1052H2Z41LeafSources
open private no_even_root166783 source_of_no_roots from Erdos1052H2Z41With26407Cap

/-- The core corresponding to the small simple source of 33554167. -/
def coreWith5502883387 : Finset ℕ := insert 5502883387 coreWith33554167

/-- A simple prime outside the small-source core is at least 1308618604. -/
theorem simple_prime_cutoff_with_5502883387 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ r ∈ P, r)
    (hCore : coreWith5502883387 ⊆ P) (hp : p ∈ P)
    (hout : p ∉ coreWith5502883387) : 1308618604 ≤ p := by
  have hcap : (2 : ℚ) ≤ (1 + 1 / (1308618603 : ℚ)) *
      ∏ q ∈ coreWith5502883387, (1 + 1 / (q : ℚ)) := by
    norm_num [coreWith5502883387, coreWith33554167, coreWith131071,
      Finset.prod_insert, Finset.prod_singleton]
  exact Nat.succ_le_of_lt
    (OMA.Erdos1052Z83.lower_prod_cutoff hP (by norm_num) E hCore hcap p hp hout)

set_option maxHeartbeats 1800000 in
private theorem small_pure_source_list {i j d : ℕ}
    (hsmall : 2 ^ i * 41 ^ j * d < 26407) (hd : d = 1 ∨ d = 3361)
    (hp : (2 * 5502883387 * (2 ^ i * 41 ^ j * d) - 1).Prime) :
    2 * 5502883387 * (2 ^ i * 41 ^ j * d) - 1 = 11005766773 ∨
      2 * 5502883387 * (2 ^ i * 41 ^ j * d) - 1 = 176092268383 := by
  have hdpos : 0 < d := hd.elim (fun h => h ▸ by decide) (fun h => h ▸ by decide)
  have hbare := (Nat.le_mul_of_pos_right (2 ^ i * 41 ^ j) hdpos).trans_lt hsmall
  obtain ⟨hi, hj⟩ := cofactor_exponents_below (k := 15) (l := 3) hbare (by decide) (by decide)
  rcases hd with rfl | rfl
  all_goals interval_cases j <;> interval_cases i <;> norm_num at hsmall
  · exact Or.inl rfl
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 22011533547) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 44023067095) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 88046134191) (by decide) (by decide) hp).elim
  · exact Or.inr rfl
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 352184536767) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 704369073535) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 1408738147071) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 7 ∣ 2817476294143) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 5634952588287) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 11269905176575) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 22539810353151) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 53 ∣ 45079620706303) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 90159241412607) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 180318482825215) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 451236437733) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 19 ∣ 902472875467) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 1804945750935) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 61 ∣ 3609891501871) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 7219783003743) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 83 ∣ 14439566007487) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 28879132014975) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 43 ∣ 57758264029951) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 115516528059903) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 988829 ∣ 231033056119807) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 670147 ∣ 18500693947093) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 37001387894187) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 74002775788375) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 148005551576751) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 11 ∣ 36990382127413) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 73980764254827) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 147961528509655) (by decide) (by decide) hp).elim

/-- A simple source of 5502883387 is one of two explicit values below 290629283201017. -/
theorem simple_source_choices_with_5502883387 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ r ∈ P, r)
    (hm4 : m % 4 = 2) (hCore : coreWith5502883387 ⊆ P)
    (hp : p ∈ P) (hd : 5502883387 ∣ p + 1) :
    p = 11005766773 ∨ p = 176092268383 ∨ 290629283201017 ≤ p := by
  by_cases hlarge : 290629283201017 ≤ p
  · exact Or.inr (Or.inr hlarge)
  have hout : p ∉ coreWith5502883387 := by
    have hNo : ∀ r ∈ coreWith5502883387, ¬ 5502883387 ∣ r + 1 := by decide
    exact fun hr => hNo p hr hd
  obtain ⟨t, htpos, ht⟩ := even_supplier_multiplier (hP p hp).1 (hP p hp).2 (by decide) hd
  have htSmall : t < 26407 := by clear * - ht hlarge; omega
  have hCut (r : ℕ) (hr : r ∈ P) (hOut : r ∉ coreWith5502883387) : 26407 ≤ r :=
    (by decide : 26407 ≤ 1308618604).trans (simple_prime_cutoff_with_5502883387 hP E hCore hr hOut)
  have hClass : ∀ r ∈ coreWith5502883387, r < 26407 →
      r ∈ ({3361} : Finset ℕ) ∨ r = 5 ∨ ∃ u ∈ coreWith5502883387, r ∣ u + 1 := by decide
  obtain ⟨i, j, D, hD, hform⟩ := small_cofactor_factorization hP E hm4 hCore hCut hClass
    hp hout ht htpos htSmall
  have hFormD : ∏ r ∈ D, r = 1 ∨ ∏ r ∈ D, r = 3361 := by
    have h : ∀ A ∈ ({3361} : Finset ℕ).powerset, ∏ r ∈ A, r = 1 ∨ ∏ r ∈ A, r = 3361 := by decide
    exact h D (Finset.mem_powerset.mpr hD)
  have hpEq : p = 2 * 5502883387 * (2 ^ i * 41 ^ j * ∏ r ∈ D, r) - 1 := by
    rw [← hform, ← ht, Nat.add_sub_cancel]
  rcases small_pure_source_list (hform ▸ htSmall) hFormD (hpEq ▸ (hP p hp).1) with ha | hb
  · exact Or.inl (hpEq.trans ha)
  · exact Or.inr (Or.inl (hpEq.trans hb))

/-- When e is even, the prime 5502883387 has a unique simple source,
with two possible values below 290629283201017. -/
theorem simple_source_of_5502883387 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ r ∈ P, r)
    (hm4 : m % 4 = 2) (he2 : 2 ∣ e) (hCore : coreWith5502883387 ⊆ P) :
    ∃! p : ℕ, p ∈ P ∧ 5502883387 ∣ p + 1 ∧
      (p = 11005766773 ∨ p = 176092268383 ∨ 290629283201017 ≤ p) :=
  source_of_no_roots hP E (hCore (by decide)) (by decide)
    (no_even_root166783 (hP _ (hCore (by decide))).1 (by decide) (by omega))
    (by
      rw [add_comm]
      exact no_even_root166783 (hP _ (hCore (by decide))).1 (by decide) he2)
    (fun _ hp hd => simple_source_choices_with_5502883387 hP E hm4 hCore hp hd)

end OMA.Erdos1052Z41With26407
