import Erdos1052H2Z41SmallSource5502883387

namespace OMA.Erdos1052Z41With26407

open scoped BigOperators
open private even_supplier_multiplier cofactor_exponents_below from Erdos1052H2Z41LeafSources
open private no_even_root166783 source_of_no_roots from Erdos1052H2Z41With26407Cap

set_option maxHeartbeats 2200000 in
private theorem small_source_list {i j d : ℕ}
    (hsmall : 2 ^ i * 41 ^ j * d < 1048576)
    (hlo : 83968 ≤ 2 ^ i * 41 ^ j * d)
    (hd : d = 1 ∨ d = 3361 ∨ d = 26407 ∨ d = 166783)
    (hp : (2 * 26407 * (2 ^ i * 41 ^ j * d) - 1).Prime) :
    2 * 26407 * (2 ^ i * 41 ^ j * d) - 1 = 4434685951 ∨
      2 * 26407 * (2 ^ i * 41 ^ j * d) - 1 = 14555644027 := by
  have hdpos : 0 < d := by rcases hd with rfl | rfl | rfl | rfl <;> decide
  have hbare := (Nat.le_mul_of_pos_right (2 ^ i * 41 ^ j) hdpos).trans_lt hsmall
  obtain ⟨hi, hj⟩ := cofactor_exponents_below (k := 20) (l := 4) hbare (by decide) (by decide)
  rcases hd with rfl | rfl | rfl | rfl
  all_goals interval_cases j <;> interval_cases i <;> norm_num at hsmall <;> norm_num at hlo
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 6922436607) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 13844873215) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 27689746431) (by decide) (by decide) hp).elim
  · exact Or.inl rfl
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 8869371903) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 47 ∣ 17738743807) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 35477487615) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 5681941375) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 11363882751) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 179 ∣ 22727765503) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 45455531007) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 151 ∣ 7279987387) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 14559974775) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 7 ∣ 29119949551) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 5680251327) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 11360502655) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 22721005311) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 145633 ∣ 45442010623) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 7277822013) (by decide) (by decide) hp).elim
  · exact Or.inr rfl
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 29111288055) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 823 ∣ 5578637191) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 11157274383) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 7 ∣ 22314548767) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 44629097535) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 31 ∣ 8808477361) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 17616954723) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 11 ∣ 35233909447) (by decide) (by decide) hp).elim

/-- Once 5502883387 supplies 33554167, a simple source of 26407 below
55379492863 is 4434685951 or 14555644027. -/
theorem simple_source_gap_for_26407_with_5502883387 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ r ∈ P, r)
    (hm4 : m % 4 = 2) (he : 32 ≤ e) (hCore : coreWith5502883387 ⊆ P)
    (hp : p ∈ P) (hd : 26407 ∣ p + 1) :
    p = 4434685951 ∨ p = 14555644027 ∨ 55379492863 ≤ p := by
  by_cases hlarge : 55379492863 ≤ p
  · exact Or.inr (Or.inr hlarge)
  have hout : p ∉ coreWith5502883387 := by
    have hNo : ∀ r ∈ coreWith5502883387, ¬ 26407 ∣ r + 1 := by decide
    exact fun hr => hNo p hr hd
  have hOldCore : coreWith33554167 ⊆ P := fun _ hr => hCore (Finset.mem_insert_of_mem hr)
  have hlo := supplier_bound_26407_with_5502883387 hP E hm4 he hOldCore (hCore (by decide)) hp hd
  obtain ⟨t, htpos, ht⟩ := even_supplier_multiplier (hP p hp).1 (hP p hp).2 (by decide) hd
  have htSmall : t < 1048576 := by clear * - ht hlarge; omega
  have htLo : 83968 ≤ t := by clear * - ht hlo; omega
  have hCut (r : ℕ) (hr : r ∈ P) (hOut : r ∉ coreWith5502883387) : 1048576 ≤ r :=
    (by decide : 1048576 ≤ 1308618604).trans (simple_prime_cutoff_with_5502883387 hP E hCore hr hOut)
  have hClass : ∀ r ∈ coreWith5502883387, r < 1048576 →
      r ∈ ({3361, 26407, 166783} : Finset ℕ) ∨
        r = 5 ∨ ∃ u ∈ coreWith5502883387, r ∣ u + 1 := by decide
  obtain ⟨i, j, D, hD, hform⟩ := small_cofactor_factorization hP E hm4 hCore hCut hClass
    hp hout ht htpos htSmall
  have hDlt : ∏ r ∈ D, r < 1048576 :=
    (hform.symm ▸ Nat.le_mul_of_pos_left (∏ r ∈ D, r)
      (by positivity : 0 < 2 ^ i * 41 ^ j)).trans_lt htSmall
  have hFormD : ∏ r ∈ D, r = 1 ∨ ∏ r ∈ D, r = 3361 ∨
      ∏ r ∈ D, r = 26407 ∨ ∏ r ∈ D, r = 166783 := by
    have h : ∀ A ∈ ({3361, 26407, 166783} : Finset ℕ).powerset, ∏ r ∈ A, r < 1048576 →
        ∏ r ∈ A, r = 1 ∨ ∏ r ∈ A, r = 3361 ∨ ∏ r ∈ A, r = 26407 ∨ ∏ r ∈ A, r = 166783 := by decide
    exact h D (Finset.mem_powerset.mpr hD) hDlt
  have hpEq : p = 2 * 26407 * (2 ^ i * 41 ^ j * ∏ r ∈ D, r) - 1 := by
    rw [← hform, ← ht, Nat.add_sub_cancel]
  rcases small_source_list (hform ▸ htSmall) (hform ▸ htLo) hFormD (hpEq ▸ (hP p hp).1) with ha | hb
  · exact Or.inl (hpEq.trans ha)
  · exact Or.inr (Or.inl (hpEq.trans hb))

/-- For even e, the source of 26407 is unique, with the same gap. -/
theorem simple_source_of_26407_with_5502883387 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ r ∈ P, r)
    (hm4 : m % 4 = 2) (he : 32 ≤ e) (he2 : 2 ∣ e) (hCore : coreWith5502883387 ⊆ P) :
    ∃! p : ℕ, p ∈ P ∧ 26407 ∣ p + 1 ∧
      (p = 4434685951 ∨ p = 14555644027 ∨ 55379492863 ≤ p) := by
  have h26407 : 26407 ∈ P := hCore (by decide)
  exact source_of_no_roots hP E h26407 (by decide)
    (no_even_root166783 (hP _ h26407).1 (by decide) (by omega))
    (by rw [add_comm]; exact no_even_root166783 (hP _ h26407).1 (by decide) he2)
    (fun _ hp hd => simple_source_gap_for_26407_with_5502883387 hP E hm4 he hCore hp hd)

end OMA.Erdos1052Z41With26407
