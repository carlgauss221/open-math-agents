import Erdos1052H2Z41RequiredSmallPrimesAfter2751458011

namespace OMA.Erdos1052Z41With26407

open scoped BigOperators
open private even_supplier_multiplier cofactor_exponents_below from Erdos1052H2Z41LeafSources
open private no_even_root166783 source_of_no_roots from Erdos1052H2Z41With26407Cap

/-- The core with 4434685951, which supplies 26407. -/
def coreWith4434685951 : Finset ℕ := insert 4434685951 coreWith2751458011And5502883387

set_option maxHeartbeats 1800000 in
private theorem small_pure_source_list {i j d : ℕ}
    (hsmall : 2 ^ i * 41 ^ j * d < 107584) (hd : d = 1 ∨ d = 3361)
    (hp : (2 * 4434685951 * (2 ^ i * 41 ^ j * d) - 1).Prime) :
    2 * 4434685951 * (2 ^ i * 41 ^ j * d) - 1 = 35477487607 ∨
      2 * 4434685951 * (2 ^ i * 41 ^ j * d) - 1 = 727288495963 := by
  have hdpos : 0 < d := hd.elim (fun h => h ▸ by decide) (fun h => h ▸ by decide)
  have hbare := (Nat.le_mul_of_pos_right (2 ^ i * 41 ^ j) hdpos).trans_lt hsmall
  obtain ⟨hi, hj⟩ := cofactor_exponents_below (k := 17) (l := 4) hbare (by decide) (by decide)
  rcases hd with rfl | rfl
  all_goals interval_cases j <;> interval_cases i <;> norm_num at hsmall
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 13 ∣ 8869371901) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 17738743803) (by decide) (by decide) hp).elim
  · exact Or.inl rfl
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 70954975215) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 17 ∣ 141909950431) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 283819900863) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 109 ∣ 567639801727) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 1135279603455) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 581227 ∣ 2270559206911) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 4541118413823) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 19 ∣ 9082236827647) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 18164473655295) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 13 ∣ 36328947310591) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 72657894621183) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 167 ∣ 145315789242367) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 290631578484735) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 302921 ∣ 581263156969471) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 363644247981) (by decide) (by decide) hp).elim
  · exact Or.inr rfl
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 1454576991927) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 2909153983855) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 5818307967711) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 367 ∣ 11636615935423) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 23273231870847) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 46546463741695) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 93092927483391) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 7 ∣ 186185854966783) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 372371709933567) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 744743419867135) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 1229 ∣ 14909414167261) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 29818828334523) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 19 ∣ 59637656669047) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 119275313338095) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 619 ∣ 238550626676191) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 477101253352383) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 611285980857741) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 19 ∣ 29809958962621) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 59619917925243) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 11 ∣ 119239835850487) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 238479671700975) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 1873 ∣ 476959343401951) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 953918686803903) (by decide) (by decide) hp).elim

/-- A simple source of 4434685951 is one of two explicit values below 954202506704767. -/
theorem simple_source_choices_with_4434685951 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ r ∈ P, r)
    (hm4 : m % 4 = 2) (hCore : coreWith4434685951 ⊆ P)
    (hp : p ∈ P) (hd : 4434685951 ∣ p + 1) :
    p = 35477487607 ∨ p = 727288495963 ∨ 954202506704767 ≤ p := by
  by_cases hlarge : 954202506704767 ≤ p
  · exact Or.inr (Or.inr hlarge)
  have hout : p ∉ coreWith4434685951 := by
    have hNo : ∀ r ∈ coreWith4434685951, ¬ 4434685951 ∣ r + 1 := by decide
    exact fun hr => hNo p hr hd
  obtain ⟨t, htpos, ht⟩ := even_supplier_multiplier (hP p hp).1 (hP p hp).2 (by decide) hd
  have htSmall : t < 107584 := by clear * - ht hlarge; omega
  have hBaseSub : coreWith5502883387 ⊆ coreWith4434685951 := by decide
  have hCut (r : ℕ) (hr : r ∈ P) (hOut : r ∉ coreWith4434685951) : 107584 ≤ r :=
    (by decide : 107584 ≤ 1308618604).trans
      (simple_prime_cutoff_with_5502883387 hP E (hBaseSub.trans hCore) hr (fun h => hOut (hBaseSub h)))
  have hClass : ∀ r ∈ coreWith4434685951, r < 107584 →
      r ∈ ({3361} : Finset ℕ) ∨ r = 5 ∨ ∃ u ∈ coreWith4434685951, r ∣ u + 1 := by decide
  obtain ⟨i, j, D, hD, hform⟩ := small_cofactor_factorization hP E hm4 hCore hCut hClass
    hp hout ht htpos htSmall
  have hFormD : ∏ r ∈ D, r = 1 ∨ ∏ r ∈ D, r = 3361 := by
    have h : ∀ A ∈ ({3361} : Finset ℕ).powerset, ∏ r ∈ A, r = 1 ∨ ∏ r ∈ A, r = 3361 := by decide
    exact h D (Finset.mem_powerset.mpr hD)
  have hpEq : p = 2 * 4434685951 * (2 ^ i * 41 ^ j * ∏ r ∈ D, r) - 1 := by
    rw [← hform, ← ht, Nat.add_sub_cancel]
  rcases small_pure_source_list (hform ▸ htSmall) hFormD (hpEq ▸ (hP p hp).1) with ha | hb
  · exact Or.inl (hpEq.trans ha)
  · exact Or.inr (Or.inl (hpEq.trans hb))

/-- When e is even, the prime 4434685951 has a unique simple source,
with two possible values below 954202506704767. -/
theorem simple_source_of_4434685951 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ r ∈ P, r)
    (hm4 : m % 4 = 2) (he2 : 2 ∣ e) (hCore : coreWith4434685951 ⊆ P) :
    ∃! p : ℕ, p ∈ P ∧ 4434685951 ∣ p + 1 ∧
      (p = 35477487607 ∨ p = 727288495963 ∨ 954202506704767 ≤ p) :=
  source_of_no_roots hP E (hCore (by decide)) (by decide)
    (no_even_root166783 (hP _ (hCore (by decide))).1 (by decide) (by omega))
    (by
      rw [add_comm]
      exact no_even_root166783 (hP _ (hCore (by decide))).1 (by decide) he2)
    (fun _ hp hd => simple_source_choices_with_4434685951 hP E hm4 hCore hp hd)

/-- The core with 7414796863 following 2751458011. -/
def coreWith7414796863After275 : Finset ℕ := insert 7414796863 coreWith2751458011And5502883387

set_option maxHeartbeats 1800000 in
private theorem small_pure_source_list_741 {i j d : ℕ}
    (hsmall : 2 ^ i * 41 ^ j * d < 26407) (hd : d = 1 ∨ d = 3361)
    (hp : (2 * 7414796863 * (2 ^ i * 41 ^ j * d) - 1).Prime) :
    2 * 7414796863 * (2 ^ i * 41 ^ j * d) - 1 = 15185503975423 := by
  have hdpos : 0 < d := hd.elim (fun h => h ▸ by decide) (fun h => h ▸ by decide)
  have hbare := (Nat.le_mul_of_pos_right (2 ^ i * 41 ^ j) hdpos).trans_lt hsmall
  obtain ⟨hi, hj⟩ := cofactor_exponents_below (k := 15) (l := 3) hbare (by decide) (by decide)
  rcases hd with rfl | rfl
  all_goals interval_cases j <;> interval_cases i <;> norm_num at hsmall
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 14829593725) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 29659187451) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 863 ∣ 59318374903) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 118636749807) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 237273499615) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 474546999231) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 13 ∣ 949093998463) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 1898187996927) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 3796375993855) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 7592751987711) (by decide) (by decide) hp).elim
  · rfl
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 30371007950847) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 60742015901695) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 121484031803391) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 41213 ∣ 242968063606783) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 608013342765) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 7 ∣ 1216026685531) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 2432053371063) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 89 ∣ 4864106742127) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 9728213484255) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 13 ∣ 19456426968511) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 38912853937023) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 7 ∣ 77825707874047) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 155651415748095) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 28181 ∣ 311302831496191) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 24928547053405) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 49857094106811) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 65687 ∣ 99714188213623) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 199428376427247) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 49842264513085) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 99684529026171) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 283397 ∣ 199369058052343) (by decide) (by decide) hp).elim

/-- A simple source of 7414796863 has one possible value below 391605081522481. -/
theorem simple_source_choices_with_7414796863 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ r ∈ P, r)
    (hm4 : m % 4 = 2) (hCore : coreWith7414796863After275 ⊆ P)
    (hp : p ∈ P) (hd : 7414796863 ∣ p + 1) :
    p = 15185503975423 ∨ 391605081522481 ≤ p := by
  by_cases hlarge : 391605081522481 ≤ p
  · exact Or.inr hlarge
  have hout : p ∉ coreWith7414796863After275 := by
    have hNo : ∀ r ∈ coreWith7414796863After275, ¬ 7414796863 ∣ r + 1 := by decide
    exact fun hr => hNo p hr hd
  obtain ⟨t, htpos, ht⟩ := even_supplier_multiplier (hP p hp).1 (hP p hp).2 (by decide) hd
  have htSmall : t < 26407 := by clear * - ht hlarge; omega
  have hBaseSub : coreWith5502883387 ⊆ coreWith7414796863After275 := by decide
  have hCut (r : ℕ) (hr : r ∈ P) (hOut : r ∉ coreWith7414796863After275) : 26407 ≤ r :=
    (by decide : 26407 ≤ 1308618604).trans
      (simple_prime_cutoff_with_5502883387 hP E (hBaseSub.trans hCore) hr (fun h => hOut (hBaseSub h)))
  have hClass : ∀ r ∈ coreWith7414796863After275, r < 26407 →
      r ∈ ({3361} : Finset ℕ) ∨ r = 5 ∨ ∃ u ∈ coreWith7414796863After275, r ∣ u + 1 := by decide
  obtain ⟨i, j, D, hD, hform⟩ := small_cofactor_factorization hP E hm4 hCore hCut hClass
    hp hout ht htpos htSmall
  have hFormD : ∏ r ∈ D, r = 1 ∨ ∏ r ∈ D, r = 3361 := by
    have h : ∀ A ∈ ({3361} : Finset ℕ).powerset, ∏ r ∈ A, r = 1 ∨ ∏ r ∈ A, r = 3361 := by decide
    exact h D (Finset.mem_powerset.mpr hD)
  have hpEq : p = 2 * 7414796863 * (2 ^ i * 41 ^ j * ∏ r ∈ D, r) - 1 := by
    rw [← hform, ← ht, Nat.add_sub_cancel]
  exact Or.inl (hpEq.trans
    (small_pure_source_list_741 (hform ▸ htSmall) hFormD (hpEq ▸ (hP p hp).1)))

/-- When e is even, the prime 7414796863 has a unique simple source,
with one possible value below 391605081522481. -/
theorem simple_source_of_7414796863 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ r ∈ P, r)
    (hm4 : m % 4 = 2) (he2 : 2 ∣ e) (hCore : coreWith7414796863After275 ⊆ P) :
    ∃! p : ℕ, p ∈ P ∧ 7414796863 ∣ p + 1 ∧
      (p = 15185503975423 ∨ 391605081522481 ≤ p) :=
  source_of_no_roots hP E (hCore (by decide)) (by decide)
    (no_even_root166783 (hP _ (hCore (by decide))).1 (by decide) (by omega))
    (by
      rw [add_comm]
      exact no_even_root166783 (hP _ (hCore (by decide))).1 (by decide) he2)
    (fun _ hp hd => simple_source_choices_with_7414796863 hP E hm4 hCore hp hd)

end OMA.Erdos1052Z41With26407
