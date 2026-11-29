import Erdos1052H2Z41Source2096893

namespace OMA.Erdos1052Z41With26407

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts two_pow_mul_pow_of_odd_primes_eq)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)

private theorem not_prime_of_proper_divisor {p d : ℕ} (h1 : d ≠ 1) (hp : d ≠ p) (hd : d ∣ p) :
    ¬ p.Prime := fun h => ((Nat.dvd_prime h).mp hd).elim h1 hp

private theorem even_supplier_multiplier {q p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hq2 : ¬ 2 ∣ q) (hd : q ∣ p + 1) : ∃ t, 0 < t ∧ p + 1 = 2 * q * t := by
  obtain ⟨k, hk⟩ := hd
  have ho := hp.eq_two_or_odd.resolve_left hp2
  have h2 : 2 ∣ p + 1 := by omega
  obtain ⟨t, ht⟩ := (Nat.prime_two.dvd_mul.mp (hk ▸ h2)).resolve_left hq2
  have htpos : 0 < t := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, mul_zero] at ht
    rw [ht, mul_zero] at hk
    omega
  exact ⟨t, htpos, by rw [hk, ht]; ring⟩


private theorem small_cofactor_exponents {i j : ℕ} (hsmall : 2 ^ i * 41 ^ j < 1681) :
    i < 11 ∧ j < 2 := by
  constructor
  · by_contra! hi
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) hi
    have hmul : 2 ^ i ≤ 2 ^ i * 41 ^ j := Nat.le_mul_of_pos_right _ (by positivity)
    norm_num at hpow
    omega
  · by_contra! hj
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 41) hj
    have hmul : 41 ^ j ≤ 2 ^ i * 41 ^ j := Nat.le_mul_of_pos_left _ (by positivity)
    norm_num at hpow
    omega

private theorem supplier_form_below_1681 {m e q p : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ r ∈ P, r)
    (hm4 : m % 4 = 2) (hS : coreWith131071 ⊆ P) (hp : p ∈ P)
    (hq : q = 2096893 ∨ q = 4194271) (hd : q ∣ p + 1)
    (hsmall : p < 2 * q * 1681 - 1) :
    ∃ i j : ℕ, 2 ^ i * 41 ^ j < 1681 ∧ p = 2 * q * (2 ^ i * 41 ^ j) - 1 := by
  have hq2 : ¬ 2 ∣ q := by rcases hq with rfl | rfl <;> decide
  obtain ⟨t, htpos, ht⟩ := even_supplier_multiplier (hP p hp).1 (hP p hp).2 hq2 hd
  have htlt : t < 1681 := by
    rcases hq with rfl | rfl <;> clear * - ht hsmall <;> omega
  have hz : Nat.Prime 41 := by norm_num
  have hK : ∀ c : ℕ, c.Prime → c ∣ 41 ^ e → c ∈ ({41} : Finset ℕ) :=
    fun c hc hce => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hce))
  obtain ⟨_, _, h5no, h3src⟩ := setup5 hP hz (by decide) E hm4
  obtain ⟨F1, _, F3, _, _, _, _, _⟩ := facts hP hK E
  have hcut := additional_prime_bound_with_131071 hP E hS
  have hcofactor : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ t → r = 41 := by
    intro r hr hr2 hrt
    by_contra hr41
    have hrd : r ∣ p + 1 := by rw [ht]; exact hrt.mul_left _
    have hrlt := (Nat.le_of_dvd htpos hrt).trans_lt htlt
    have hrP := F1 r hr hr2 (Finset.notMem_singleton.mpr hr41) p hp hrd
    have hrS : r ∈ coreWith131071 := by
      by_contra hn
      have := hcut r hrP hn
      omega
    have hrcase : r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 13 ∨ r = 127 ∨ r = 163 ∨ r = 1303 := by
      simp only [coreWith131071, Finset.mem_insert, Finset.mem_singleton] at hrS
      omega
    rcases hrcase with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [h3src p hp hrd] at hd
      rcases hq with rfl | rfl <;> norm_num at hd
    · exact h5no p hp hrd
    · rw [F3 7 hr hr2 (by decide) p hp 13 (hS (by decide)) hrd (by decide)] at hd
      rcases hq with rfl | rfl <;> norm_num at hd
    · rw [F3 13 hr hr2 (by decide) p hp 3301 (hS (by decide)) hrd (by decide)] at hd
      rcases hq with rfl | rfl <;> norm_num at hd
    · rw [F3 127 hr hr2 (by decide) p hp 3301 (hS (by decide)) hrd (by decide)] at hd
      rcases hq with rfl | rfl <;> norm_num at hd
    · rw [F3 163 hr hr2 (by decide) p hp 1303 (hS (by decide)) hrd (by decide)] at hd
      rcases hq with rfl | rfl <;> norm_num at hd
    · rw [F3 1303 hr hr2 (by decide) p hp 166783 (hS (by decide)) hrd (by decide)] at hd
      rcases hq with rfl | rfl <;> norm_num at hd
  obtain ⟨i, j, htform⟩ := two_pow_mul_pow_of_odd_primes_eq htpos.ne' hcofactor
  exact ⟨i, j, htform ▸ htlt, by rw [← htform, ← ht, Nat.add_sub_cancel]⟩

private theorem small_source_form_2096893 {i j : ℕ} (hsmall : 2 ^ i * 41 ^ j < 1681)
    (hp : (2 * 2096893 * (2 ^ i * 41 ^ j) - 1).Prime) :
    2 * 2096893 * (2 ^ i * 41 ^ j) - 1 = 343890451 := by
  obtain ⟨hi, hj⟩ := small_cofactor_exponents (hsmall.trans_le (by decide))
  interval_cases j <;> interval_cases i <;> norm_num at hsmall
  · exact ((not_prime_of_proper_divisor (d := 5) (by decide) (by decide) (by decide)) hp).elim
  · exact ((not_prime_of_proper_divisor (d := 3) (by decide) (by decide) (by decide)) hp).elim
  · exact ((not_prime_of_proper_divisor (d := 7) (by decide) (by decide) (by decide)) hp).elim
  · exact ((not_prime_of_proper_divisor (d := 3) (by decide) (by decide) (by decide)) hp).elim
  · exact ((not_prime_of_proper_divisor (d := 5) (by decide) (by decide) (by decide)) hp).elim
  · exact ((not_prime_of_proper_divisor (d := 3) (by decide) (by decide) (by decide)) hp).elim
  · exact ((not_prime_of_proper_divisor (d := 13) (by decide) (by decide) (by decide)) hp).elim
  · exact ((not_prime_of_proper_divisor (d := 3) (by decide) (by decide) (by decide)) hp).elim
  · exact ((not_prime_of_proper_divisor (d := 5) (by decide) (by decide) (by decide)) hp).elim
  · exact ((not_prime_of_proper_divisor (d := 3) (by decide) (by decide) (by decide)) hp).elim
  · exact ((not_prime_of_proper_divisor (d := 21407) (by decide) (by decide) (by decide)) hp).elim
  · exact ((not_prime_of_proper_divisor (d := 3) (by decide) (by decide) (by decide)) hp).elim
  · rfl
  · exact ((not_prime_of_proper_divisor (d := 3) (by decide) (by decide) (by decide)) hp).elim
  · exact ((not_prime_of_proper_divisor (d := 103) (by decide) (by decide) (by decide)) hp).elim
  · exact ((not_prime_of_proper_divisor (d := 3) (by decide) (by decide) (by decide)) hp).elim
  · exact ((not_prime_of_proper_divisor (d := 13) (by decide) (by decide) (by decide)) hp).elim

/-- A simple supplier of 2096893 in the 131071 branch has a single small possibility. -/
theorem supplier_gap_2096893 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ r ∈ P, r)
    (hm4 : m % 4 = 2) (hS : coreWith131071 ⊆ P) (hp : p ∈ P)
    (hd : 2096893 ∣ p + 1) : p = 343890451 ∨ 7049754265 ≤ p := by
  by_cases hlarge : 7049754265 ≤ p
  · exact Or.inr hlarge
  have hsmall : p < 2 * 2096893 * 1681 - 1 :=
    (Nat.lt_of_not_ge hlarge).trans_le (by decide)
  obtain ⟨i, j, _, hpEq⟩ := supplier_form_below_1681 hP E hm4 hS hp (by decide) hd hsmall
  have hmul : 2 ^ i * 41 ^ j < 1681 := by
    have hparam := Nat.lt_of_not_ge hlarge
    clear * - hparam hpEq
    omega
  exact Or.inl (hpEq.trans (small_source_form_2096893 hmul (hpEq ▸ (hP p hp).1)))


private theorem small_source_form_4194271 {i j : ℕ} (hsmall : 2 ^ i * 41 ^ j < 1312)
    (hp : (2 * 4194271 * (2 ^ i * 41 ^ j) - 1).Prime) :
    2 * 4194271 * (2 ^ i * 41 ^ j) - 1 = 33554167 := by
  obtain ⟨hi, hj⟩ := small_cofactor_exponents (hsmall.trans_le (by decide))
  interval_cases j <;> interval_cases i <;> norm_num at hsmall
  · exact ((not_prime_of_proper_divisor (d := 7) (by decide) (by decide) (by decide)) hp).elim
  · exact ((not_prime_of_proper_divisor (d := 3) (by decide) (by decide) (by decide)) hp).elim
  · rfl
  · exact ((not_prime_of_proper_divisor (d := 3) (by decide) (by decide) (by decide)) hp).elim
  · exact ((not_prime_of_proper_divisor (d := 229) (by decide) (by decide) (by decide)) hp).elim
  · exact ((not_prime_of_proper_divisor (d := 3) (by decide) (by decide) (by decide)) hp).elim
  · exact ((not_prime_of_proper_divisor (d := 7) (by decide) (by decide) (by decide)) hp).elim
  · exact ((not_prime_of_proper_divisor (d := 3) (by decide) (by decide) (by decide)) hp).elim
  · exact ((not_prime_of_proper_divisor (d := 31) (by decide) (by decide) (by decide)) hp).elim
  · exact ((not_prime_of_proper_divisor (d := 3) (by decide) (by decide) (by decide)) hp).elim
  · exact ((not_prime_of_proper_divisor (d := 43) (by decide) (by decide) (by decide)) hp).elim
  · exact ((not_prime_of_proper_divisor (d := 3) (by decide) (by decide) (by decide)) hp).elim
  · exact ((not_prime_of_proper_divisor (d := 17) (by decide) (by decide) (by decide)) hp).elim
  · exact ((not_prime_of_proper_divisor (d := 3) (by decide) (by decide) (by decide)) hp).elim
  · exact ((not_prime_of_proper_divisor (d := 5) (by decide) (by decide) (by decide)) hp).elim
  · exact ((not_prime_of_proper_divisor (d := 3) (by decide) (by decide) (by decide)) hp).elim

/-- A simple supplier of 4194271 in the 131071 branch has a single small possibility. -/
theorem supplier_gap_4194271 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ r ∈ P, r)
    (hm4 : m % 4 = 2) (hS : coreWith131071 ⊆ P) (hp : p ∈ P)
    (hd : 4194271 ∣ p + 1) : p = 33554167 ∨ 11005767103 ≤ p := by
  by_cases hlarge : 11005767103 ≤ p
  · exact Or.inr hlarge
  have hsmall : p < 2 * 4194271 * 1681 - 1 :=
    (Nat.lt_of_not_ge hlarge).trans_le (by decide)
  obtain ⟨i, j, _, hpEq⟩ := supplier_form_below_1681 hP E hm4 hS hp (by decide) hd hsmall
  have hmul : 2 ^ i * 41 ^ j < 1312 := by
    have hparam := Nat.lt_of_not_ge hlarge
    clear * - hparam hpEq
    omega
  exact Or.inl (hpEq.trans (small_source_form_4194271 hmul (hpEq ▸ (hP p hp).1)))

private theorem small_cofactor_exponents3361 {i j : ℕ} (hsmall : 2 ^ i * 41 ^ j < 3361) :
    i < 12 ∧ j < 3 := by
  constructor
  · by_contra! hi
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) hi
    have hmul : 2 ^ i ≤ 2 ^ i * 41 ^ j := Nat.le_mul_of_pos_right _ (by positivity)
    norm_num at hpow
    omega
  · by_contra! hj
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 41) hj
    have hmul : 41 ^ j ≤ 2 ^ i * 41 ^ j := Nat.le_mul_of_pos_left _ (by positivity)
    norm_num at hpow
    omega

private theorem supplier_form_below_3361 {m e q p : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ r ∈ P, r)
    (hm4 : m % 4 = 2) (hS : coreWith131071 ⊆ P) (hp : p ∈ P)
    (hq : q = 166783 ∨ q = 26407 ∨ q = 33554167 ∨ q = 343890451) (hd : q ∣ p + 1)
    (hsmall : p < 2 * q * 3361 - 1) :
    ∃ i j : ℕ, 2 ^ i * 41 ^ j < 3361 ∧ p = 2 * q * (2 ^ i * 41 ^ j) - 1 := by
  have hq2 : ¬ 2 ∣ q := by rcases hq with rfl | rfl | rfl | rfl <;> decide
  obtain ⟨t, htpos, ht⟩ := even_supplier_multiplier (hP p hp).1 (hP p hp).2 hq2 hd
  have htlt : t < 3361 := by
    rcases hq with rfl | rfl | rfl | rfl <;> clear * - ht hsmall <;> omega
  have hz : Nat.Prime 41 := by norm_num
  have hK : ∀ c : ℕ, c.Prime → c ∣ 41 ^ e → c ∈ ({41} : Finset ℕ) :=
    fun c hc hce => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hce))
  obtain ⟨_, _, h5no, h3src⟩ := setup5 hP hz (by decide) E hm4
  obtain ⟨F1, _, F3, _, _, _, _, _⟩ := facts hP hK E
  have hcut := additional_prime_bound_with_131071 hP E hS
  have hcofactor : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ t → r = 41 := by
    intro r hr hr2 hrt
    by_contra hr41
    have hrd : r ∣ p + 1 := by rw [ht]; exact hrt.mul_left _
    have hrlt := (Nat.le_of_dvd htpos hrt).trans_lt htlt
    have hrP := F1 r hr hr2 (Finset.notMem_singleton.mpr hr41) p hp hrd
    have hrS : r ∈ coreWith131071 := by
      by_contra hn
      have := hcut r hrP hn
      omega
    have hrcase : r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 13 ∨ r = 127 ∨ r = 163 ∨ r = 1303 ∨ r = 3301 := by
      simp only [coreWith131071, Finset.mem_insert, Finset.mem_singleton] at hrS
      omega
    rcases hrcase with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [h3src p hp hrd] at hd
      rcases hq with rfl | rfl | rfl | rfl <;> norm_num at hd
    · exact h5no p hp hrd
    · rw [F3 7 hr hr2 (by decide) p hp 13 (hS (by decide)) hrd (by decide)] at hd
      rcases hq with rfl | rfl | rfl | rfl <;> norm_num at hd
    · rw [F3 13 hr hr2 (by decide) p hp 3301 (hS (by decide)) hrd (by decide)] at hd
      rcases hq with rfl | rfl | rfl | rfl <;> norm_num at hd
    · rw [F3 127 hr hr2 (by decide) p hp 3301 (hS (by decide)) hrd (by decide)] at hd
      rcases hq with rfl | rfl | rfl | rfl <;> norm_num at hd
    · rw [F3 163 hr hr2 (by decide) p hp 1303 (hS (by decide)) hrd (by decide)] at hd
      rcases hq with rfl | rfl | rfl | rfl <;> norm_num at hd
    · rw [F3 1303 hr hr2 (by decide) p hp 166783 (hS (by decide)) hrd (by decide)] at hd
      rcases hq with rfl | rfl | rfl | rfl <;> norm_num at hd
    · rw [F3 3301 hr hr2 (by decide) p hp 26407 (hS (by decide)) hrd (by decide)] at hd
      rcases hq with rfl | rfl | rfl | rfl <;> norm_num at hd
  obtain ⟨i, j, htform⟩ := two_pow_mul_pow_of_odd_primes_eq htpos.ne' hcofactor
  exact ⟨i, j, htform ▸ htlt, by rw [← htform, ← ht, Nat.add_sub_cancel]⟩

private theorem deep_form_166783 {i j : ℕ} (hsmall : 2 ^ i * 41 ^ j < 3361)
    (hp : (2 * 166783 * (2 ^ i * 41 ^ j) - 1).Prime) :
    False := by
  obtain ⟨hi, hj⟩ := small_cofactor_exponents3361 (hsmall.trans_le (by decide))
  interval_cases j <;> interval_cases i <;> norm_num at hsmall
  · exact (not_prime_of_proper_divisor (d := 5) (by decide) (by decide) (by decide)) hp
  · exact (not_prime_of_proper_divisor (d := 3) (by decide) (by decide) (by decide)) hp
  · exact (not_prime_of_proper_divisor (d := 7) (by decide) (by decide) (by decide)) hp
  · exact (not_prime_of_proper_divisor (d := 3) (by decide) (by decide) (by decide)) hp
  · exact (not_prime_of_proper_divisor (d := 5) (by decide) (by decide) (by decide)) hp
  · exact (not_prime_of_proper_divisor (d := 3) (by decide) (by decide) (by decide)) hp
  · exact (not_prime_of_proper_divisor (d := 13) (by decide) (by decide) (by decide)) hp
  · exact (not_prime_of_proper_divisor (d := 3) (by decide) (by decide) (by decide)) hp
  · exact (not_prime_of_proper_divisor (d := 5) (by decide) (by decide) (by decide)) hp
  · exact (not_prime_of_proper_divisor (d := 3) (by decide) (by decide) (by decide)) hp
  · exact (not_prime_of_proper_divisor (d := 971) (by decide) (by decide) (by decide)) hp
  · exact (not_prime_of_proper_divisor (d := 3) (by decide) (by decide) (by decide)) hp
  · exact (not_prime_of_proper_divisor (d := 3) (by decide) (by decide) (by decide)) hp
  · exact (not_prime_of_proper_divisor (d := 3917) (by decide) (by decide) (by decide)) hp
  · exact (not_prime_of_proper_divisor (d := 3) (by decide) (by decide) (by decide)) hp
  · exact (not_prime_of_proper_divisor (d := 773) (by decide) (by decide) (by decide)) hp
  · exact (not_prime_of_proper_divisor (d := 3) (by decide) (by decide) (by decide)) hp
  · exact (not_prime_of_proper_divisor (d := 13) (by decide) (by decide) (by decide)) hp
  · exact (not_prime_of_proper_divisor (d := 3) (by decide) (by decide) (by decide)) hp
  · exact (not_prime_of_proper_divisor (d := 5) (by decide) (by decide) (by decide)) hp

/-- A bound on a simple supplier of 166783 in the branch containing 131071. -/
theorem deep_supplier_bound_166783 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ r ∈ P, r)
    (hm4 : m % 4 = 2) (hS : coreWith131071 ⊆ P) (hp : p ∈ P)
    (hd : 166783 ∣ p + 1) : 1121115325 ≤ p := by
  by_contra! hsmall
  obtain ⟨i, j, _, hpEq⟩ := supplier_form_below_3361 hP E hm4 hS hp (by decide) hd
    (hsmall.trans_le (by decide))
  have hmul : 2 ^ i * 41 ^ j < 3361 := by
    clear * - hsmall hpEq
    omega
  exact deep_form_166783 hmul (hpEq ▸ (hP p hp).1)

private theorem deep_form_26407 {i j : ℕ} (hsmall : 2 ^ i * 41 ^ j < 1312)
    (hp : (2 * 26407 * (2 ^ i * 41 ^ j) - 1).Prime) :
    2 * 26407 * (2 ^ i * 41 ^ j) - 1 = 52813 ∨
      2 * 26407 * (2 ^ i * 41 ^ j) - 1 = 13520383 := by
  obtain ⟨hi, hj⟩ := small_cofactor_exponents3361 (hsmall.trans_le (by decide))
  interval_cases j <;> interval_cases i <;> norm_num at hsmall
  · exact Or.inl rfl
  · exact ((not_prime_of_proper_divisor (d := 3) (by decide) (by decide) (by decide)) hp).elim
  · exact ((not_prime_of_proper_divisor (d := 5) (by decide) (by decide) (by decide)) hp).elim
  · exact ((not_prime_of_proper_divisor (d := 3) (by decide) (by decide) (by decide)) hp).elim
  · exact ((not_prime_of_proper_divisor (d := 83) (by decide) (by decide) (by decide)) hp).elim
  · exact ((not_prime_of_proper_divisor (d := 3) (by decide) (by decide) (by decide)) hp).elim
  · exact ((not_prime_of_proper_divisor (d := 5) (by decide) (by decide) (by decide)) hp).elim
  · exact ((not_prime_of_proper_divisor (d := 3) (by decide) (by decide) (by decide)) hp).elim
  · exact Or.inr rfl
  · exact ((not_prime_of_proper_divisor (d := 3) (by decide) (by decide) (by decide)) hp).elim
  · exact ((not_prime_of_proper_divisor (d := 5) (by decide) (by decide) (by decide)) hp).elim
  · exact ((not_prime_of_proper_divisor (d := 3) (by decide) (by decide) (by decide)) hp).elim
  · exact ((not_prime_of_proper_divisor (d := 163) (by decide) (by decide) (by decide)) hp).elim
  · exact ((not_prime_of_proper_divisor (d := 3) (by decide) (by decide) (by decide)) hp).elim
  · exact ((not_prime_of_proper_divisor (d := 7) (by decide) (by decide) (by decide)) hp).elim
  · exact ((not_prime_of_proper_divisor (d := 3) (by decide) (by decide) (by decide)) hp).elim

/-- A bound on a simple supplier of 26407 in the branch containing 131071. -/
theorem deep_supplier_gap_26407 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ r ∈ P, r)
    (hm4 : m % 4 = 2) (hS : coreWith131071 ⊆ P) (hp : p ∈ P)
    (hd : 26407 ∣ p + 1) : p = 13520383 ∨ 69291967 ≤ p := by
  by_cases hlarge : 69291967 ≤ p
  · exact Or.inr hlarge
  have hsmall := Nat.lt_of_not_ge hlarge
  obtain ⟨i, j, _, hpEq⟩ := supplier_form_below_3361 hP E hm4 hS hp (by decide) hd
    (hsmall.trans_le (by decide))
  have hmul : 2 ^ i * 41 ^ j < 1312 := by
    clear * - hsmall hpEq
    omega
  rcases deep_form_26407 hmul (hpEq ▸ (hP p hp).1) with hbad | hgood
  · have hp' : 52813 ∈ P := (hpEq.trans hbad) ▸ hp
    exact ((by decide : ¬ 272717 ≤ 52813) (additional_prime_bound_with_131071 hP E hS 52813 hp' (by decide))).elim
  · exact Or.inl (hpEq.trans hgood)

private theorem deep_form_33554167 {i j : ℕ} (hsmall : 2 ^ i * 41 ^ j < 16)
    (hp : (2 * 33554167 * (2 ^ i * 41 ^ j) - 1).Prime) :
    False := by
  obtain ⟨hi, hj⟩ := small_cofactor_exponents3361 (hsmall.trans_le (by decide))
  interval_cases j <;> interval_cases i <;> norm_num at hsmall
  · exact (not_prime_of_proper_divisor (d := 17) (by decide) (by decide) (by decide)) hp
  · exact (not_prime_of_proper_divisor (d := 3) (by decide) (by decide) (by decide)) hp
  · exact (not_prime_of_proper_divisor (d := 5) (by decide) (by decide) (by decide)) hp
  · exact (not_prime_of_proper_divisor (d := 3) (by decide) (by decide) (by decide)) hp

/-- A bound on a simple supplier of 33554167 in the branch containing 131071. -/
theorem deep_supplier_bound_33554167 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ r ∈ P, r)
    (hm4 : m % 4 = 2) (hS : coreWith131071 ⊆ P) (hp : p ∈ P)
    (hd : 33554167 ∣ p + 1) : 1073733343 ≤ p := by
  by_contra! hsmall
  obtain ⟨i, j, _, hpEq⟩ := supplier_form_below_3361 hP E hm4 hS hp (by decide) hd
    (hsmall.trans_le (by decide))
  have hmul : 2 ^ i * 41 ^ j < 16 := by
    clear * - hsmall hpEq
    omega
  exact deep_form_33554167 hmul (hpEq ▸ (hP p hp).1)

private theorem deep_form_343890451 {i j : ℕ} (hsmall : 2 ^ i * 41 ^ j < 64)
    (hp : (2 * 343890451 * (2 ^ i * 41 ^ j) - 1).Prime) :
    False := by
  obtain ⟨hi, hj⟩ := small_cofactor_exponents3361 (hsmall.trans_le (by decide))
  interval_cases j <;> interval_cases i <;> norm_num at hsmall
  · exact (not_prime_of_proper_divisor (d := 37) (by decide) (by decide) (by decide)) hp
  · exact (not_prime_of_proper_divisor (d := 3) (by decide) (by decide) (by decide)) hp
  · exact (not_prime_of_proper_divisor (d := 61) (by decide) (by decide) (by decide)) hp
  · exact (not_prime_of_proper_divisor (d := 3) (by decide) (by decide) (by decide)) hp
  · exact (not_prime_of_proper_divisor (d := 7) (by decide) (by decide) (by decide)) hp
  · exact (not_prime_of_proper_divisor (d := 3) (by decide) (by decide) (by decide)) hp
  · exact (not_prime_of_proper_divisor (d := 3) (by decide) (by decide) (by decide)) hp

/-- A bound on a simple supplier of 343890451 in the branch containing 131071. -/
theorem deep_supplier_bound_343890451 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ r ∈ P, r)
    (hm4 : m % 4 = 2) (hS : coreWith131071 ⊆ P) (hp : p ∈ P)
    (hd : 343890451 ∣ p + 1) : 44017977727 ≤ p := by
  by_contra! hsmall
  obtain ⟨i, j, _, hpEq⟩ := supplier_form_below_3361 hP E hm4 hS hp (by decide) hd
    (hsmall.trans_le (by decide))
  have hmul : 2 ^ i * 41 ^ j < 64 := by
    clear * - hsmall hpEq
    omega
  exact deep_form_343890451 hmul (hpEq ▸ (hP p hp).1)

/-- Any odd prime supplying 13520383 is at least 108163063. -/
theorem deep_supplier_bound_13520383 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 13520383 ∣ p + 1) : 108163063 ≤ p := by
  by_contra! hsmall
  obtain ⟨t, htpos, ht⟩ := even_supplier_multiplier hp hp2 (by decide) hd
  have htlt : t < 4 := by clear * - ht hsmall; omega
  have hpEq : p = 27040766 * t - 1 := by rw [← ht, Nat.add_sub_cancel]
  rw [hpEq] at hp
  clear * - htpos htlt hp
  interval_cases t
  · exact (not_prime_of_proper_divisor (d := 5) (by decide) (by decide) (by decide)) hp
  · exact (not_prime_of_proper_divisor (d := 3) (by decide) (by decide) (by decide)) hp
  · exact (not_prime_of_proper_divisor (d := 379) (by decide) (by decide) (by decide)) hp

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

/-- The large branch with 3361, 26407 and 166783 requires 524287. -/
theorem requires_524287_of_166783_of_large_h2 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 41)
    (he : n.factorization 41 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) (hn2131 : ¬ 2131 ∣ n) (hd3361 : 3361 ∣ n) (hd26407 : 26407 ∣ n)
    (hd166783 : 166783 ∣ n) : 524287 ∣ n := by
  by_contra hn524287
  have hd4194271 := divisor_4194271_without_524287_of_large_h2 h hS he h4 ha hn2131
    hd3361 hd26407 hd166783 hn524287
  have hd3301 := OMA.Erdos1052Z41TwoAlternatives.divisor_3301_of_3361_of_large_h2 h hS he h4 ha hn2131 hd3361
  have hd163 := OMA.Erdos1052Z41Further.divisor_163_of_large_h2 h hS he h4 ha
  obtain ⟨hd127, hd103⟩ := OMA.Erdos1052Z41.divisor_127_of_large_h2 h hS he h4 ha
  have hd131071 := divisor_131071_of_166783_of_large_h2 h hS he h4 ha hn2131 hd3361 hd26407 hd166783
  have hz : Nat.Prime 41 := by norm_num
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  have hzpf := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({41} : Finset ℕ))
  have hzP : 41 ∉ P := fun hp => (Finset.mem_filter.mp hp).2 (Finset.mem_singleton_self 41)
  have dvd_of_mem (p : ℕ) (hp : p ∈ P) : p ∣ n :=
    (Nat.mem_primeFactors.mp (Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1)).2.1
  have mem_of_dvd (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hp41 : p ≠ 41) (hd : p ∣ n) : p ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hp2, Nat.mem_primeFactors.mpr ⟨hp, hd, h.2.ne'⟩⟩,
      fun heq => hp41 (Finset.mem_singleton.mp heq)⟩
  have he2 : 2 ≤ n.factorization 41 :=
    (hz.pow_dvd_iff_le_factorization h.2.ne').mp ((hS 41).mpr rfl).2.2
  have hedvd : 32 ∣ n.factorization 41 := Nat.dvd_of_mod_eq_zero he
  have he32 := Nat.le_of_dvd (Nat.lt_of_lt_of_le (by decide : 0 < 2) he2) hedvd
  have h127 := mem_of_dvd 127 (by norm_num) (by decide) (by decide) hd127
  have h163 := mem_of_dvd 163 (by norm_num) (by decide) (by decide) hd163
  have hn103 : 103 ∉ P := fun hp => hd103 (dvd_of_mem 103 hp)
  have hn2131' : 2131 ∉ P := fun hp => hn2131 (dvd_of_mem 2131 hp)
  have h3361 := mem_of_dvd 3361 (by norm_num) (by decide) (by decide) hd3361
  have h3301 := mem_of_dvd 3301 (by norm_num) (by decide) (by decide) hd3301
  have h26407 := mem_of_dvd 26407 (by norm_num) (by decide) (by decide) hd26407
  have h166783 := mem_of_dvd 166783 (by norm_num) (by decide) (by decide) hd166783
  have h131071 := mem_of_dvd 131071 (by norm_num) (by decide) (by decide) hd131071
  have h4194271 := mem_of_dvd 4194271 (by norm_num) (by decide) (by decide) hd4194271
  exact impossible_without_524287_of_deep_bounds hP hzP E h4 (Nat.succ_le_of_lt ha) he32 hedvd
    h127 h163 hn103 hn2131' h3361 h3301 h26407 h166783 h131071 h4194271
    (fun hp => hn524287 (dvd_of_mem _ hp))
    (fun hCore _ hp hd => supplier_gap_2096893 hP E h4 hCore hp hd)
    (fun hCore _ hp hd => supplier_gap_4194271 hP E h4 hCore hp hd)
    (fun hCore _ hp hd => deep_supplier_gap_26407 hP E h4 hCore hp hd)
    (fun hCore _ hp hd => deep_supplier_bound_166783 hP E h4 hCore hp hd)
    (fun hCore _ hp hd => deep_supplier_bound_33554167 hP E h4 hCore hp hd)
    (fun hCore _ hp hd => deep_supplier_bound_343890451 hP E h4 hCore hp hd)
    (fun p hp hd => deep_supplier_bound_13520383 (hP p hp).1 (hP p hp).2 hd)
    (fun p hp hd => supplier_bound_10747903 (hP p hp).1 (hP p hp).2 hd)
    (fun p hp hd => supplier_bound_13770751 (hP p hp).1 (hP p hp).2 hd)

end OMA.Erdos1052Z41With26407
