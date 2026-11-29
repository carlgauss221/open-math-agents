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

end OMA.Erdos1052Z41With26407
