import Erdos1052H2Z41Source524287With1048447

namespace OMA.Erdos1052Z41With26407

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts two_pow_of_no_odd_prime two_pow_mul_pow_of_odd_primes_eq)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)
open private even_supplier_multiplier cofactor_exponents_below from Erdos1052H2Z41LeafSources
open private source_of_no_roots no_even_root166783 from Erdos1052H2Z41With26407Cap

private theorem small_cofactor_prime {m e p q t r : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hCore : coreWith131071 ⊆ P) (h1048447 : 1048447 ∈ P)
    (hp : p ∈ P) (hq : q = 16777183 ∨ q = 26407) (ht : p + 1 = 2 * q * t)
    (htpos : 0 < t) (htsmall : t < 107584) (hr : r.Prime) (hr2 : r ≠ 2)
    (hrt : r ∣ t) : r = 41 ∨ r = 3361 ∨ r = 26407 := by
  by_cases hr41 : r = 41
  · exact Or.inl hr41
  have hz : Nat.Prime 41 := by norm_num
  have hK : ∀ c : ℕ, c.Prime → c ∣ 41 ^ e → c ∈ ({41} : Finset ℕ) :=
    fun c hc hdiv => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hdiv))
  have hd : q ∣ p + 1 := ⟨2 * t, by rw [ht]; ring⟩
  have hrd : r ∣ p + 1 := by rw [ht]; exact hrt.mul_left _
  have unavailable (x : ℕ) (hx : x ∈ ({5, 13, 1303, 3301, 26407, 166783, 1048447} : Finset ℕ))
      (hpx : p = x) : False := by
    rw [hpx] at hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hq with rfl | rfl <;>
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num at hd
  obtain ⟨_, _, h5no, h3src⟩ := setup5 hP hz (by decide) E hm4
  obtain ⟨F1, _, F3, _, _, _, _, _⟩ := facts hP hK E
  have hrP := F1 r hr hr2 (Finset.notMem_singleton.mpr hr41) p hp hrd
  have hrlt := (Nat.le_of_dvd htpos hrt).trans_lt htsmall
  have hrCore : r ∈ coreWith131071 := by
    by_contra hn
    have := additional_prime_bound_with_131071 hP E hCore r hrP hn
    omega
  have hc : r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 13 ∨ r = 127 ∨ r = 163 ∨ r = 1303 ∨
      r = 3301 ∨ r = 3361 ∨ r = 8191 ∨ r = 26407 := by
    simp only [coreWith131071, Finset.mem_insert, Finset.mem_singleton] at hrCore
    omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (unavailable 5 (by decide) (h3src p hp hrd)).elim
  · exact (h5no p hp hrd).elim
  · exact (unavailable 13 (by decide)
      (F3 7 hr hr2 (by decide) p hp 13 (hCore (by decide)) hrd (by decide))).elim
  · exact (unavailable 3301 (by decide)
      (F3 13 hr hr2 (by decide) p hp 3301 (hCore (by decide)) hrd (by decide))).elim
  · exact (unavailable 3301 (by decide)
      (F3 127 hr hr2 (by decide) p hp 3301 (hCore (by decide)) hrd (by decide))).elim
  · exact (unavailable 1303 (by decide)
      (F3 163 hr hr2 (by decide) p hp 1303 (hCore (by decide)) hrd (by decide))).elim
  · exact (unavailable 166783 (by decide)
      (F3 1303 hr hr2 (by decide) p hp 166783 (hCore (by decide)) hrd (by decide))).elim
  · exact (unavailable 26407 (by decide)
      (F3 3301 hr hr2 (by decide) p hp 26407 (hCore (by decide)) hrd (by decide))).elim
  · exact Or.inr (Or.inl rfl)
  · exact (unavailable 1048447 (by decide)
      (F3 8191 hr hr2 (by decide) p hp 1048447 h1048447 hrd (by decide))).elim
  · exact Or.inr (Or.inr rfl)

private theorem small_quotient_of_cofactor_eq_two_pow {t s k : ℕ}
    (hs : 3361 ≤ s) (htsmall : t < 107584) (ht : t = s * k) (htpos : 0 < t)
    (hodd : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ t → r = 41 ∨ r = 3361 ∨ r = 26407) :
    ∃ i, k = 2 ^ i := by
  have hkpos : 0 < k := Nat.pos_of_ne_zero fun hk => by rw [hk, mul_zero] at ht; omega
  have hklt : k < 41 := by
    have hmul := Nat.mul_le_mul_right k hs
    omega
  apply two_pow_of_no_odd_prime
  intro r hr hr2 hrk
  have hrt : r ∣ t := ht ▸ hrk.mul_left s
  have hrle := Nat.le_of_dvd hkpos hrk
  rcases hodd r hr hr2 hrt with rfl | rfl | rfl <;> omega

private theorem cofactor_eq_two_pow_mul_41_pow {t : ℕ} (htpos : 0 < t)
    (hodd : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ t → r = 41 ∨ r = 3361 ∨ r = 26407)
    (h3361 : ¬ 3361 ∣ t) (h26407 : ¬ 26407 ∣ t) :
    ∃ i j : ℕ, t = 2 ^ i * 41 ^ j := by
  apply two_pow_mul_pow_of_odd_primes_eq htpos.ne'
  intro r hr hr2 hrt
  rcases hodd r hr hr2 hrt with h41 | rfl | rfl
  · exact h41
  · exact (h3361 hrt).elim
  · exact (h26407 hrt).elim

private theorem source_16777183_with_3361_factor {i : ℕ} (hsmall : 3361 * 2 ^ i < 107584)
    (hp : (2 * 16777183 * (3361 * 2 ^ i) - 1).Prime) :
    2 * 16777183 * (3361 * 2 ^ i) - 1 = 451104896503 := by
  have hi : i < 6 := by
    by_contra! hi
    have hp2 := Nat.pow_le_pow_right (by decide : 0 < 2) hi
    omega
  interval_cases i
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 112776224125) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 225552448251) (by decide) (by decide) hp).elim
  · rfl
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 902209793007) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 1804419586015) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 3608839172031) (by decide) (by decide) hp).elim

private theorem source_16777183_with_26407_factor {i : ℕ} (hsmall : 26407 * 2 ^ i < 107584)
    (hp : (2 * 16777183 * (26407 * 2 ^ i) - 1).Prime) : False := by
  have hi : i < 3 := by
    by_contra! hi
    have hp2 := Nat.pow_le_pow_right (by decide : 0 < 2) hi
    omega
  interval_cases i
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 79 ∣ 886070142961) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 1772140285923) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 29 ∣ 3544280571847) (by decide) (by decide) hp

private theorem source_16777183_smooth_cofactor {i j : ℕ} (hsmall : 2 ^ i * 41 ^ j < 107584)
    (hp : (2 * 16777183 * (2 ^ i * 41 ^ j) - 1).Prime) :
    2 * 16777183 * (2 ^ i * 41 ^ j) - 1 = 2751458011 := by
  obtain ⟨hi, hj⟩ := cofactor_exponents_below (k := 17) (l := 4) hsmall (by decide) (by decide)
  interval_cases j <;> interval_cases i <;> norm_num at hsmall
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 33554365) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 67108731) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 19 ∣ 134217463) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 268434927) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 536869855) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 1073739711) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 17 ∣ 2147479423) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 4294958847) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 8589917695) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 17179835391) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 33773 ∣ 34359670783) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 68719341567) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 137438683135) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 274877366271) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 17 ∣ 549754732543) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 1099509465087) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 2199018930175) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 1375729005) (by decide) (by decide) hp).elim
  · rfl
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 5502916023) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 7 ∣ 11005832047) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 22011664095) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 31 ∣ 44023328191) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 88046656383) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 19 ∣ 176093312767) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 352186625535) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 7 ∣ 704373251071) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 1408746502143) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 13 ∣ 2817493004287) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 56404889245) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 112809778491) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 197 ∣ 225619556983) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 451239113967) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 902478227935) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 1804956455871) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 2312600459085) (by decide) (by decide) hp).elim

/-- A simple prime supplying 16777183 has two possibilities below 3609912911743. -/
theorem supplier_gap_16777183_with_1048447 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hCore : coreWith131071 ⊆ P) (h1048447 : 1048447 ∈ P)
    (hp : p ∈ P) (hd : 16777183 ∣ p + 1) :
    p = 2751458011 ∨ (p = 451104896503 ∧ 3361 ∣ p + 1) ∨ 3609912911743 ≤ p := by
  by_cases hlarge : 3609912911743 ≤ p
  · exact Or.inr (Or.inr hlarge)
  have hpPrime := (hP p hp).1
  obtain ⟨t, htpos, ht⟩ := even_supplier_multiplier hpPrime (hP p hp).2 (by decide) hd
  have htsmall : t < 107584 := by clear * - ht hlarge; omega
  have hcofactor (r : ℕ) (hr : r.Prime) (hr2 : r ≠ 2) (hrt : r ∣ t) :=
    small_cofactor_prime hP E hm4 hCore h1048447 hp (Or.inl rfl) ht htpos htsmall hr hr2 hrt
  have hpEq : p = 2 * 16777183 * t - 1 := by rw [← ht, Nat.add_sub_cancel]
  by_cases h3361 : 3361 ∣ t
  · have hs : 3361 ∣ p + 1 := by rw [ht]; exact h3361.mul_left _
    obtain ⟨k, hk⟩ := h3361
    obtain ⟨i, rfl⟩ := small_quotient_of_cofactor_eq_two_pow (by decide) htsmall hk htpos hcofactor
    rw [hk] at hpEq htsmall
    exact Or.inr (Or.inl ⟨hpEq.trans (source_16777183_with_3361_factor htsmall (hpEq ▸ hpPrime)), hs⟩)
  by_cases h26407 : 26407 ∣ t
  · obtain ⟨k, hk⟩ := h26407
    obtain ⟨i, rfl⟩ := small_quotient_of_cofactor_eq_two_pow (by decide) htsmall hk htpos hcofactor
    rw [hk] at hpEq htsmall
    exact (source_16777183_with_26407_factor htsmall (hpEq ▸ hpPrime)).elim
  obtain ⟨i, j, hform⟩ := cofactor_eq_two_pow_mul_41_pow htpos hcofactor h3361 h26407
  rw [hform] at hpEq htsmall
  exact Or.inl (hpEq.trans (source_16777183_smooth_cofactor htsmall (hpEq ▸ hpPrime)))

/-- The simple source of 16777183 is unique for even e. The larger of its two
listed possibilities also supplies 3361. -/
theorem source_of_16777183_with_1048447 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (he2 : 2 ∣ e) (hCore : coreWith131071 ⊆ P)
    (h1048447 : 1048447 ∈ P) (hq : 16777183 ∈ P) :
    ∃! p : ℕ, p ∈ P ∧ 16777183 ∣ p + 1 ∧
      (p = 2751458011 ∨ (p = 451104896503 ∧ 3361 ∣ p + 1) ∨ 3609912911743 ≤ p) := by
  have hqPrime := (hP _ hq).1
  exact source_of_no_roots hP E hq (by decide)
    (no_even_root166783 hqPrime (by decide) (by omega))
    (by rw [add_comm]; exact no_even_root166783 hqPrime (by decide) he2)
    (fun _ hp hd => supplier_gap_16777183_with_1048447 hP E hm4 hCore h1048447 hp hd)

end OMA.Erdos1052Z41With26407
