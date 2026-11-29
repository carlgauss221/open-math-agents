import Erdos1052H2Z23FurtherBranches

/-!
# The z = 23 branch containing 16927 and 194671

The compulsory primes give a product cutoff of 365726 and a lower
bound for the exponent of 2. The cutoff restricts the small suppliers
of 8191 and 823.
-/

namespace OMA.Erdos1052Z23With16927And194671

open scoped BigOperators
open OMA.Erdos1052Z23Requires4231 (largeCasePrimes)
open OMA.Erdos1052Z23BothExtensions (doubleCore)
open OMA.Erdos1052Z83 (lower_prod_cutoff)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts two_pow_mul_pow_of_odd_primes_eq)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)
open OMA.Erdos1052Z23Suppliers (supplier_8191_first_two_cases supplier_823_cases)

/-- The set of compulsory simple primes in this branch. -/
def core : Finset ℕ := insert 194671 (insert 16927 doubleCore)

private theorem knownPrimes_subset : largeCasePrimes ⊆ core := by decide

/-- Every simple prime outside the compulsory set is at least 365726. -/
theorem extra_prime_cutoff {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hS : core ⊆ P) : ∀ p ∈ P, p ∉ core → 365726 ≤ p := by
  have hnum : (2 : ℚ) ≤ (1 + 1 / (365725 : ℚ)) * ∏ p ∈ core, (1 + 1 / (p : ℚ)) := by
    norm_num [core, doubleCore, largeCasePrimes, Finset.prod_insert, Finset.prod_singleton]
  intro p hp hn
  exact Nat.succ_le_of_lt (lower_prod_cutoff hP (by norm_num : Nat.Prime 23) E hS hnum p hp hn)

/-- The two primes 524287 and 1083391 cannot occur together in the 194671 branch. -/
theorem incompatible_mersenne_and_leaf {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hS : core ⊆ P) (h524287 : 524287 ∈ P) : 1083391 ∉ P := by
  intro h1083391
  have hnum : (2 : ℚ) ≤ (1 + 1 / (1209285 : ℚ)) *
      ∏ p ∈ insert 524287 core, (1 + 1 / (p : ℚ)) := by
    norm_num [core, doubleCore, largeCasePrimes, Finset.prod_insert, Finset.prod_singleton]
  exact (by decide : ¬ 1209285 < 1083391)
    (lower_prod_cutoff hP (by norm_num : Nat.Prime 23) E
      (Finset.insert_subset h524287 hS) hnum _ h1083391 (by decide))

/-- The compulsory simple primes force m to be at least 46. -/
theorem exponent_ge_46 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (hS : core ⊆ P) : 46 ≤ m := by
  by_contra! hsmall
  have hm43 : m + 1 + 1 ≤ 44 := by clear * - hm hsmall; omega
  have hd0 : 2 ^ 44 ∣ ∏ p ∈ core, (p + 1) := by
    norm_num [core, doubleCore, largeCasePrimes, Finset.prod_insert, Finset.prod_singleton]
  have hd := hd0.trans (Finset.prod_dvd_prod_of_subset core P (fun p => p + 1) hS)
  have hl : 2 ^ (m + 1 + 1) ∣ 2 ^ (m + 1) * (23 ^ e * ∏ p ∈ P, p) := by
    rw [← mul_assoc, ← E]
    exact (pow_dvd_pow 2 hm43).trans (hd.mul_left ((2 ^ m + 1) * (1 + 23 ^ e)))
  rw [pow_succ 2 (m + 1)] at hl
  have h2 := Nat.dvd_of_mul_dvd_mul_left (by positivity : 0 < 2 ^ (m + 1)) hl
  rcases Nat.prime_two.dvd_mul.mp h2 with h23 | hprod
  · exact (by decide : ¬ 2 ∣ 23) (Nat.prime_two.dvd_of_dvd_pow h23)
  · obtain ⟨p, hp, hdiv⟩ := (Prime.dvd_finsetProd_iff Nat.prime_two.prime _).mp hprod
    exact (hP p hp).2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hP p hp).1).mp hdiv).symm

set_option maxHeartbeats 1200000 in
private theorem small_odd_factor {m e p q k : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ r ∈ P, r)
    (hm : m % 4 = 2) (hS : core ⊆ P) (hp : p ∈ P) (hpbig : 8461 < p)
    (hk : p + 1 = q * k) (hklt : k < 15000) (hke : 2 ∣ k) :
    ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ k → c = 23 ∨ c = 733 ∨ c = 823 := by
  intro c hc hc2 hck
  by_cases hc23 : c = 23
  · exact Or.inl hc23
  have hz : Nat.Prime 23 := by norm_num
  have hK : ∀ r : ℕ, r.Prime → r ∣ 23 ^ e → r ∈ ({23} : Finset ℕ) :=
    fun _ hr hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hr hz).mp (hr.dvd_of_dvd_pow hd))
  obtain ⟨F1, _, F3, _, _, _, _, _⟩ := facts hP hK E
  obtain ⟨_, _, h5no, h3src⟩ := setup5 hP hz (by decide) E hm
  have hd : c ∣ p + 1 := by rw [hk]; exact hck.mul_left q
  have hcP := F1 c hc hc2 (Finset.notMem_singleton.mpr hc23) p hp hd
  have hkpos : 0 < k := by
    by_contra! h0
    simp [Nat.eq_zero_of_le_zero h0] at hk
  have hcle := Nat.le_of_dvd hkpos hck
  have hcmem : c ∈ core := by
    by_contra hnc
    have hcut := extra_prime_cutoff hP E hS c hcP hnc
    clear * - hcut hcle hklt
    omega
  simp only [core, doubleCore, largeCasePrimes, Finset.mem_insert, Finset.mem_singleton] at hcmem
  rcases hcmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · clear * - hcle hklt
    omega
  · clear * - hcle hklt
    omega
  · have hmin := Nat.le_of_dvd hkpos
      (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 2 8191) hke hck)
    clear * - hmin hklt
    omega
  · have hmin := Nat.le_of_dvd hkpos
      (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 2 8461) hke hck)
    clear * - hmin hklt
    omega
  · have hpEq := h3src p hp hd
    omega
  · exact (h5no p hp hd).elim
  · have hpEq := F3 7 (by decide) (by decide) (by decide) p hp 13 (hS (by decide)) hd (by decide)
    omega
  · have hpEq := F3 13 (by decide) (by decide) (by decide) p hp 103 (hS (by decide)) hd (by decide)
    omega
  · have hpEq := F3 103 (by decide) (by decide) (by decide) p hp 823 (hS (by decide)) hd (by decide)
    omega
  · have hpEq := F3 367 (by decide) (by decide) (by decide) p hp 733 (hS (by decide)) hd (by decide)
    omega
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · have hpEq := F3 4231 (by decide) (by decide) (by decide) p hp 8461 (hS (by decide)) hd (by decide)
    omega

private theorem small_pure_8191 {i j : ℕ}
    (hk : 2 ^ i * 23 ^ j < 15000) (hke : 2 ∣ 2 ^ i * 23 ^ j)
    (hpr : (8191 * (2 ^ i * 23 ^ j) - 1).Prime)
    (hlo : 1048447 ≤ 8191 * (2 ^ i * 23 ^ j) - 1) :
    8191 * (2 ^ i * 23 ^ j) - 1 = 1048447 := by
  have hi1 : 1 ≤ i := by
    by_contra! hn
    have heq : i = 0 := by omega
    subst i
    simp only [pow_zero, one_mul] at hke
    exact (by decide : ¬ 2 ∣ 23) (Nat.prime_two.dvd_of_dvd_pow hke)
  have hi : i < 14 := by
    by_contra! hn
    have h := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hn)
      (Nat.succ_le_of_lt (pow_pos (by decide : 0 < (23 : ℕ)) j))
    norm_num at h
    clear * - h hk
    omega
  have hj : j < 3 := by
    by_contra! hn
    have h := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hi1)
      (Nat.pow_le_pow_right (by decide : 0 < (23 : ℕ)) hn)
    norm_num at h
    clear * - h hk
    omega
  interval_cases i <;> interval_cases j
  all_goals norm_num at hk
  all_goals norm_num at hlo
  · exact ((Nat.not_prime_of_dvd_of_lt (by decide : 7 ∣ 8666077) (by decide) (by decide)) hpr).elim
  · exact ((Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 17332155) (by decide) (by decide)) hpr).elim
  · exact ((Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 1507143) (by decide) (by decide)) hpr).elim
  · exact ((Nat.not_prime_of_dvd_of_lt (by decide : 11 ∣ 34664311) (by decide) (by decide)) hpr).elim
  · exact ((Nat.not_prime_of_dvd_of_lt (by decide : 17 ∣ 3014287) (by decide) (by decide)) hpr).elim
  · exact ((Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 69328623) (by decide) (by decide)) hpr).elim
  · exact ((Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 6028575) (by decide) (by decide)) hpr).elim
  · exact ((Nat.not_prime_of_dvd_of_lt (by decide : 769 ∣ 12057151) (by decide) (by decide)) hpr).elim
  · decide
  · exact ((Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 24114303) (by decide) (by decide)) hpr).elim
  · exact ((Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 2096895) (by decide) (by decide)) hpr).elim
  · exact ((Nat.not_prime_of_dvd_of_lt (by decide : 7 ∣ 48228607) (by decide) (by decide)) hpr).elim
  · exact ((Nat.not_prime_of_dvd_of_lt (by decide : 7 ∣ 4193791) (by decide) (by decide)) hpr).elim
  · exact ((Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 96457215) (by decide) (by decide)) hpr).elim
  · exact ((Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 8387583) (by decide) (by decide)) hpr).elim
  · exact ((Nat.not_prime_of_dvd_of_lt (by decide : 1531 ∣ 16775167) (by decide) (by decide)) hpr).elim
  · exact ((Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 33550335) (by decide) (by decide)) hpr).elim
  · exact ((Nat.not_prime_of_dvd_of_lt (by decide : 11 ∣ 67100671) (by decide) (by decide)) hpr).elim

set_option maxHeartbeats 1500000 in
/-- A simple supplier of 8191 is 1048447 or at least 122864999. -/
theorem supplier_8191_very_large {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ r ∈ P, r)
    (hm : m % 4 = 2) (hS : core ⊆ P) (hp : p ∈ P) (hdiv : 8191 ∣ p + 1) :
    p = 1048447 ∨ 122864999 ≤ p := by
  by_cases hlarge : 122864999 ≤ p
  · exact Or.inr hlarge
  left
  have hlo : 1048447 ≤ p := by
    rcases supplier_8191_first_two_cases hP E hm (knownPrimes_subset.trans hS) hp hdiv with h | h | h
    · subst p
      exact ((by decide : ¬ 365726 ≤ 16381) (extra_prime_cutoff hP E hS _ hp (by decide))).elim
    · subst p
      exact ((by decide : ¬ 365726 ≤ 262111) (extra_prime_cutoff hP E hS _ hp (by decide))).elim
    · exact h
  obtain ⟨k, hk⟩ := hdiv
  have hklt : k < 15000 := by clear * - hk hlarge; omega
  have hk0 : k ≠ 0 := by rintro rfl; simp at hk
  have hpEq : p = 8191 * k - 1 := by rw [← hk, Nat.add_sub_cancel]
  have hodd := (hP p hp).1.eq_two_or_odd.resolve_left (hP p hp).2
  have htwo : 2 ∣ p + 1 := by clear * - hodd; omega
  have hke : 2 ∣ k := (Nat.prime_two.dvd_mul.mp (hk ▸ htwo)).resolve_left (by decide)
  have hpbig : 8461 < p := lt_of_lt_of_le (by decide) hlo
  have hn733 : ¬ 733 ∣ k := by
    intro hh
    obtain ⟨l, hl⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 2 733) hke hh
    have hl1 : 1 ≤ l := by clear * - hk0 hl; omega
    have hlu : l ≤ 10 := by clear * - hklt hl; omega
    have hpr := (hP p hp).1
    rw [hpEq, hl] at hpr
    interval_cases l
    · exact (Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 12008005) (by decide) (by decide)) hpr
    · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 24016011) (by decide) (by decide)) hpr
    · have hd3 : 3 ∣ k := by rw [hl]; decide
      have hc := small_odd_factor hP E hm hS hp hpbig hk hklt hke 3 Nat.prime_three (by decide) hd3
      omega
    · exact (Nat.not_prime_of_dvd_of_lt (by decide : 13 ∣ 48032023) (by decide) (by decide)) hpr
    · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 60040029) (by decide) (by decide)) hpr
    · exact (Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 72048035) (by decide) (by decide)) hpr
    · exact (Nat.not_prime_of_dvd_of_lt (by decide : 17 ∣ 84056041) (by decide) (by decide)) hpr
    · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 96064047) (by decide) (by decide)) hpr
    · exact (Nat.not_prime_of_dvd_of_lt (by decide : 61 ∣ 108072053) (by decide) (by decide)) hpr
    · exact (Nat.not_prime_of_dvd_of_lt (by decide : 11 ∣ 120080059) (by decide) (by decide)) hpr
  have hn823 : ¬ 823 ∣ k := by
    intro hh
    obtain ⟨l, hl⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 2 823) hke hh
    have hl1 : 1 ≤ l := by clear * - hk0 hl; omega
    have hlu : l ≤ 9 := by clear * - hklt hl; omega
    have hpr := (hP p hp).1
    rw [hpEq, hl] at hpr
    interval_cases l
    · exact (Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 13482385) (by decide) (by decide)) hpr
    · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 26964771) (by decide) (by decide)) hpr
    · exact (Nat.not_prime_of_dvd_of_lt (by decide : 31 ∣ 40447157) (by decide) (by decide)) hpr
    · exact (Nat.not_prime_of_dvd_of_lt (by decide : 19 ∣ 53929543) (by decide) (by decide)) hpr
    · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 67411929) (by decide) (by decide)) hpr
    · exact (Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 80894315) (by decide) (by decide)) hpr
    · exact (Nat.not_prime_of_dvd_of_lt (by decide : 29 ∣ 94376701) (by decide) (by decide)) hpr
    · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 107859087) (by decide) (by decide)) hpr
    · exact (Nat.not_prime_of_dvd_of_lt (by decide : 11 ∣ 121341473) (by decide) (by decide)) hpr
  obtain ⟨i, j, hkj⟩ := two_pow_mul_pow_of_odd_primes_eq hk0 (fun c hc hc2 hck =>
    (small_odd_factor hP E hm hS hp hpbig hk hklt hke c hc hc2 hck).elim id
      (fun h => h.elim (fun heq => (hn733 (heq ▸ hck)).elim) (fun heq => (hn823 (heq ▸ hck)).elim)))
  have hpr := (hP p hp).1
  rw [hpEq, hkj] at hpr hlo ⊢
  rw [hkj] at hklt hke
  exact small_pure_8191 hklt hke hpr hlo

/-- A simple supplier of 8191 is 1048447 or at least 16775167. -/
theorem supplier_8191_sharp {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ r ∈ P, r)
    (hm : m % 4 = 2) (hS : core ⊆ P) (hp : p ∈ P) (hdiv : 8191 ∣ p + 1) :
    p = 1048447 ∨ 16775167 ≤ p := by
  rcases supplier_8191_very_large hP E hm hS hp hdiv with h | h
  · exact Or.inl h
  · exact Or.inr ((by decide : 16775167 ≤ 122864999).trans h)

private theorem small_pure_823 {i j : ℕ}
    (hk : 2 ^ i * 23 ^ j < 5864)
    (hpr : (823 * (2 ^ i * 23 ^ j) - 1).Prime)
    (hlo : 1685503 ≤ 823 * (2 ^ i * 23 ^ j) - 1) :
    823 * (2 ^ i * 23 ^ j) - 1 = 1685503 := by
  have hi : i < 13 := by
    by_contra! hn
    have h := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hn)
      (Nat.succ_le_of_lt (pow_pos (by decide : 0 < (23 : ℕ)) j))
    norm_num at h
    clear * - h hk
    omega
  have hj : j < 3 := by
    by_contra! hn
    have h := Nat.mul_le_mul (Nat.succ_le_of_lt (pow_pos (by decide : 0 < (2 : ℕ)) i))
      (Nat.pow_le_pow_right (by decide : 0 < (23 : ℕ)) hn)
    norm_num at h
    clear * - h hk
    omega
  interval_cases i <;> interval_cases j
  all_goals norm_num at hk
  all_goals norm_num at hlo
  all_goals norm_num at hpr
  all_goals decide

set_option maxHeartbeats 1500000 in
/-- A simple supplier of 823 is 1685503 or at least 4826071. -/
theorem supplier_823_sharp {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ r ∈ P, r)
    (hm : m % 4 = 2) (hS : core ⊆ P) (hp : p ∈ P) (hdiv : 823 ∣ p + 1) :
    p = 1685503 ∨ 4826071 ≤ p := by
  by_cases hlarge : 4826071 ≤ p
  · exact Or.inr hlarge
  rcases supplier_823_cases hP E hm (knownPrimes_subset.trans hS) hp hdiv with heq | hlo
  · exact Or.inl heq
  left
  obtain ⟨k, hk⟩ := hdiv
  have hklt : k < 5864 := by clear * - hk hlarge; omega
  have hk0 : k ≠ 0 := by rintro rfl; simp at hk
  have hpEq : p = 823 * k - 1 := by rw [← hk, Nat.add_sub_cancel]
  have hodd := (hP p hp).1.eq_two_or_odd.resolve_left (hP p hp).2
  have htwo : 2 ∣ p + 1 := by clear * - hodd; omega
  have hke := (Nat.prime_two.dvd_mul.mp (hk ▸ htwo)).resolve_left (by decide)
  have hn733 : ¬ 733 ∣ k := by
    intro hh
    obtain ⟨l, hl⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 2 733) hke hh
    have hc : l = 1 ∨ l = 2 ∨ l = 3 := by clear * - hklt hk0 hl; omega
    have hpr := (hP p hp).1
    rw [hpEq, hl] at hpr
    rcases hc with rfl | rfl | rfl <;> norm_num at hpr
  have hz : Nat.Prime 23 := by norm_num
  have hK : ∀ r : ℕ, r.Prime → r ∣ 23 ^ e → r ∈ ({23} : Finset ℕ) :=
    fun _ hr hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hr hz).mp (hr.dvd_of_dvd_pow hd))
  obtain ⟨_, _, _, _, _, F6, _, _⟩ := facts hP hK E
  have hn823 : ¬ 823 ∣ k := by
    intro hh
    apply F6 823 (by norm_num) (by decide) (by decide) p hp
    rw [hk]
    exact Nat.mul_dvd_mul_left 823 hh
  have hpbig : 8461 < p := lt_of_lt_of_le (by decide) hlo
  have hks : k < 15000 := hklt.trans (by decide)
  obtain ⟨i, j, hkj⟩ := two_pow_mul_pow_of_odd_primes_eq hk0 (fun c hc hc2 hck =>
    (small_odd_factor hP E hm hS hp hpbig hk hks hke c hc hc2 hck).elim id
      (fun h => h.elim (fun heq => (hn733 (heq ▸ hck)).elim) (fun heq => (hn823 (heq ▸ hck)).elim)))
  have hpr := (hP p hp).1
  have hbase : 1685503 ≤ p := (by decide : 1685503 ≤ 3371007).trans hlo
  rw [hpEq, hkj] at hpr hbase ⊢
  rw [hkj] at hklt
  exact small_pure_823 hklt hpr hbase

end OMA.Erdos1052Z23With16927And194671
