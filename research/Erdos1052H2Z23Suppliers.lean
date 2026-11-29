import Mathlib.FieldTheory.Finite.Basic
import Erdos1052H2FrontierCutoffs
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1

/-!
# Simple prime suppliers in the case z = 23

The odd-index sieve rules out a contribution from the two root factors
to the unsupplied primes in the compulsory core and its first extensions.
-/

namespace OMA.Erdos1052Z23Suppliers

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts two_pow_mul_pow_of_odd_primes_eq)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1 (odd_index_sieve)

private theorem power_eq_one_of_mod {q a d : ℕ}
    (h : a ^ d % q = 1 % q) : (a : ZMod q) ^ d = 1 := by
  simpa only [Nat.cast_pow, Nat.cast_one] using (ZMod.natCast_eq_natCast_iff' (a ^ d) 1 q).mpr h

private theorem repeated_period {q t : ℕ} (h : (((23 : ℕ) ^ 32 % q) ^ t) % q = 1 % q) :
    ((23 : ZMod q) ^ 32) ^ t = 1 := by
  rw [← pow_mul]
  apply power_eq_one_of_mod
  rw [pow_mul, Nat.pow_mod]
  exact h

private theorem no_odd_period_root {q a d : ℕ} (hd : Odd d)
    (hperiod : (a : ZMod q) ^ d = 1) (hne : (-1 : ZMod q) ≠ 1) (i : ℕ) :
    ¬ q ∣ a ^ i + 1 := by
  intro h
  have hzero := (ZMod.natCast_eq_zero_iff (a ^ i + 1) q).mpr h
  push_cast at hzero
  have hneg : (a : ZMod q) ^ i = -1 := eq_neg_of_add_eq_zero_left hzero
  have hpower : ((a : ZMod q) ^ i) ^ d = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, hperiod, one_pow]
  rw [hneg, hd.neg_pow, one_pow] at hpower
  exact hne hpower

private theorem no_repeated_root {q t e : ℕ} (he : 32 ∣ e) (hodd : Odd t)
    (hperiod : ((23 : ZMod q) ^ 32) ^ t = 1) (hne : (-1 : ZMod q) ≠ 1) :
    ¬ q ∣ 23 ^ e + 1 := by
  obtain ⟨j, rfl⟩ := he
  rw [pow_mul]
  exact no_odd_period_root hodd (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hperiod) hne j

private theorem no_two_root_of_index {q d k m : ℕ}
    (hd : d.Prime) (hk : Even k) (ha : ((4 : ZMod q) ^ k) ^ d = 1)
    (hb : (4 : ZMod q) ^ k ≠ 1) (hm : m % 4 = 2) (hn : ¬ d ∣ m / 2) :
    ¬ q ∣ 2 ^ m + 1 := by
  intro hdiv
  have hz := (ZMod.natCast_eq_zero_iff (2 ^ m + 1) q).mpr hdiv
  push_cast at hz
  have hneg : (2 : ZMod q) ^ m = -1 := eq_neg_of_add_eq_zero_left hz
  have htwice : m = 2 * (m / 2) := by omega
  rw [htwice, pow_mul, show (2 : ZMod q) ^ 2 = 4 by norm_num] at hneg
  have hp : (((4 : ZMod q) ^ k) ^ (m / 2)) = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, hneg, hk.neg_pow, one_pow]
  let _ : Fact d.Prime := ⟨hd⟩
  have horder : orderOf ((4 : ZMod q) ^ k) = d := orderOf_eq_prime ha hb
  exact hn (horder ▸ orderOf_dvd_iff_pow_eq_one.mpr hp)

set_option exponentiation.threshold 6144 in
/-- The factors of 2 ^ m + 1 and 23 ^ e + 1 cannot supply these simple primes. -/
theorem root_factors_excluded {m e q : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (he : 32 ∣ e)
    (hq : q ∈ ({733, 823, 4231, 8191, 8461} : Finset ℕ)) :
    (¬ q ∣ 2 ^ m + 1) ∧ (¬ q ∣ 23 ^ e + 1) := by
  have h23 : Nat.Prime 23 := by norm_num
  have hidx {d : ℕ}
      (hd : d ∈ ({9, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
        73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127} : Finset ℕ)) :
      ¬ d ∣ m / 2 := odd_index_sieve hP h23 (Or.inl (by decide)) E hm hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact ⟨no_two_root_of_index (d := 61) (k := 2) (by norm_num) (by decide)
      (by decide) (by decide) hm (hidx (by decide)),
      no_repeated_root (t := 183) he (by decide) (repeated_period (by decide)) (by decide)⟩
  · exact ⟨no_odd_period_root (a := 2) (d := 411) (by decide) (by decide) (by decide) m,
      no_repeated_root (t := 411) he (by decide) (repeated_period (by decide)) (by decide)⟩
  · exact ⟨no_odd_period_root (a := 2) (d := 2115) (by decide) (power_eq_one_of_mod (by decide)) (by decide) m,
      no_repeated_root (t := 705) he (by decide) (repeated_period (by decide)) (by decide)⟩
  · exact ⟨no_odd_period_root (a := 2) (d := 13) (by decide) (by decide) (by decide) m,
      no_repeated_root (t := 1365) he (by decide) (repeated_period (by decide)) (by decide)⟩
  · exact ⟨no_two_root_of_index (d := 47) (k := 18) (by norm_num) (by decide)
      (by decide) (by decide) hm (hidx (by decide)),
      no_repeated_root (t := 2115) he (by decide) (repeated_period (by decide)) (by decide)⟩

private theorem supplier_of_root_exclusions {m e q : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hqP : q ∈ P) (h2 : ¬ q ∣ 2 ^ m + 1) (hz : ¬ q ∣ 23 ^ e + 1) :
    ∃ p ∈ P, q ∣ p + 1 := by
  have hqPr := (hP q hqP).1
  have hprod := (Finset.dvd_prod_of_mem (fun p : ℕ => p) hqP).mul_left (2 ^ (m + 1) * 23 ^ e)
  rw [← E] at hprod
  rcases hqPr.dvd_mul.mp hprod with hpow | hprod
  · rcases hqPr.dvd_mul.mp hpow with hpow | hpow
    · exact (h2 hpow).elim
    · exact (hz (by simpa only [Nat.add_comm] using hpow)).elim
  · exact (Prime.dvd_finsetProd_iff hqPr.prime _).mp hprod

theorem has_simple_supplier {m e q : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (he : 32 ∣ e)
    (hq : q ∈ ({733, 823, 4231, 8191, 8461} : Finset ℕ)) (hqP : q ∈ P) :
    ∃ p ∈ P, q ∣ p + 1 := by
  obtain ⟨h2, hz⟩ := root_factors_excluded hP E hm he hq
  exact supplier_of_root_exclusions hP E hqP h2 hz

end OMA.Erdos1052Z23Suppliers

namespace OMA.Erdos1052Z23Suppliers

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts two_pow_mul_pow_of_odd_primes_eq)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)
open OMA.Erdos1052Z23Requires4231 (largeCasePrimes additional_prime_bounds)

private theorem short_multiplier_5888 {m e p q k : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ r ∈ P, r)
    (hm : m % 4 = 2) (hS : largeCasePrimes ⊆ P) (hp : p ∈ P) (hpLarge : 823 < p)
    (hk : p + 1 = q * k) (hkpos : 0 < k) (hkEven : 2 ∣ k) (hklt : k < 5888) :
    (∃ i j : ℕ, 1 ≤ i ∧ k = 2 ^ i * 23 ^ j) ∨
      k ∈ ({1466, 1646, 2932, 3292, 4398, 4938, 5864} : Finset ℕ) := by
  have hz : Nat.Prime 23 := by norm_num
  have hK : ∀ r : ℕ, r.Prime → r ∣ 23 ^ e → r ∈ ({23} : Finset ℕ) :=
    fun r hr hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hr hz).mp (hr.dvd_of_dvd_pow hd))
  obtain ⟨F1, _, F3, _, _, _, _, _⟩ := facts hP hK E
  obtain ⟨_, _, h5no, h3src⟩ := setup5 hP hz (by decide) E hm
  have hcut := (additional_prime_bounds hP E hS).1
  have hallowed (r : ℕ) (hr : r.Prime) (hr2 : r ≠ 2) (hrk : r ∣ k) : r = 23 ∨ r = 733 ∨ r = 823 := by
    by_cases hrz : r = 23
    · exact Or.inl hrz
    have hd : r ∣ p + 1 := hk.symm ▸ hrk.mul_left q
    have hrP : r ∈ P := F1 r hr hr2 (Finset.notMem_singleton.mpr hrz) p hp hd
    obtain ⟨j, hj⟩ := hrk
    have hrodd : ¬ 2 ∣ r := by
      have hrOdd := hr.eq_two_or_odd.resolve_left hr2
      clear * - hrOdd
      omega
    have hjEven : 2 ∣ j := (Nat.prime_two.dvd_mul.mp (hj ▸ hkEven)).resolve_left hrodd
    have hjPos : 0 < j := by
      by_contra! hj0
      simp [Nat.eq_zero_of_le_zero hj0] at hj
      omega
    have hrsmall : r * 2 ≤ k := hj.symm ▸ Nat.mul_le_mul_left r (Nat.le_of_dvd hjPos hjEven)
    have hrS : r ∈ largeCasePrimes := by
      by_contra hno
      have h := hcut r hrP hno
      omega
    simp only [largeCasePrimes, Finset.mem_insert, Finset.mem_singleton] at hrS
    rcases hrS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have h := h3src p hp hd
      omega
    · exact (h5no p hp hd).elim
    · have h := F3 7 (by decide) (by decide) (by decide) p hp 13 (hS (by decide)) hd (by decide)
      omega
    · have h := F3 13 (by decide) (by decide) (by decide) p hp 103 (hS (by decide)) hd (by decide)
      omega
    · have h := F3 103 (by norm_num) (by decide) (by decide) p hp 823 (hS (by decide)) hd (by decide)
      omega
    · have h := F3 367 (by norm_num) (by decide) (by decide) p hp 733 (hS (by decide)) hd (by decide)
      omega
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · omega
  have hodd_factor (r : ℕ) (hrodd : ¬ 2 ∣ r) (hr : r ∣ k) (hbig : 706 ≤ r) :
      k = r * 2 ∨ k = r * 4 ∨ k = r * 6 ∨ k = r * 8 := by
    obtain ⟨j, hj⟩ := hr
    have hjEven : 2 ∣ j := (Nat.prime_two.dvd_mul.mp (hj ▸ hkEven)).resolve_left hrodd
    have hjlt : j < 10 := by
      by_contra! h
      have hle : 706 * 10 ≤ k := calc
        706 * 10 ≤ r * 10 := Nat.mul_le_mul_right 10 hbig
        _ ≤ r * j := Nat.mul_le_mul_left r h
        _ = k := hj.symm
      omega
    have hjne : j ≠ 0 := by
      intro h0
      simp [h0] at hj
      omega
    have hjEq : j = 2 ∨ j = 4 ∨ j = 6 ∨ j = 8 := by omega
    rw [hj]
    rcases hjEq with rfl | rfl | rfl | rfl <;> simp
  by_cases h733 : 733 ∣ k
  · right
    rcases hodd_factor 733 (by decide) h733 (by decide) with rfl | rfl | rfl | rfl <;> decide
  by_cases h823 : 823 ∣ k
  · right
    rcases hodd_factor 823 (by decide) h823 (by decide) with rfl | rfl | rfl | rfl
    · decide
    · decide
    · decide
    · norm_num at hklt
  left
  obtain ⟨i, j, hij⟩ := two_pow_mul_pow_of_odd_primes_eq (M := k) (z := 23) (by omega)
    (fun r hr hr2 hrk => (hallowed r hr hr2 hrk).resolve_right (by
      rintro (rfl | rfl)
      · exact h733 hrk
      · exact h823 hrk))
  refine ⟨i, j, ?_, hij⟩
  by_contra! hi
  have hi0 : i = 0 := by omega
  rw [hi0, pow_zero, one_mul] at hij
  have hjOdd : (23 ^ j : ℕ) % 2 = 1 := by rw [Nat.pow_mod]; norm_num
  omega

private theorem short_multiplier {m e p q k : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ r ∈ P, r)
    (hm : m % 4 = 2) (hS : largeCasePrimes ⊆ P) (hp : p ∈ P) (hpLarge : 823 < p)
    (hk : p + 1 = q * k) (hkpos : 0 < k) (hkEven : 2 ∣ k) (hklt : k < 4232) :
    (∃ i j : ℕ, 1 ≤ i ∧ k = 2 ^ i * 23 ^ j) ∨
      k ∈ ({1466, 1646, 2932, 3292} : Finset ℕ) := by
  rcases short_multiplier_5888 hP E hm hS hp hpLarge hk hkpos hkEven (by omega) with hf | hs
  · exact Or.inl hf
  · right
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs ⊢
    clear * - hklt hs
    omega

private theorem multiplier_data {q k T I J : ℕ} {S : Finset ℕ} (qPrime : (q * k - 1).Prime)
    (hk : k < T) (hiT : T ≤ 2 ^ I) (hjT : T ≤ 23 ^ J)
    (hdata : ∀ i j : ℕ, 1 ≤ i → i < I → j < J → 2 ^ i * 23 ^ j < T →
      (q * (2 ^ i * 23 ^ j) - 1).Prime → 2 ^ i * 23 ^ j ∈ S)
    (hform : ∃ i j : ℕ, 1 ≤ i ∧ k = 2 ^ i * 23 ^ j) : k ∈ S := by
  obtain ⟨i, j, hi, rfl⟩ := hform
  have h2pos : 1 ≤ (2 : ℕ) ^ i := Nat.succ_le_of_lt (pow_pos (by decide) _)
  have h23pos : 1 ≤ (23 : ℕ) ^ j := Nat.succ_le_of_lt (pow_pos (by decide) _)
  have hi' : i < I := by
    by_contra! h
    have hp := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) h
    have hprod := Nat.mul_le_mul hp h23pos
    omega
  have hj' : j < J := by
    by_contra! h
    have hp := Nat.pow_le_pow_right (by decide : 0 < (23 : ℕ)) h
    have hprod := Nat.mul_le_mul h2pos hp
    omega
  exact hdata i j hi hi' hj' hk qPrime

set_option maxHeartbeats 5000000 in
/-- The simple suppliers have no smaller prime candidates than those listed. -/
theorem lower_bounds_for_simple_suppliers {m e q p : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ r ∈ P, r)
    (hm : m % 4 = 2) (hS : largeCasePrimes ⊆ P) (hp : p ∈ P)
    (hq : q ∈ ({733, 823, 4231, 8191, 8461} : Finset ℕ)) (hd : q ∣ p + 1) :
    (q = 733 → 775513 ≤ p) ∧ (q = 823 → 1685503 ≤ p) ∧
    (q = 4231 → p = 8461 ∨ 135391 ≤ p) ∧
    (q = 8191 → p = 16381 ∨ 262111 ≤ p) ∧
    (q = 8461 → p = 16921 ∨ 1083007 ≤ p) := by
  have hz : Nat.Prime 23 := by norm_num
  have hK : ∀ r : ℕ, r.Prime → r ∣ 23 ^ e → r ∈ ({23} : Finset ℕ) :=
    fun r hr hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hr hz).mp (hr.dvd_of_dvd_pow hd))
  obtain ⟨_, _, _, _, _, F6, _, _⟩ := facts hP hK E
  obtain ⟨k, hk⟩ := hd
  have hkpos : 0 < k := by
    by_contra! h
    have hk0 : k = 0 := by omega
    simp [hk0] at hk
  have hpp := (hP p hp).1
  have hpodd := hpp.eq_two_or_odd.resolve_left (hP p hp).2
  have hqodd : ¬ 2 ∣ q := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> decide
  have hkEven : 2 ∣ k := (Nat.prime_two.dvd_mul.mp (hk ▸ (by omega : 2 ∣ p + 1))).resolve_left hqodd
  have hqge : 733 ≤ q := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    omega
  have hpLarge : 823 < p := by
    have h := Nat.mul_le_mul_left q (Nat.le_of_dvd hkpos hkEven)
    rw [Nat.mul_comm q 2] at h
    omega
  have hpp' : (q * k - 1).Prime := by
    have hEq : q * k - 1 = p := by omega
    exact hEq ▸ hpp
  have hs (hshort : k < 2048) :
      (∃ i j : ℕ, 1 ≤ i ∧ k = 2 ^ i * 23 ^ j) ∨ k = 1466 ∨ k = 1646 := by
    rcases short_multiplier hP E hm hS hp hpLarge hk hkpos hkEven (by omega) with h | h
    · exact Or.inl h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    clear * - h hshort
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro rfl
    by_contra! h
    have hkLT : k < 1058 := by omega
    rcases hs (by omega) with hform | hbad | hbad
    · have : k ∈ (∅ : Finset ℕ) := multiplier_data (I := 11) (J := 3)
        hpp' hkLT (by decide) (by decide) (by
          intro i j hi hi' hj' hlt hn
          interval_cases j <;> interval_cases i <;> first | (norm_num at hlt <;> omega) | norm_num at hn) hform
      exact Finset.notMem_empty _ this
    · omega
    · omega
  · rintro rfl
    by_contra! h
    have hkLT : k < 2048 := by omega
    rcases hs hkLT with hform | rfl | rfl
    · have : k ∈ (∅ : Finset ℕ) := multiplier_data (I := 11) (J := 3)
        hpp' hkLT (by decide) (by decide) (by
          intro i j hi hi' hj' hlt hn
          interval_cases j <;> interval_cases i <;> first | (norm_num at hlt <;> omega) | norm_num at hn) hform
      exact Finset.notMem_empty _ this
    · norm_num at hpp'
    · exact F6 823 (by norm_num) (by decide) (by decide) p hp (hk.symm ▸ (by decide))
  · rintro rfl
    by_cases h : 135391 ≤ p
    · exact Or.inr h
    have hkLT : k < 32 := by omega
    rcases hs (by omega) with hform | hbad | hbad
    · have hh : k ∈ ({2} : Finset ℕ) := multiplier_data (I := 5) (J := 2)
        hpp' hkLT (by decide) (by decide) (by
          intro i j hi hi' hj' hlt hn
          interval_cases j <;> interval_cases i <;> first | decide | (norm_num at hlt <;> omega) | norm_num at hn) hform
      have h2 := Finset.mem_singleton.mp hh
      exact Or.inl (by omega)
    · omega
    · omega
  · rintro rfl
    by_cases h : 262111 ≤ p
    · exact Or.inr h
    have hkLT : k < 32 := by omega
    rcases hs (by omega) with hform | hbad | hbad
    · have hh : k ∈ ({2} : Finset ℕ) := multiplier_data (I := 5) (J := 2)
        hpp' hkLT (by decide) (by decide) (by
          intro i j hi hi' hj' hlt hn
          interval_cases j <;> interval_cases i <;> first | decide | (norm_num at hlt <;> omega) | norm_num at hn) hform
      have h2 := Finset.mem_singleton.mp hh
      exact Or.inl (by omega)
    · omega
    · omega
  · rintro rfl
    by_cases h : 1083007 ≤ p
    · exact Or.inr h
    have hkLT : k < 128 := by omega
    rcases hs (by omega) with hform | hbad | hbad
    · have hh : k ∈ ({2} : Finset ℕ) := multiplier_data (I := 7) (J := 2)
        hpp' hkLT (by decide) (by decide) (by
          intro i j hi hi' hj' hlt hn
          interval_cases j <;> interval_cases i <;> first | decide | (norm_num at hlt <;> omega) | norm_num at hn) hform
      have h2 := Finset.mem_singleton.mp hh
      exact Or.inl (by omega)
    · omega
    · omega

end OMA.Erdos1052Z23Suppliers

namespace OMA.Erdos1052Z23Suppliers

open scoped BigOperators
open OMA.Erdos1052Z23Requires4231 (largeCasePrimes extension_prime_bounds)

/-- If both extensions of the compulsory core occur, at least one of
their simple suppliers is larger than its least candidate. -/
theorem extension_supplier_bounds {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (he : 32 ∣ e)
    (hS : largeCasePrimes ⊆ P) (h8191 : 8191 ∈ P) (h8461 : 8461 ∈ P) :
    ∃ p ∈ P, ∃ q ∈ P, 8191 ∣ p + 1 ∧ 8461 ∣ q + 1 ∧
      ((p = 16381 ∧ 1083007 ≤ q) ∨ (262111 ≤ p ∧ 16921 ≤ q)) := by
  obtain ⟨p, hp, hp8191⟩ := has_simple_supplier hP E hm he (by decide) h8191
  obtain ⟨q, hq, hq8461⟩ := has_simple_supplier hP E hm he (by decide) h8461
  have hpB := (lower_bounds_for_simple_suppliers hP E hm hS hp (by decide) hp8191).2.2.2.1 rfl
  have hqB := (lower_bounds_for_simple_suppliers hP E hm hS hq (by decide) hq8461).2.2.2.2 rfl
  refine ⟨p, hp, q, hq, hp8191, hq8461, ?_⟩
  rcases hpB with hpB | hpB
  · rcases hqB with hqB | hqB
    · subst p
      subst q
      have ht := (extension_prime_bounds hP E hS h8191 h8461).1 hq 16381 hp (by decide)
      omega
    · exact Or.inl ⟨hpB, hqB⟩
  · exact Or.inr ⟨hpB, by omega⟩

end OMA.Erdos1052Z23Suppliers

namespace OMA.Erdos1052Z23Suppliers

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)
open OMA.Erdos1052Z23Requires4231 (largeCasePrimes)

/-- A large H2 solution with repeated odd prime 23 needs a simple prime
supplier of 823 of size at least 1685503. -/
theorem large_h2_has_big_supplier {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 23)
    (he : n.factorization 23 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) :
    ∃ p, p.Prime ∧ n.factorization p = 1 ∧ 823 ∣ p + 1 ∧ 1685503 ≤ p := by
  have hz : Nat.Prime 23 := by norm_num
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  have hzpf := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({23} : Finset ℕ))
  have memP (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (hp23 : p ≠ 23) (hd : p ∣ n) : p ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h2, Nat.mem_primeFactors.mpr ⟨hp, hd, h.2.ne'⟩⟩,
      fun ht => hp23 (Finset.mem_singleton.mp ht)⟩
  have h103 := (OMA.Erdos1052Z23.h2_z23_large_requires_103 h hS he h4 ha).1
  obtain ⟨h733, h367⟩ := OMA.Erdos1052Z23No733.divisors_of_large_h2 h hS he h4 ha
  have h823 := OMA.Erdos1052Z23Requires823.divisor_823_of_large_h2 h hS he h4 ha
  have h4231 := OMA.Erdos1052Z23Requires4231.divisor_4231_of_large_h2 h hS he h4 ha
  have h103P := memP 103 (by norm_num) (by decide) (by decide) h103
  have h823P := memP 823 (by norm_num) (by decide) (by decide) h823
  have hK : ∀ r : ℕ, r.Prime → r ∣ 23 ^ n.factorization 23 → r ∈ ({23} : Finset ℕ) :=
    fun r hr hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hr hz).mp (hr.dvd_of_dvd_pow hd))
  obtain ⟨h3P, h5P, _, _⟩ := setup5 hP hz (by decide) E h4
  obtain ⟨F1, _, _, _, _, _, _, _⟩ := facts hP hK E
  have h13P := F1 13 (by decide) (by decide) (by decide) 103 h103P (by decide)
  have h7P := F1 7 (by decide) (by decide) (by decide) 13 h13P (by decide)
  have hCore : largeCasePrimes ⊆ P := by
    intro r hr
    simp only [largeCasePrimes, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h3P
    · exact h5P
    · exact h7P
    · exact h13P
    · exact h103P
    · exact memP 367 (by norm_num) (by decide) (by decide) h367
    · exact memP 733 (by norm_num) (by decide) (by decide) h733
    · exact h823P
    · exact memP 4231 (by norm_num) (by decide) (by decide) h4231
  obtain ⟨p, hp, hd⟩ := has_simple_supplier hP E h4 (Nat.dvd_of_mod_eq_zero he) (by decide) h823P
  have hpb := (lower_bounds_for_simple_suppliers hP E h4 hCore hp (by decide) hd).2.1 rfl
  have hpN := Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1
  have hp23 : p ≠ 23 := fun hEq => (Finset.mem_filter.mp hp).2 (Finset.mem_singleton.mpr hEq)
  exact ⟨p, (hP p hp).1, hs p hpN (hP p hp).2 hp23, hd, hpb⟩

end OMA.Erdos1052Z23Suppliers


namespace OMA.Erdos1052Z23Suppliers

open scoped BigOperators
open OMA.Erdos1052Z23Requires4231 (largeCasePrimes)

private theorem power_ne_one_of_mod {q a d : ℕ} (h : a ^ d % q ≠ 1 % q) :
    (a : ZMod q) ^ d ≠ 1 := by
  intro hp
  apply h
  apply (ZMod.natCast_eq_natCast_iff' (a ^ d) 1 q).mp
  simpa only [Nat.cast_pow, Nat.cast_one] using hp

set_option exponentiation.threshold 9000 in
/-- The next three compulsory primes obtain their factors from simple primes. -/
theorem next_has_simple_supplier {m e q : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (hm20 : m % 20 ≠ 10) (he : 32 ∣ e)
    (hq : q = 16381 ∨ q = 16921 ∨ q = 16927) (hqP : q ∈ P) :
    ∃ p ∈ P, q ∣ p + 1 := by
  have h5 : ¬ 5 ∣ m / 2 := by
    rintro ⟨i, hi⟩
    omega
  apply supplier_of_root_exclusions hP E hqP
  · rcases hq with rfl | rfl | rfl
    · exact no_two_root_of_index (d := 5) (k := 1638) (by decide) (by decide)
        (by rw [← pow_mul]; exact power_eq_one_of_mod (by decide))
        (power_ne_one_of_mod (by decide)) hm h5
    · exact no_two_root_of_index (d := 5) (k := 282) (by decide) (by decide)
        (by rw [← pow_mul]; exact power_eq_one_of_mod (by decide))
        (power_ne_one_of_mod (by decide)) hm h5
    · exact no_odd_period_root (a := 2) (d := 2821) (by decide)
        (power_eq_one_of_mod (by decide)) (by decide) m
  · rcases hq with rfl | rfl | rfl
    · exact no_repeated_root (t := 4095) he (by decide) (repeated_period (by decide)) (by decide)
    · exact no_repeated_root (t := 423) he (by decide) (repeated_period (by decide)) (by decide)
    · exact no_odd_period_root (a := 23) (d := 2821) (by decide)
        (power_eq_one_of_mod (by decide)) (by decide) e

private theorem not_prime_of_proper_divisor {a d : ℕ} (h1 : 1 < d) (h2 : d < a) (hd : d ∣ a) :
    ¬ a.Prime := by
  intro ha
  rcases (Nat.dvd_prime ha).mp hd with hx | hx
  · exact (ne_of_gt h1) hx
  · exact (ne_of_lt h2) hx

private def smallMultipliers16381 : Finset ℕ :=
  {2, 4, 8, 16, 32, 46, 64, 92, 128, 184, 256, 368, 512, 736, 1024, 1058, 1466, 1472, 1646, 2932, 3292}

private theorem all_small_multipliers_composite16381 {k : ℕ} (hk : k ∈ smallMultipliers16381) :
    ¬ (16381 * k - 1).Prime := by
  simp only [smallMultipliers16381, Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact not_prime_of_proper_divisor (d := 181) (by decide) (by decide) (by decide)
  · exact not_prime_of_proper_divisor (d := 3) (by decide) (by decide) (by decide)
  · exact not_prime_of_proper_divisor (d := 7) (by decide) (by decide) (by decide)
  · exact not_prime_of_proper_divisor (d := 3) (by decide) (by decide) (by decide)
  · exact not_prime_of_proper_divisor (d := 19) (by decide) (by decide) (by decide)
  · exact not_prime_of_proper_divisor (d := 3) (by decide) (by decide) (by decide)
  · exact not_prime_of_proper_divisor (d := 3) (by decide) (by decide) (by decide)
  · exact not_prime_of_proper_divisor (d := 7) (by decide) (by decide) (by decide)
  · exact not_prime_of_proper_divisor (d := 233) (by decide) (by decide) (by decide)
  · exact not_prime_of_proper_divisor (d := 3) (by decide) (by decide) (by decide)
  · exact not_prime_of_proper_divisor (d := 3) (by decide) (by decide) (by decide)
  · exact not_prime_of_proper_divisor (d := 59) (by decide) (by decide) (by decide)
  · exact not_prime_of_proper_divisor (d := 7) (by decide) (by decide) (by decide)
  · exact not_prime_of_proper_divisor (d := 3) (by decide) (by decide) (by decide)
  · exact not_prime_of_proper_divisor (d := 3) (by decide) (by decide) (by decide)
  · exact not_prime_of_proper_divisor (d := 7) (by decide) (by decide) (by decide)
  · exact not_prime_of_proper_divisor (d := 5) (by decide) (by decide) (by decide)
  · exact not_prime_of_proper_divisor (d := 67) (by decide) (by decide) (by decide)
  · exact not_prime_of_proper_divisor (d := 5) (by decide) (by decide) (by decide)
  · exact not_prime_of_proper_divisor (d := 3) (by decide) (by decide) (by decide)
  · exact not_prime_of_proper_divisor (d := 3) (by decide) (by decide) (by decide)

private def smallMultipliers16927 : Finset ℕ :=
  {2, 4, 8, 16, 32, 46, 64, 92, 128, 184, 256, 368, 512, 736, 1024, 1058, 1466, 1472, 1646, 2048, 2116, 2932, 2944, 3292, 4096}

private theorem all_small_multipliers_composite16927 {k : ℕ} (hk : k ∈ smallMultipliers16927) :
    ¬ (16927 * k - 1).Prime := by
  simp only [smallMultipliers16927, Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact not_prime_of_proper_divisor (d := 97) (by decide) (by decide) (by decide)
  · exact not_prime_of_proper_divisor (d := 3) (by decide) (by decide) (by decide)
  · exact not_prime_of_proper_divisor (d := 5) (by decide) (by decide) (by decide)
  · exact not_prime_of_proper_divisor (d := 3) (by decide) (by decide) (by decide)
  · exact not_prime_of_proper_divisor (d := 31) (by decide) (by decide) (by decide)
  · exact not_prime_of_proper_divisor (d := 3) (by decide) (by decide) (by decide)
  · exact not_prime_of_proper_divisor (d := 3) (by decide) (by decide) (by decide)
  · exact not_prime_of_proper_divisor (d := 7) (by decide) (by decide) (by decide)
  · exact not_prime_of_proper_divisor (d := 5) (by decide) (by decide) (by decide)
  · exact not_prime_of_proper_divisor (d := 3) (by decide) (by decide) (by decide)
  · exact not_prime_of_proper_divisor (d := 3) (by decide) (by decide) (by decide)
  · exact not_prime_of_proper_divisor (d := 5) (by decide) (by decide) (by decide)
  · exact not_prime_of_proper_divisor (d := 7) (by decide) (by decide) (by decide)
  · exact not_prime_of_proper_divisor (d := 3) (by decide) (by decide) (by decide)
  · exact not_prime_of_proper_divisor (d := 3) (by decide) (by decide) (by decide)
  · exact not_prime_of_proper_divisor (d := 5) (by decide) (by decide) (by decide)
  · exact not_prime_of_proper_divisor (d := 29) (by decide) (by decide) (by decide)
  · exact not_prime_of_proper_divisor (d := 17) (by decide) (by decide) (by decide)
  · exact not_prime_of_proper_divisor (d := 7) (by decide) (by decide) (by decide)
  · exact not_prime_of_proper_divisor (d := 5) (by decide) (by decide) (by decide)
  · exact not_prime_of_proper_divisor (d := 3) (by decide) (by decide) (by decide)
  · exact not_prime_of_proper_divisor (d := 3) (by decide) (by decide) (by decide)
  · exact not_prime_of_proper_divisor (d := 3) (by decide) (by decide) (by decide)
  · exact not_prime_of_proper_divisor (d := 3) (by decide) (by decide) (by decide)
  · exact not_prime_of_proper_divisor (d := 3) (by decide) (by decide) (by decide)

set_option maxHeartbeats 2000000 in
/-- Lower bounds for simple suppliers of 16381 and 16927. -/
theorem next_supplier_lower_bounds {m e q p : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ r ∈ P, r)
    (hm : m % 4 = 2) (hS : largeCasePrimes ⊆ P) (hp : p ∈ P)
    (hq : q = 16381 ∨ q = 16927) (hd : q ∣ p + 1) :
    (if q = 16381 then 33548287 else 71635063) ≤ p := by
  let bound := if q = 16381 then 2048 else 4232
  have hb : 0 < bound := by unfold bound; split <;> decide
  have hb' : bound ≤ 4232 := by unfold bound; split <;> decide
  suffices h : q * bound - 1 ≤ p by
    rcases hq with rfl | rfl <;> simpa [bound] using h
  by_contra! h
  obtain ⟨k, hk⟩ := hd
  have hqge : 16381 ≤ q := by rcases hq with rfl | rfl <;> decide
  have hqodd : ¬ 2 ∣ q := by rcases hq with rfl | rfl <;> decide
  have hq0 : 0 < q := by omega
  have hkpos : 0 < k := by
    by_contra! h0
    simp [Nat.eq_zero_of_le_zero h0] at hk
  have hpp := (hP p hp).1
  have hpodd := hpp.eq_two_or_odd.resolve_left (hP p hp).2
  have hp2 : 2 ∣ p + 1 := by clear * - hpodd; omega
  have hkEven := (Nat.prime_two.dvd_mul.mp (hk ▸ hp2)).resolve_left hqodd
  have hpLarge : 823 < p := by
    have h2 := Nat.mul_le_mul_left q (Nat.le_of_dvd hkpos hkEven)
    rw [← hk, Nat.mul_comm q 2] at h2
    omega
  have hmul : q * k < q * bound := by
    rw [← hk]
    have hp' := Nat.succ_lt_succ h
    simpa only [Nat.succ_eq_add_one, Nat.sub_add_cancel (Nat.mul_pos hq0 hb)] using hp'
  have hkLT := Nat.lt_of_mul_lt_mul_left hmul
  have hshape := short_multiplier hP E hm hS hp hpLarge hk hkpos hkEven (lt_of_lt_of_le hkLT hb')
  have hpp' : (q * k - 1).Prime := by simpa [← hk] using hpp
  rcases hq with rfl | rfl
  · have hkLT' : k < 2048 := by simpa [bound] using hkLT
    have hmem : k ∈ smallMultipliers16381 := by
      rcases hshape with hshort | hspecial
      · exact multiplier_data (I := 11) (J := 3) hpp' hkLT' (by decide) (by decide) (by
          intro i j hi hi' hj' hlt _
          interval_cases j <;> interval_cases i <;> first | decide | norm_num at hlt) hshort
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hspecial
        rcases hspecial with rfl | rfl | rfl | rfl <;> decide
    exact all_small_multipliers_composite16381 hmem hpp'
  · have hkLT' : k < 4232 := by simpa [bound] using hkLT
    have hmem : k ∈ smallMultipliers16927 := by
      rcases hshape with hshort | hspecial
      · exact multiplier_data (I := 13) (J := 3) hpp' hkLT' (by decide) (by decide) (by
          intro i j hi hi' hj' hlt _
          interval_cases j <;> interval_cases i <;> first | decide | norm_num at hlt) hshort
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hspecial
        rcases hspecial with rfl | rfl | rfl | rfl <;> decide
    exact all_small_multipliers_composite16927 hmem hpp'


/-- The only small simple supplier of 16921 is 135367. -/
theorem supplier_16921_eq_or_large {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ r ∈ P, r)
    (hm : m % 4 = 2) (hS : largeCasePrimes ⊆ P) (hp : p ∈ P) (hd : 16921 ∣ p + 1) :
    p = 135367 ∨ 1082943 ≤ p := by
  by_cases hbig : 1082943 ≤ p
  · exact Or.inr hbig
  obtain ⟨k, hk⟩ := hd
  have hkpos : 0 < k := by
    by_contra! h0
    simp [Nat.eq_zero_of_le_zero h0] at hk
  have hpp := (hP p hp).1
  have hpodd := hpp.eq_two_or_odd.resolve_left (hP p hp).2
  have h2 : 2 ∣ p + 1 := by clear * - hpodd; omega
  have hkEven := (Nat.prime_two.dvd_mul.mp (hk ▸ h2)).resolve_left (by decide)
  have hpLarge : 823 < p := by
    have h := Nat.mul_le_mul_left 16921 (Nat.le_of_dvd hkpos hkEven)
    rw [← hk] at h
    exact Nat.lt_of_succ_lt_succ (lt_of_lt_of_le (by decide : 824 < 16921 * 2) h)
  have hmul : 16921 * k < 16921 * 64 := by
    rw [← hk]
    exact Nat.succ_lt_succ (lt_of_not_ge hbig)
  have hklt := Nat.lt_of_mul_lt_mul_left hmul
  have hpp' : (16921 * k - 1).Prime := by simpa [← hk] using hpp
  have hmem : k ∈ ({2,4,8,16,32,46} : Finset ℕ) := by
    rcases short_multiplier hP E hm hS hp hpLarge hk hkpos hkEven (lt_trans hklt (by decide : 64 < 4232)) with hform | hspecial
    · exact multiplier_data (I := 6) (J := 2) hpp' hklt (by decide) (by decide) (by
        intro i j hi hi' hj' hlt _
        interval_cases j <;> interval_cases i <;> first | decide | norm_num at hlt) hform
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hspecial
      clear * - hspecial hklt
      omega
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (not_prime_of_proper_divisor (d := 43) (by decide) (by decide) (by decide) hpp').elim
  · exact (not_prime_of_proper_divisor (d := 3) (by decide) (by decide) (by decide) hpp').elim
  · exact Or.inl (Nat.succ.inj hk)
  · exact (not_prime_of_proper_divisor (d := 3) (by decide) (by decide) (by decide) hpp').elim
  · exact (not_prime_of_proper_divisor (d := 7) (by decide) (by decide) (by decide) hpp').elim
  · exact (not_prime_of_proper_divisor (d := 3) (by decide) (by decide) (by decide) hpp').elim

/-- A simple supplier of 16927 exists and has at least eight digits. -/
theorem has_large_supplier_of_16927 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ r ∈ P, r)
    (hm : m % 4 = 2) (hm20 : m % 20 ≠ 10) (he : 32 ∣ e)
    (hS : largeCasePrimes ⊆ P) (hq : 16927 ∈ P) :
    ∃ p ∈ P, 16927 ∣ p + 1 ∧ 71635063 ≤ p := by
  obtain ⟨p, hp, hd⟩ := next_has_simple_supplier hP E hm hm20 he (Or.inr (Or.inr rfl)) hq
  refine ⟨p, hp, hd, ?_⟩
  simpa using next_supplier_lower_bounds hP E hm hS hp (Or.inr rfl) hd

/-- Any simple supplier of 94207 is at least 1507311. -/
theorem supplier_94207_lower {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ r ∈ P, r)
    (hm : m % 4 = 2) (hS : largeCasePrimes ⊆ P) (hp : p ∈ P) (hd : 94207 ∣ p + 1) :
    1507311 ≤ p := by
  by_contra! hlt
  obtain ⟨k, hk⟩ := hd
  have hkpos : 0 < k := by
    by_contra! h0
    simp [Nat.eq_zero_of_le_zero h0] at hk
  have hpp := (hP p hp).1
  have hpodd := hpp.eq_two_or_odd.resolve_left (hP p hp).2
  have hp2 : 2 ∣ p + 1 := by
    clear * - hpodd
    omega
  have hkEven := (Nat.prime_two.dvd_mul.mp (hk ▸ hp2)).resolve_left (by decide)
  have hpLarge : 823 < p := by
    have h := Nat.mul_le_mul_left 94207 (Nat.le_of_dvd hkpos hkEven)
    rw [← hk] at h
    exact Nat.lt_of_succ_lt_succ (lt_of_lt_of_le (by decide : 824 < 94207 * 2) h)
  have hmul : 94207 * k < 94207 * 16 := by
    rw [← hk]
    exact Nat.succ_lt_succ hlt
  have hklt := Nat.lt_of_mul_lt_mul_left hmul
  have hpp' : (94207 * k - 1).Prime := by simpa [← hk] using hpp
  have hmem : k ∈ ({2, 4, 8} : Finset ℕ) := by
    rcases short_multiplier hP E hm hS hp hpLarge hk hkpos hkEven
      (lt_trans hklt (by decide : 16 < 4232)) with hform | hspecial
    · exact multiplier_data (I := 4) (J := 1) hpp' hklt (by decide) (by decide) (by
        intro i j hi hi' hj' _ _
        interval_cases j
        interval_cases i <;> decide) hform
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hspecial
      clear * - hspecial hklt
      omega
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl
  · exact not_prime_of_proper_divisor (d := 29) (by decide) (by decide) (by decide) hpp'
  · exact not_prime_of_proper_divisor (d := 3) (by decide) (by decide) (by decide) hpp'
  · exact not_prime_of_proper_divisor (d := 5) (by decide) (by decide) (by decide) hpp'

private theorem supplier_multiplier_5888 {m e q p T : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ r ∈ P, r)
    (hm : m % 4 = 2) (hS : largeCasePrimes ⊆ P) (hp : p ∈ P)
    (hq : 733 ≤ q) (hqodd : ¬ 2 ∣ q) (hT : T ≤ 5888)
    (hbelow : p + 1 < q * T) (hd : q ∣ p + 1) :
    ∃ k, p + 1 = q * k ∧ k < T ∧
      ((∃ i j : ℕ, 1 ≤ i ∧ k = 2 ^ i * 23 ^ j) ∨
        k ∈ ({1466, 1646, 2932, 3292, 4398, 4938, 5864} : Finset ℕ)) := by
  obtain ⟨k, hk⟩ := hd
  have hkpos : 0 < k := by
    by_contra! h0
    simp [Nat.eq_zero_of_le_zero h0] at hk
  have hpodd := (hP p hp).1.eq_two_or_odd.resolve_left (hP p hp).2
  have hp2 : 2 ∣ p + 1 := by
    clear * - hpodd
    omega
  have hkEven := (Nat.prime_two.dvd_mul.mp (hk ▸ hp2)).resolve_left hqodd
  have hpLarge : 823 < p := by
    have h2 := Nat.mul_le_mul_left q (Nat.le_of_dvd hkpos hkEven)
    have h3 : 733 * 2 ≤ q * 2 := Nat.mul_le_mul_right 2 hq
    have h4 := (h3.trans h2).trans_eq hk.symm
    exact Nat.lt_of_succ_lt_succ (lt_of_lt_of_le (by decide : 824 < 733 * 2) h4)
  have hklt := Nat.lt_of_mul_lt_mul_left (hk ▸ hbelow)
  exact ⟨k, hk, hklt, short_multiplier_5888 hP E hm hS hp hpLarge hk hkpos hkEven (lt_of_lt_of_le hklt hT)⟩

private theorem short_supplier_multiplier {m e q p T : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ r ∈ P, r)
    (hm : m % 4 = 2) (hS : largeCasePrimes ⊆ P) (hp : p ∈ P)
    (hq : 733 ≤ q) (hqodd : ¬ 2 ∣ q) (hT : T ≤ 4232)
    (hbelow : p + 1 < q * T) (hd : q ∣ p + 1) :
    ∃ k, p + 1 = q * k ∧ k < T ∧
      ((∃ i j : ℕ, 1 ≤ i ∧ k = 2 ^ i * 23 ^ j) ∨
        k ∈ ({1466, 1646, 2932, 3292} : Finset ℕ)) := by
  obtain ⟨k, hk, hklt, hshape⟩ := supplier_multiplier_5888 hP E hm hS hp hq hqodd
    (by omega) hbelow hd
  refine ⟨k, hk, hklt, ?_⟩
  rcases hshape with hf | hs
  · exact Or.inl hf
  · right
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs ⊢
    clear * - hklt hT hs
    omega

/-- A simple supplier of 194671 is at least 6229471. -/
theorem supplier_194671_lower {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ r ∈ P, r)
    (hm : m % 4 = 2) (hS : largeCasePrimes ⊆ P) (hp : p ∈ P) (hd : 194671 ∣ p + 1) :
    6229471 ≤ p := by
  by_contra! hlt
  obtain ⟨k, hk, hklt, hshape⟩ := short_supplier_multiplier (T := 32) hP E hm hS hp
    (by decide) (by decide) (by decide) (Nat.succ_lt_succ hlt) hd
  have hpp : (194671 * k - 1).Prime := by simpa [← hk] using (hP p hp).1
  have hmem : k ∈ ({2, 4, 8, 16} : Finset ℕ) := by
    rcases hshape with hform | hspecial
    · exact multiplier_data (I := 5) (J := 2) hpp hklt (by decide) (by decide) (by
        intro i j hi hi' hj' hlt _
        interval_cases j <;> interval_cases i <;> first | decide | norm_num at hlt) hform
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hspecial
      clear * - hspecial hklt
      omega
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl | rfl
  · exact not_prime_of_proper_divisor (d := 59) (by decide) (by decide) (by decide) hpp
  · exact not_prime_of_proper_divisor (d := 3) (by decide) (by decide) (by decide) hpp
  · exact not_prime_of_proper_divisor (d := 7) (by decide) (by decide) (by decide) hpp
  · exact not_prime_of_proper_divisor (d := 3) (by decide) (by decide) (by decide) hpp

/-- The two first possibilities and a bound for all larger simple suppliers of 8461. -/
theorem supplier_8461_next_cases {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ r ∈ P, r)
    (hm : m % 4 = 2) (hS : largeCasePrimes ⊆ P) (hp : p ∈ P) (hd : 8461 ∣ p + 1) :
    p = 16921 ∨ p = 1083007 ∨ 3113647 ≤ p := by
  by_cases hbig : 3113647 ≤ p
  · exact Or.inr (Or.inr hbig)
  have hlt : p < 3113647 := lt_of_not_ge hbig
  obtain ⟨k, hk, hklt, hshape⟩ := short_supplier_multiplier (T := 368) hP E hm hS hp
    (by decide) (by decide) (by decide) (Nat.succ_lt_succ hlt) hd
  have hpp : (8461 * k - 1).Prime := by simpa [← hk] using (hP p hp).1
  have hmem : k ∈ ({2, 4, 8, 16, 32, 46, 64, 92, 128, 184, 256} : Finset ℕ) := by
    rcases hshape with hform | hspecial
    · exact multiplier_data (I := 9) (J := 2) hpp hklt (by decide) (by decide) (by
        intro i j hi hi' hj' hlt _
        interval_cases j <;> interval_cases i <;> first | decide | norm_num at hlt) hform
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hspecial
      clear * - hspecial hklt
      omega
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (Nat.succ.inj hk)
  · exact (not_prime_of_proper_divisor (d := 3) (by decide) (by decide) (by decide) hpp).elim
  · exact (not_prime_of_proper_divisor (d := 113) (by decide) (by decide) (by decide) hpp).elim
  · exact (not_prime_of_proper_divisor (d := 3) (by decide) (by decide) (by decide) hpp).elim
  · exact (not_prime_of_proper_divisor (d := 13) (by decide) (by decide) (by decide) hpp).elim
  · exact (not_prime_of_proper_divisor (d := 3) (by decide) (by decide) (by decide) hpp).elim
  · exact (not_prime_of_proper_divisor (d := 3) (by decide) (by decide) (by decide) hpp).elim
  · exact (not_prime_of_proper_divisor (d := 19) (by decide) (by decide) (by decide) hpp).elim
  · exact Or.inr (Or.inl (Nat.succ.inj hk))
  · exact (not_prime_of_proper_divisor (d := 3) (by decide) (by decide) (by decide) hpp).elim
  · exact (not_prime_of_proper_divisor (d := 3) (by decide) (by decide) (by decide) hpp).elim

private theorem no_even_power_root {q a t : ℕ}
    (hq : q.Prime) (hmod : q % 4 = 3) (hEven : 2 ∣ t) :
    ¬ q ∣ a ^ t + 1 := by
  obtain ⟨k, rfl⟩ := hEven
  intro hd
  let _ : Fact q.Prime := ⟨hq⟩
  have hz := (ZMod.natCast_eq_zero_iff (a ^ (2 * k) + 1) q).mpr hd
  push_cast at hz
  have hsq : ((a : ZMod q) ^ k) ^ 2 = -1 := by
    rw [← pow_mul, Nat.mul_comm k 2]
    exact eq_neg_of_add_eq_zero_left hz
  let y : ZMod q := (a : ZMod q) ^ k
  have hy : y ^ 2 = -1 := hsq
  have hy0 : y ≠ 0 := by
    intro hy0
    simp [hy0] at hy
  let u := (q - 1) / 2
  have hu : Odd u := Nat.odd_iff.mpr (by
    dsimp [u]
    clear * - hmod
    omega)
  have hqu : q - 1 = 2 * u := by
    dsimp [u]
    clear * - hmod
    omega
  have hF := ZMod.pow_card_sub_one_eq_one hy0
  rw [hqu, pow_mul, hy, hu.neg_pow, one_pow] at hF
  have htwo : (2 : ZMod q) = 0 := by
    have h := congrArg (fun x : ZMod q => x + 1) hF
    simpa only [neg_add_cancel, one_add_one_eq_two] using h.symm
  have hd2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by exact_mod_cast htwo)
  have hqle := Nat.le_of_dvd (by decide : 0 < 2) hd2
  omega

/-- A prime congruent to three mod four has a simple supplier in this balance. -/
theorem has_supplier_of_mod_four_three {m e q : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm : 2 ∣ m) (he : 2 ∣ e) (hq : q ∈ P) (hmod : q % 4 = 3) :
    ∃ p ∈ P, q ∣ p + 1 :=
  supplier_of_root_exclusions hP E hq
    (no_even_power_root (hP q hq).1 hmod hm)
    (no_even_power_root (hP q hq).1 hmod he)

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1 (odd_half_divisor)

/-- Once 103 is present, the exponent half is coprime to three. -/
theorem three_not_dvd_half_of_103 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (h103 : 103 ∈ P) : ¬ 3 ∣ m / 2 := by
  intro hd
  have hz : Nat.Prime 23 := by norm_num
  have hK : ∀ c : ℕ, c.Prime → c ∣ 23 ^ e → c ∈ ({23} : Finset ℕ) :=
    fun c hc hdiv => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hdiv))
  obtain ⟨_, _, _, F4, _, _, _, _⟩ := facts hP hK E
  have hx : 13 ∣ 2 ^ m + 1 := (by decide : 13 ∣ 4 ^ 3 + 1).trans (odd_half_divisor hm hd)
  exact F4 13 (by decide) (by decide) (by decide) hx 103 h103 (by decide)

/-- Simple suppliers of 1083007 have size at least 19494125. -/
theorem supplier_1083007_lower {p : ℕ} (hpp : p.Prime) (hp2 : p ≠ 2)
    (hd : 1083007 ∣ p + 1) : 19494125 ≤ p := by
  by_contra! hlt
  obtain ⟨k, hk⟩ := hd
  have hpodd := hpp.eq_two_or_odd.resolve_left hp2
  have h2 : 2 ∣ p + 1 := by clear * - hpodd; omega
  have hkEven := (Nat.prime_two.dvd_mul.mp (hk ▸ h2)).resolve_left (by decide)
  have hkpos : 0 < k := by
    by_contra! he
    simp [Nat.eq_zero_of_le_zero he] at hk
  have hmul : 1083007 * k < 1083007 * 18 := by
    rw [← hk]
    exact Nat.succ_lt_succ hlt
  have hklt := Nat.lt_of_mul_lt_mul_left hmul
  have hpp' : (1083007 * k - 1).Prime := by simpa [← hk] using hpp
  have hcases : k = 2 ∨ k = 4 ∨ k = 6 ∨ k = 8 ∨ k = 10 ∨ k = 12 ∨ k = 14 ∨ k = 16 := by
    clear * - hklt hkpos hkEven
    omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact not_prime_of_proper_divisor (d := 149) (by decide) (by decide) (by decide) hpp'
  · exact not_prime_of_proper_divisor (d := 3) (by decide) (by decide) (by decide) hpp'
  · exact not_prime_of_proper_divisor (d := 11) (by decide) (by decide) (by decide) hpp'
  · exact not_prime_of_proper_divisor (d := 5) (by decide) (by decide) (by decide) hpp'
  · exact not_prime_of_proper_divisor (d := 3) (by decide) (by decide) (by decide) hpp'
  · exact not_prime_of_proper_divisor (d := 139) (by decide) (by decide) (by decide) hpp'
  · exact not_prime_of_proper_divisor (d := 163) (by decide) (by decide) (by decide) hpp'
  · exact not_prime_of_proper_divisor (d := 3) (by decide) (by decide) (by decide) hpp'

/-- Two small simple suppliers of 8191 and a bound for the larger ones. -/
theorem supplier_8191_first_two_cases {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ r ∈ P, r)
    (hm : m % 4 = 2) (hS : largeCasePrimes ⊆ P) (hp : p ∈ P) (hd : 8191 ∣ p + 1) :
    p = 16381 ∨ p = 262111 ∨ 1048447 ≤ p := by
  by_cases hbig : 1048447 ≤ p
  · exact Or.inr (Or.inr hbig)
  obtain ⟨k, hk, hklt, hshape⟩ := short_supplier_multiplier (T := 128) hP E hm hS hp
    (by decide) (by decide) (by decide) (Nat.succ_lt_succ (lt_of_not_ge hbig)) hd
  have hpp : (8191 * k - 1).Prime := by simpa [← hk] using (hP p hp).1
  have hmem : k ∈ ({2, 4, 8, 16, 32, 46, 64, 92} : Finset ℕ) := by
    rcases hshape with hform | hspecial
    · exact multiplier_data (I := 7) (J := 2) hpp hklt (by decide) (by decide) (by
        intro i j hi hi' hj' hlt _
        interval_cases j <;> interval_cases i <;> first | decide | norm_num at hlt) hform
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hspecial
      clear * - hspecial hklt
      omega
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (Nat.succ.inj hk)
  · exact (not_prime_of_proper_divisor (d := 3) (by decide) (by decide) (by decide) hpp).elim
  · exact (not_prime_of_proper_divisor (d := 7) (by decide) (by decide) (by decide) hpp).elim
  · exact (not_prime_of_proper_divisor (d := 3) (by decide) (by decide) (by decide) hpp).elim
  · exact Or.inr (Or.inl (Nat.succ.inj hk))
  · exact (not_prime_of_proper_divisor (d := 3) (by decide) (by decide) (by decide) hpp).elim
  · exact (not_prime_of_proper_divisor (d := 3) (by decide) (by decide) (by decide) hpp).elim
  · exact (not_prime_of_proper_divisor (d := 7) (by decide) (by decide) (by decide) hpp).elim

end OMA.Erdos1052Z23Suppliers

namespace OMA.Erdos1052Z23Suppliers

open scoped BigOperators
open OMA.Erdos1052Z23Requires4231 (largeCasePrimes)

/-- A simple supplier of 524287 is 1048573 or at least 16777183. -/
theorem supplier_524287_cases {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ r ∈ P, r)
    (hm : m % 4 = 2) (hS : largeCasePrimes ⊆ P) (hp : p ∈ P) (hd : 524287 ∣ p + 1) :
    p = 1048573 ∨ 16777183 ≤ p := by
  by_cases hfar : 16777183 ≤ p
  · exact Or.inr hfar
  have hlt := lt_of_not_ge hfar
  obtain ⟨k, hk, hklt, hshape⟩ := short_supplier_multiplier (T := 32) hP E hm hS hp
    (by decide) (by decide) (by decide) (Nat.succ_lt_succ hlt) hd
  have hpp : (524287 * k - 1).Prime := by simpa [← hk] using (hP p hp).1
  have hmem : k ∈ ({2, 4, 8, 16} : Finset ℕ) := by
    rcases hshape with hform | hspecial
    · exact multiplier_data (I := 5) (J := 2) hpp hklt (by decide) (by decide) (by
        intro i j hi hi' hj' hlt _
        interval_cases j <;> interval_cases i <;> first | decide | norm_num at hlt) hform
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hspecial
      clear * - hspecial hklt
      omega
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl | rfl
  · exact Or.inl (Nat.succ.inj hk)
  · exact (not_prime_of_proper_divisor (d := 3) (by decide) (by decide) (by decide) hpp).elim
  · exact (not_prime_of_proper_divisor (d := 5) (by decide) (by decide) (by decide) hpp).elim
  · exact (not_prime_of_proper_divisor (d := 3) (by decide) (by decide) (by decide) hpp).elim

private def powModFast (a m n : Nat) : Nat :=
  Nat.binaryRec (1 % m) (fun b _ r => if b then (r * r * a) % m else (r * r) % m) n

private theorem powModFast_spec (a m n : Nat) : powModFast a m n = a ^ n % m := by
  induction n using Nat.binaryRec with
  | zero => simp [powModFast]
  | bit b n ih =>
    unfold powModFast at ih ⊢
    have h := Nat.binaryRec_eq (zero := 1 % m)
      (bit := fun b _ r => if b then (r * r * a) % m else (r * r) % m) b n
      (Or.inl (by simp))
    rw [h, ih]
    cases b
    · have hb : n.bit false = n + n := by simp [Nat.bit, Nat.two_mul]
      rw [hb, pow_add]
      simp [Nat.mod_mul_mod]
    · have hb : n.bit true = n + n + 1 := by simp [Nat.bit, Nat.two_mul]
      rw [hb, pow_succ, pow_add]
      simp only [if_true]
      simp [Nat.mul_mod]

private theorem power_eq_one_iff {p a e : ℕ} :
    (a : ZMod p) ^ e = 1 ↔ powModFast a p e = 1 % p := by
  rw [powModFast_spec]
  simpa only [Nat.cast_pow, Nat.cast_one] using ZMod.natCast_eq_natCast_iff' (a ^ e) 1 p

/-- The exclusion modulo 28 forces a simple supplier when 1048573 occurs. -/
theorem has_supplier_of_1048573 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ r ∈ P, r)
    (hm : m % 4 = 2) (hm28 : m % 28 ≠ 14) (he : 32 ∣ e) (hq : 1048573 ∈ P) :
    ∃ p ∈ P, 1048573 ∣ p + 1 := by
  have h7 : ¬ 7 ∣ m / 2 := by
    rintro ⟨i, hi⟩
    omega
  apply supplier_of_root_exclusions hP E hq
  · apply no_two_root_of_index (d := 7) (k := 149796) (by decide) (by decide) ?_ ?_ hm h7
    · rw [← pow_mul]
      exact power_eq_one_iff.mpr (by decide)
    · intro h
      have hmod : powModFast 4 1048573 149796 ≠ 1 % 1048573 := by decide
      exact hmod (power_eq_one_iff.mp h)
  · apply no_repeated_root (t := 262143) he (by decide) ?_ (by decide)
    rw [← pow_mul]
    exact power_eq_one_iff.mpr (by decide)

/-- Every simple supplier of 1048573 is at least 2147477503. -/
theorem supplier_1048573_lower {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ r ∈ P, r)
    (hm : m % 4 = 2) (hS : largeCasePrimes ⊆ P) (hp : p ∈ P) (hd : 1048573 ∣ p + 1) :
    2147477503 ≤ p := by
  by_contra! hlt
  obtain ⟨k, hk, hklt, hshape⟩ := short_supplier_multiplier (T := 2048) hP E hm hS hp
    (by decide) (by decide) (by decide) (Nat.succ_lt_succ hlt) hd
  have hpp : (1048573 * k - 1).Prime := by simpa [← hk] using (hP p hp).1
  let multipliers : Finset ℕ :=
    {2, 4, 8, 16, 32, 46, 64, 92, 128, 184, 256, 368, 512, 736, 1024, 1058, 1466, 1472, 1646}
  have hmem : k ∈ multipliers := by
    rcases hshape with hform | hspecial
    · exact multiplier_data (I := 11) (J := 3) hpp hklt (by decide) (by decide) (by
        intro i j hi hi' hj' hlt _
        interval_cases j <;> interval_cases i <;> first | decide | norm_num at hlt) hform
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hspecial
      rcases hspecial with rfl | rfl | rfl | rfl
      · decide
      · decide
      · omega
      · omega
  simp only [multipliers, Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact not_prime_of_proper_divisor (d := 5) (by decide) (by decide) (by decide) hpp
  · exact not_prime_of_proper_divisor (d := 3) (by decide) (by decide) (by decide) hpp
  · exact not_prime_of_proper_divisor (d := 7) (by decide) (by decide) (by decide) hpp
  · exact not_prime_of_proper_divisor (d := 3) (by decide) (by decide) (by decide) hpp
  · exact not_prime_of_proper_divisor (d := 5) (by decide) (by decide) (by decide) hpp
  · exact not_prime_of_proper_divisor (d := 3) (by decide) (by decide) (by decide) hpp
  · exact not_prime_of_proper_divisor (d := 3) (by decide) (by decide) (by decide) hpp
  · exact not_prime_of_proper_divisor (d := 5) (by decide) (by decide) (by decide) hpp
  · exact not_prime_of_proper_divisor (d := 13) (by decide) (by decide) (by decide) hpp
  · exact not_prime_of_proper_divisor (d := 3) (by decide) (by decide) (by decide) hpp
  · exact not_prime_of_proper_divisor (d := 3) (by decide) (by decide) (by decide) hpp
  · exact not_prime_of_proper_divisor (d := 11) (by decide) (by decide) (by decide) hpp
  · exact not_prime_of_proper_divisor (d := 5) (by decide) (by decide) (by decide) hpp
  · exact not_prime_of_proper_divisor (d := 3) (by decide) (by decide) (by decide) hpp
  · exact not_prime_of_proper_divisor (d := 3) (by decide) (by decide) (by decide) hpp
  · exact not_prime_of_proper_divisor (d := 7) (by decide) (by decide) (by decide) hpp
  · exact not_prime_of_proper_divisor (d := 17) (by decide) (by decide) (by decide) hpp
  · exact not_prime_of_proper_divisor (d := 5) (by decide) (by decide) (by decide) hpp
  · exact not_prime_of_proper_divisor (d := 7) (by decide) (by decide) (by decide) hpp

/-- The two possible supplier patterns when 524287 occurs.
The smaller first supplier forces a further prime of at least 2147477503. -/
theorem supplier_chain_of_524287 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ r ∈ P, r)
    (hm : m % 4 = 2) (hm28 : m % 28 ≠ 14) (he : 32 ∣ e)
    (hS : largeCasePrimes ⊆ P) (hq : 524287 ∈ P) :
    (∃ p ∈ P, 524287 ∣ p + 1 ∧ 16777183 ≤ p) ∨
    (1048573 ∈ P ∧ ∃ p ∈ P, 1048573 ∣ p + 1 ∧ 2147477503 ≤ p) := by
  have hmEven : 2 ∣ m := Nat.dvd_of_mod_eq_zero (by omega)
  have heEven : 2 ∣ e := (by decide : 2 ∣ (32 : ℕ)).trans he
  obtain ⟨p, hp, hd⟩ := has_supplier_of_mod_four_three hP E hmEven heEven hq (by decide)
  rcases supplier_524287_cases hP E hm hS hp hd with rfl | hfar
  · obtain ⟨r, hr, hdiv⟩ := has_supplier_of_1048573 hP E hm hm28 he hp
    exact Or.inr ⟨hp, r, hr, hdiv, supplier_1048573_lower hP E hm hS hr hdiv⟩
  · exact Or.inl ⟨p, hp, hd, hfar⟩

/-- A simple supplier of 823 is 1685503 or at least 3371007. -/
theorem supplier_823_cases {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ r ∈ P, r)
    (hm : m % 4 = 2) (hS : largeCasePrimes ⊆ P) (hp : p ∈ P) (hd : 823 ∣ p + 1) :
    p = 1685503 ∨ 3371007 ≤ p := by
  by_cases hfar : 3371007 ≤ p
  · exact Or.inr hfar
  have hlt := lt_of_not_ge hfar
  obtain ⟨k, hk, hklt, hshape⟩ := short_supplier_multiplier (T := 4096) hP E hm hS hp
    (by decide) (by decide) (by decide) (Nat.succ_lt_succ hlt) hd
  have hlow := (lower_bounds_for_simple_suppliers hP E hm hS hp (by decide) hd).2.1 rfl
  have hklo : 2048 ≤ k := by clear * - hk hlow; omega
  have hmem : k ∈ ({2048, 2116, 2932, 2944, 3292} : Finset ℕ) := by
    rcases hshape with ⟨i, j, hi, rfl⟩ | hs
    · have hi' : i < 12 := by
        by_contra! hn
        have hh := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hn)
          (Nat.succ_le_of_lt (pow_pos (by decide : 0 < (23 : ℕ)) j))
        norm_num at hh
        clear * - hh hklt
        omega
      have hj' : j < 3 := by
        by_contra! hn
        have hh := Nat.mul_le_mul (Nat.succ_le_of_lt (pow_pos (by decide : 0 < (2 : ℕ)) i))
          (Nat.pow_le_pow_right (by decide : 0 < (23 : ℕ)) hn)
        norm_num at hh
        clear * - hh hklt
        omega
      interval_cases j <;> interval_cases i <;> first | decide | (norm_num at hklt <;> norm_num at hklo)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl | rfl
      · omega
      · omega
      · decide
      · decide
  have hpp : (823 * k - 1).Prime := by simpa [← hk] using (hP p hp).1
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (Nat.succ.inj hk)
  · exact (not_prime_of_proper_divisor (d := 3) (by decide) (by decide) (by decide) hpp).elim
  · exact (not_prime_of_proper_divisor (d := 3) (by decide) (by decide) (by decide) hpp).elim
  · exact (not_prime_of_proper_divisor (d := 3) (by decide) (by decide) (by decide) hpp).elim
  · exact (not_prime_of_proper_divisor (d := 3) (by decide) (by decide) (by decide) hpp).elim

/-- Every simple supplier of 1685503 is at least 53936095. -/
theorem supplier_1685503_lower {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ r ∈ P, r)
    (hm : m % 4 = 2) (hS : largeCasePrimes ⊆ P) (hp : p ∈ P) (hd : 1685503 ∣ p + 1) :
    53936095 ≤ p := by
  by_contra! hlt
  obtain ⟨k, hk, hklt, hshape⟩ := short_supplier_multiplier (T := 32) hP E hm hS hp
    (by decide) (by decide) (by decide) (Nat.succ_lt_succ hlt) hd
  have hpp : (1685503 * k - 1).Prime := by simpa [← hk] using (hP p hp).1
  have hmem : k ∈ ({2, 4, 8, 16} : Finset ℕ) := by
    rcases hshape with hform | hspecial
    · exact multiplier_data (I := 5) (J := 2) hpp hklt (by decide) (by decide) (by
        intro i j hi hi' hj' hlt _
        interval_cases j <;> interval_cases i <;> first | decide | norm_num at hlt) hform
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hspecial
      clear * - hspecial hklt
      omega
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl | rfl
  · exact not_prime_of_proper_divisor (d := 5) (by decide) (by decide) (by decide) hpp
  · exact not_prime_of_proper_divisor (d := 3) (by decide) (by decide) (by decide) hpp
  · exact not_prime_of_proper_divisor (d := 7) (by decide) (by decide) (by decide) hpp
  · exact not_prime_of_proper_divisor (d := 3) (by decide) (by decide) (by decide) hpp

/-- A simple supplier of 733 is 775513 or at least 3102055. -/
theorem supplier_733_cases {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ r ∈ P, r)
    (hm : m % 4 = 2) (hS : largeCasePrimes ⊆ P) (hp : p ∈ P) (hd : 733 ∣ p + 1) :
    p = 775513 ∨ 3102055 ≤ p := by
  by_cases hfar : 3102055 ≤ p
  · exact Or.inr hfar
  have hlt := lt_of_not_ge hfar
  obtain ⟨k, hk, hklt, hshape⟩ := short_supplier_multiplier (T := 4232) hP E hm hS hp
    (by decide) (by decide) (by decide) (Nat.succ_lt_succ hlt) hd
  have hlow := (lower_bounds_for_simple_suppliers hP E hm hS hp (by decide) hd).1 rfl
  have hklo : 1058 ≤ k := by clear * - hk hlow; omega
  have hmem : k ∈ ({1058, 1466, 1472, 1646, 2048, 2116, 2932, 2944, 3292, 4096} : Finset ℕ) := by
    rcases hshape with ⟨i, j, hi, rfl⟩ | hs
    · have hi' : i < 13 := by
        by_contra! hn
        have hh := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hn)
          (Nat.succ_le_of_lt (pow_pos (by decide : 0 < (23 : ℕ)) j))
        norm_num at hh
        clear * - hh hklt
        omega
      have hj' : j < 3 := by
        by_contra! hn
        have hh := Nat.mul_le_mul (Nat.succ_le_of_lt (pow_pos (by decide : 0 < (2 : ℕ)) i))
          (Nat.pow_le_pow_right (by decide : 0 < (23 : ℕ)) hn)
        norm_num at hh
        clear * - hh hklt
        omega
      interval_cases j <;> interval_cases i <;> first | decide | (norm_num at hklt <;> norm_num at hklo)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl | rfl
      · decide
      · decide
      · decide
      · decide
  have hpp : (733 * k - 1).Prime := by simpa [← hk] using (hP p hp).1
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (Nat.succ.inj hk)
  · exact (not_prime_of_proper_divisor (d := 7) (by decide) (by decide) (by decide) hpp).elim
  · exact (not_prime_of_proper_divisor (d := 5) (by decide) (by decide) (by decide) hpp).elim
  · exact (not_prime_of_proper_divisor (d := 13) (by decide) (by decide) (by decide) hpp).elim
  · exact (not_prime_of_proper_divisor (d := 1103) (by decide) (by decide) (by decide) hpp).elim
  · exact (not_prime_of_proper_divisor (d := 3) (by decide) (by decide) (by decide) hpp).elim
  · exact (not_prime_of_proper_divisor (d := 3) (by decide) (by decide) (by decide) hpp).elim
  · exact (not_prime_of_proper_divisor (d := 3) (by decide) (by decide) (by decide) hpp).elim
  · exact (not_prime_of_proper_divisor (d := 3) (by decide) (by decide) (by decide) hpp).elim
  · exact (not_prime_of_proper_divisor (d := 3) (by decide) (by decide) (by decide) hpp).elim

/-- A simple supplier of 1083391 is at least 34668511. -/
theorem supplier_1083391_sharp {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ r ∈ P, r)
    (hm : m % 4 = 2) (hS : largeCasePrimes ⊆ P) (hp : p ∈ P)
    (hd : 1083391 ∣ p + 1) : 34668511 ≤ p := by
  by_contra! hlt
  obtain ⟨k, hk, hklt, hshape⟩ := short_supplier_multiplier (T := 32) hP E hm hS hp
    (by decide) (by decide) (by decide) (Nat.succ_lt_succ hlt) hd
  have hpp : (1083391 * k - 1).Prime := by simpa [← hk] using (hP p hp).1
  have hmem : k ∈ ({2, 4, 8, 16} : Finset ℕ) := by
    rcases hshape with hform | hspecial
    · exact multiplier_data (I := 5) (J := 2) hpp hklt (by decide) (by decide) (by
        intro i j hi hi' hj' hlt _
        interval_cases j <;> interval_cases i <;> first | decide | norm_num at hlt) hform
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hspecial
      clear * - hspecial hklt
      omega
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl | rfl
  · exact not_prime_of_proper_divisor (d := 61) (by decide) (by decide) (by decide) hpp
  · exact not_prime_of_proper_divisor (d := 3) (by decide) (by decide) (by decide) hpp
  · exact not_prime_of_proper_divisor (d := 7) (by decide) (by decide) (by decide) hpp
  · exact not_prime_of_proper_divisor (d := 3) (by decide) (by decide) (by decide) hpp

/-- A simple supplier of 1685503 is at least 862977535. -/
theorem supplier_1685503_sharp {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ r ∈ P, r)
    (hm : m % 4 = 2) (hS : largeCasePrimes ⊆ P) (hp : p ∈ P)
    (hd : 1685503 ∣ p + 1) : 862977535 ≤ p := by
  by_contra! hlt
  obtain ⟨k, hk, hklt, hshape⟩ := short_supplier_multiplier (T := 512) hP E hm hS hp
    (by decide) (by decide) (by decide) (Nat.succ_lt_succ hlt) hd
  have hpp : (1685503 * k - 1).Prime := by simpa [← hk] using (hP p hp).1
  have hmem : k ∈ ({2, 4, 8, 16, 32, 46, 64, 92, 128, 184, 256, 368} : Finset ℕ) := by
    rcases hshape with hform | hspecial
    · exact multiplier_data (I := 9) (J := 2) hpp hklt (by decide) (by decide) (by
        intro i j hi hi' hj' hlt _
        interval_cases j <;> interval_cases i <;> first | decide | norm_num at hlt) hform
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hspecial
      clear * - hspecial hklt
      omega
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact not_prime_of_proper_divisor (d := 5) (by decide) (by decide) (by decide) hpp
  · exact not_prime_of_proper_divisor (d := 3) (by decide) (by decide) (by decide) hpp
  · exact not_prime_of_proper_divisor (d := 7) (by decide) (by decide) (by decide) hpp
  · exact not_prime_of_proper_divisor (d := 3) (by decide) (by decide) (by decide) hpp
  · exact not_prime_of_proper_divisor (d := 5) (by decide) (by decide) (by decide) hpp
  · exact not_prime_of_proper_divisor (d := 3) (by decide) (by decide) (by decide) hpp
  · exact not_prime_of_proper_divisor (d := 3) (by decide) (by decide) (by decide) hpp
  · exact not_prime_of_proper_divisor (d := 5) (by decide) (by decide) (by decide) hpp
  · exact not_prime_of_proper_divisor (d := 101) (by decide) (by decide) (by decide) hpp
  · exact not_prime_of_proper_divisor (d := 3) (by decide) (by decide) (by decide) hpp
  · exact not_prime_of_proper_divisor (d := 3) (by decide) (by decide) (by decide) hpp
  · exact not_prime_of_proper_divisor (d := 79) (by decide) (by decide) (by decide) hpp

/-- When 775513 is absent, a simple supplier of 733 is at least 4315903. -/
theorem supplier_733_without_775513 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ r ∈ P, r)
    (hm : m % 4 = 2) (hS : largeCasePrimes ⊆ P) (hp : p ∈ P)
    (hn775513 : 775513 ∉ P) (hd : 733 ∣ p + 1) : 4315903 ≤ p := by
  by_contra! hlt
  obtain ⟨k, hk, hklt, hshape⟩ := supplier_multiplier_5888 (T := 5888) hP E hm hS hp
    (by decide) (by decide) (by decide) (Nat.succ_lt_succ hlt) hd
  have hlow := (supplier_733_cases hP E hm hS hp hd).resolve_left (fun h => hn775513 (h ▸ hp))
  have hklo : 4232 ≤ k := by clear * - hk hlow; omega
  have hmem : k ∈ ({4232, 4398, 4938, 5864} : Finset ℕ) := by
    rcases hshape with ⟨i, j, hi, rfl⟩ | hs
    · have hi' : i < 13 := by
        by_contra! hn
        have hh := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hn)
          (Nat.succ_le_of_lt (pow_pos (by decide : 0 < (23 : ℕ)) j))
        norm_num at hh
        clear * - hh hklt
        omega
      have hj' : j < 3 := by
        by_contra! hn
        have hh := Nat.mul_le_mul (Nat.succ_le_of_lt (pow_pos (by decide : 0 < (2 : ℕ)) i))
          (Nat.pow_le_pow_right (by decide : 0 < (23 : ℕ)) hn)
        norm_num at hh
        clear * - hh hklt
        omega
      interval_cases j <;> interval_cases i <;> first | decide | (norm_num at hklt <;> norm_num at hklo)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hs ⊢
      clear * - hs hklo
      omega
  have hpp : (733 * k - 1).Prime := by simpa [← hk] using (hP p hp).1
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl | rfl
  · exact not_prime_of_proper_divisor (d := 5) (by decide) (by decide) (by decide) hpp
  · exact not_prime_of_proper_divisor (d := 1723) (by decide) (by decide) (by decide) hpp
  · exact not_prime_of_proper_divisor (d := 7) (by decide) (by decide) (by decide) hpp
  · exact not_prime_of_proper_divisor (d := 79) (by decide) (by decide) (by decide) hpp

/-- Beyond the two small cases, a simple supplier of 8461 is 3113647 or at least 8951737. -/
theorem supplier_8461_sharp_cases {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ r ∈ P, r)
    (hm : m % 4 = 2) (hS : largeCasePrimes ⊆ P) (hp : p ∈ P)
    (hd : 8461 ∣ p + 1) : p = 16921 ∨ p = 1083007 ∨ p = 3113647 ∨ 8951737 ≤ p := by
  rcases supplier_8461_next_cases hP E hm hS hp hd with rfl | rfl | hlow
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  right
  right
  by_cases hfar : 8951737 ≤ p
  · exact Or.inr hfar
  obtain ⟨k, hk, hklt, hshape⟩ := short_supplier_multiplier (T := 1058) hP E hm hS hp
    (by decide) (by decide) (by decide) (Nat.succ_lt_succ (lt_of_not_ge hfar)) hd
  have hklo : 368 ≤ k := by clear * - hk hlow; omega
  have hmem : k ∈ ({368, 512, 736, 1024} : Finset ℕ) := by
    rcases hshape with ⟨i, j, hi, rfl⟩ | hs
    · have hi' : i < 11 := by
        by_contra! hn
        have hh := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hn)
          (Nat.succ_le_of_lt (pow_pos (by decide : 0 < (23 : ℕ)) j))
        norm_num at hh
        clear * - hh hklt
        omega
      have hj' : j < 3 := by
        by_contra! hn
        have hh := Nat.mul_le_mul (Nat.succ_le_of_lt (pow_pos (by decide : 0 < (2 : ℕ)) i))
          (Nat.pow_le_pow_right (by decide : 0 < (23 : ℕ)) hn)
        norm_num at hh
        clear * - hh hklt
        omega
      interval_cases j <;> interval_cases i <;> first | decide | (norm_num at hklt <;> norm_num at hklo)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      clear * - hs hklt
      omega
  have hpp : (8461 * k - 1).Prime := by simpa [← hk] using (hP p hp).1
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl | rfl
  · exact Or.inl (Nat.succ.inj hk)
  · exact (not_prime_of_proper_divisor (d := 11) (by decide) (by decide) (by decide) hpp).elim
  · exact (not_prime_of_proper_divisor (d := 3) (by decide) (by decide) (by decide) hpp).elim
  · exact (not_prime_of_proper_divisor (d := 3) (by decide) (by decide) (by decide) hpp).elim

/-- A simple supplier of 3113647 is at least 286455523. -/
theorem supplier_3113647_lower {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ r ∈ P, r)
    (hm : m % 4 = 2) (hS : largeCasePrimes ⊆ P) (hp : p ∈ P)
    (hd : 3113647 ∣ p + 1) : 286455523 ≤ p := by
  by_contra! hlt
  obtain ⟨k, hk, hklt, hshape⟩ := short_supplier_multiplier (T := 92) hP E hm hS hp
    (by decide) (by decide) (by decide) (Nat.succ_lt_succ hlt) hd
  have hpp : (3113647 * k - 1).Prime := by simpa [← hk] using (hP p hp).1
  have hmem : k ∈ ({2, 4, 8, 16, 32, 46, 64} : Finset ℕ) := by
    rcases hshape with hform | hspecial
    · exact multiplier_data (I := 7) (J := 2) hpp hklt (by decide) (by decide) (by
        intro i j hi hi' hj' hlt _
        interval_cases j <;> interval_cases i <;> first | decide | norm_num at hlt) hform
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hspecial
      clear * - hspecial hklt
      omega
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact not_prime_of_proper_divisor (d := 107) (by decide) (by decide) (by decide) hpp
  · exact not_prime_of_proper_divisor (d := 3) (by decide) (by decide) (by decide) hpp
  · exact not_prime_of_proper_divisor (d := 5) (by decide) (by decide) (by decide) hpp
  · exact not_prime_of_proper_divisor (d := 3) (by decide) (by decide) (by decide) hpp
  · exact not_prime_of_proper_divisor (d := 19) (by decide) (by decide) (by decide) hpp
  · exact not_prime_of_proper_divisor (d := 3) (by decide) (by decide) (by decide) hpp
  · exact not_prime_of_proper_divisor (d := 3) (by decide) (by decide) (by decide) hpp

end OMA.Erdos1052Z23Suppliers
