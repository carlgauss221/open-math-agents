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

theorem has_simple_supplier {m e q : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (he : 32 ∣ e)
    (hq : q ∈ ({733, 823, 4231, 8191, 8461} : Finset ℕ)) (hqP : q ∈ P) :
    ∃ p ∈ P, q ∣ p + 1 := by
  have hqPr := (hP q hqP).1
  obtain ⟨h2, hz⟩ := root_factors_excluded hP E hm he hq
  have hprod := (Finset.dvd_prod_of_mem (fun p : ℕ => p) hqP).mul_left (2 ^ (m + 1) * 23 ^ e)
  rw [← E] at hprod
  rcases hqPr.dvd_mul.mp hprod with hpow | hprod
  · rcases hqPr.dvd_mul.mp hpow with hpow | hpow
    · exact (h2 hpow).elim
    · exact (hz (by simpa only [Nat.add_comm] using hpow)).elim
  · exact (Prime.dvd_finsetProd_iff hqPr.prime _).mp hprod

end OMA.Erdos1052Z23Suppliers

namespace OMA.Erdos1052Z23Suppliers

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts two_pow_mul_pow_of_odd_primes_eq)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)
open OMA.Erdos1052Z23Requires4231 (largeCasePrimes additional_prime_bounds)

private theorem short_multiplier {m e p q k : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ r ∈ P, r)
    (hm : m % 4 = 2) (hS : largeCasePrimes ⊆ P) (hp : p ∈ P) (hpLarge : 823 < p)
    (hk : p + 1 = q * k) (hkpos : 0 < k) (hkEven : 2 ∣ k) (hklt : k < 2048) :
    (∃ i j : ℕ, 1 ≤ i ∧ k = 2 ^ i * 23 ^ j) ∨ k = 1466 ∨ k = 1646 := by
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
    have hrsmall := Nat.le_of_dvd hkpos hrk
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
  have hodd_factor (r : ℕ) (hrodd : ¬ 2 ∣ r) (hr : r ∣ k) (hbig : 683 ≤ r) :
      k = r * 2 := by
    obtain ⟨j, hj⟩ := hr
    have hEven : 2 ∣ j := (Nat.prime_two.dvd_mul.mp (hj ▸ hkEven)).resolve_left hrodd
    have hjlt : j < 3 := by
      by_contra! h
      have hle : 683 * 3 ≤ k := calc
        683 * 3 ≤ r * 3 := Nat.mul_le_mul_right 3 hbig
        _ ≤ r * j := Nat.mul_le_mul_left r h
        _ = k := hj.symm
      omega
    have hjne : j ≠ 0 := by
      intro h0
      simp [h0] at hj
      omega
    have hjEq : j = 2 := by omega
    rw [hj, hjEq]
  by_cases h733 : 733 ∣ k
  · exact Or.inr (Or.inl (hodd_factor 733 (by decide) h733 (by decide)))
  by_cases h823 : 823 ∣ k
  · exact Or.inr (Or.inr (hodd_factor 823 (by decide) h823 (by decide)))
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
  have hs := short_multiplier hP E hm hS hp hpLarge hk hkpos hkEven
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
