import Erdos1052H2Z53Without107773

namespace OMA.Erdos1052Z53With421.Branch6781

open scoped BigOperators
open OMA.Erdos1052Z53With421
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)

private theorem source_127_through_1500000 {i j a : ℕ} (hi1 : 1 ≤ i) (hi : i ≤ 13)
    (hj : j ≤ 2) (ha : a ≤ 3) (hlim : 2 ^ i * 53 ^ j * 13 ^ a < 12000)
    (hplo : 430783 ≤ 127 * (2 ^ i * 53 ^ j * 13 ^ a) - 1)
    (hp : (127 * (2 ^ i * 53 ^ j * 13 ^ a) - 1).Prime) :
    127 * (2 ^ i * 53 ^ j * 13 ^ a) - 1 = 430783 := by
  interval_cases i <;> interval_cases j <;> interval_cases a
  all_goals norm_num at hlim
  all_goals norm_num at hplo
  all_goals norm_num at hp
  all_goals decide

/-- With 53887 present a simple supplier of 127 equals 430783 or is at least 1500000. -/
theorem supplier_127_far_of_mem_53887 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 4 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (h53887 : 53887 ∈ P) (hp : p ∈ P) (hd : 127 ∣ p + 1) : p = 430783 ∨ 1500000 ≤ p := by
  by_cases hfar : 1500000 ≤ p
  · exact Or.inr hfar
  left
  have he3 : 3 ≤ e := by omega
  have hn3301 : 3301 ∉ P := fun h =>
    Required3301Or3391.not_both_3301_and_3391 hP hzP E hm4 hm he3 h127 h421 h h3391
  have hplo := (supplier_127_eq_or_large_fast hP hzP E hm4 hm he3 h127 h421 hp hd).resolve_left
    (fun eq => hn3301 (eq ▸ hp))
  obtain ⟨k, hk⟩ := hd
  have hkpos : 0 < k := by clear * - hk; omega
  have hlim : k < 12000 := by clear * - hk hfar; omega
  have hodd := Nat.odd_iff.mp ((hP p hp).1.odd_of_ne_two (hP p hp).2)
  have htwo : 2 ∣ p + 1 := by clear * - hodd; omega
  have hkEven : 2 ∣ k := (Nat.prime_two.dvd_mul.mp (hk ▸ htwo)).resolve_left (by decide)
  have hz : Nat.Prime 53 := by norm_num
  obtain ⟨_, _, h5no, h3src⟩ := setup5 hP hz (by decide) E hm4
  have hK : ∀ c : ℕ, c.Prime → c ∣ 53 ^ e → c ∈ ({53} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨F1, _, F3, _, _, F6, _, _⟩ := facts hP hK E
  have h13 := OMA.Erdos1052H2Frontier.thirteen_mem_of_large_balance
    (Or.inr (Or.inr rfl)) hP hzP E hm4 hm he3
  let T : Finset ℕ := {2, 53, 13}
  have hsub : k.primeFactors ⊆ T := by
    intro r hr
    by_contra hnT
    obtain ⟨hrPr, hrk, _⟩ := Nat.mem_primeFactors.mp hr
    have hr2 : r ≠ 2 := fun heq => hnT (by simp [T, heq])
    have hr53 : r ≠ 53 := fun heq => hnT (by simp [T, heq])
    have hr13 : r ≠ 13 := fun heq => hnT (by simp [T, heq])
    have hrd : r ∣ p + 1 := hk.symm ▸ hrk.mul_left 127
    have h2r := (hrPr.odd_of_ne_two hr2).coprime_two_left.mul_dvd_of_dvd_of_dvd hkEven hrk
    have hrSmall := Nat.le_of_dvd hkpos h2r
    have hrP := F1 r hrPr hr2 (Finset.notMem_singleton.mpr hr53) p hp hrd
    have hrCore : r ∈ core6781 := by
      by_contra hnCore
      have hcut := additional_simple_prime_bound hP hzP E hm4 hm he h127 h421 h3391 h6781 r hrP hnCore
      clear * - hcut hlim hrSmall
      omega
    have hrCase : r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 127 ∨ r = 211 ∨ r = 421 ∨ r = 3391 := by
      simp only [core6781, Finset.mem_insert, Finset.mem_singleton] at hrCore
      clear * - hrCore hr13 hrSmall hlim
      omega
    rcases hrCase with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by decide : ¬ 127 ∣ 5 + 1) ((h3src p hp hrd) ▸ (show 127 ∣ p + 1 from ⟨k, hk⟩))
    · exact h5no p hp hrd
    · have heq := F3 7 (by decide) (by decide) (by decide) p hp 13 h13 hrd (by decide)
      exact (by decide : ¬ 127 ∣ 13 + 1) (heq ▸ (show 127 ∣ p + 1 from ⟨k, hk⟩))
    · exact F6 127 (by norm_num) (by decide) (by decide) p hp
        (hk.symm ▸ Nat.mul_dvd_mul_left 127 hrk)
    · have heq := F3 211 (by norm_num) (by decide) (by decide) p hp 421 h421 hrd (by decide)
      exact (by decide : ¬ 127 ∣ 421 + 1) (heq ▸ (show 127 ∣ p + 1 from ⟨k, hk⟩))
    · have heq := F3 421 (by norm_num) (by decide) (by decide) p hp 53887 h53887 hrd (by decide)
      exact (by decide : ¬ 127 ∣ 53887 + 1) (heq ▸ (show 127 ∣ p + 1 from ⟨k, hk⟩))
    · have heq := F3 3391 (by norm_num) (by decide) (by decide) p hp 6781 h6781 hrd (by decide)
      exact (by decide : ¬ 127 ∣ 6781 + 1) (heq ▸ (show 127 ∣ p + 1 from ⟨k, hk⟩))
  have hi1 : 1 ≤ k.factorization 2 :=
    (Nat.prime_two.dvd_iff_one_le_factorization (Nat.ne_of_gt hkpos)).mp hkEven
  have exponent_le {q b : ℕ} (hq : q.Prime) (hb : 12000 ≤ q ^ (b + 1)) :
      k.factorization q ≤ b := by
    by_contra! hbad
    have hpow := (hq.pow_dvd_iff_le_factorization (Nat.ne_of_gt hkpos)).mpr
      (show b + 1 ≤ k.factorization q by omega)
    exact (Nat.not_le.mpr hlim) (hb.trans (Nat.le_of_dvd hkpos hpow))
  have hi := exponent_le (q := 2) (b := 13) Nat.prime_two (by decide)
  have hj := exponent_le (q := 53) (b := 2) hz (by decide)
  have ha := exponent_le (q := 13) (b := 3) (by norm_num) (by decide)
  have hform : k = 2 ^ k.factorization 2 * 53 ^ k.factorization 53 * 13 ^ k.factorization 13 := by
    calc
      k = ∏ q ∈ k.primeFactors, q ^ k.factorization q :=
        Nat.prod_primeFactors_pow_factorization (Nat.ne_of_gt hkpos)
      _ = ∏ q ∈ T, q ^ k.factorization q := by
        apply Finset.prod_subset hsub
        intro q _ hq
        have hq0 : k.factorization q = 0 := by
          apply Finsupp.notMem_support_iff.mp
          simpa only [Nat.support_factorization] using hq
        simp [hq0]
      _ = _ := by norm_num [T, Finset.prod_insert, Finset.prod_singleton, mul_assoc]
  have hpEq : p = 127 * (2 ^ k.factorization 2 * 53 ^ k.factorization 53 * 13 ^ k.factorization 13) - 1 := by
    rw [← hform, ← hk, Nat.add_sub_cancel]
  have hpPrime := (hP p hp).1
  rw [hform] at hlim
  rw [hpEq] at hpPrime hplo ⊢
  exact source_127_through_1500000 hi1 hi hj ha hlim hplo hpPrime

/-- In the small multiplier range, a simple supplier of 430783 is impossible. -/
theorem supplier_430783_arithmetic_lower {p : ℕ} (hpr : p.Prime) (hp2 : p ≠ 2)
    (hd : 430783 ∣ p + 1) : 12923489 ≤ p := by
  by_contra! hfar
  obtain ⟨k, hk⟩ := hd
  have hkpos : 0 < k := by clear * - hk; omega
  have hklim : k < 30 := by clear * - hk hfar; omega
  have hodd := Nat.odd_iff.mp (hpr.odd_of_ne_two hp2)
  have htwo : 2 ∣ p + 1 := by clear * - hodd; omega
  have hkEven : 2 ∣ k := (Nat.prime_two.dvd_mul.mp (hk ▸ htwo)).resolve_left (by decide)
  have hpEq : p = 430783 * k - 1 := by rw [← hk, Nat.add_sub_cancel]
  have hpPrime := hpEq ▸ hpr
  have hkc : k = 2 ∨ k = 4 ∨ k = 6 ∨ k = 8 ∨ k = 10 ∨ k = 12 ∨ k = 14 ∨ 
      k = 16 ∨ k = 18 ∨ k = 20 ∨ k = 22 ∨ k = 24 ∨ k = 26 ∨ k = 28 := by
    clear * - hkpos hklim hkEven
    omega
  rcases hkc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 430783 * 2 - 1) (by decide) (by decide) hpPrime
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 430783 * 4 - 1) (by decide) (by decide) hpPrime
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 17 ∣ 430783 * 6 - 1) (by decide) (by decide) hpPrime
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 211 ∣ 430783 * 8 - 1) (by decide) (by decide) hpPrime
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 430783 * 10 - 1) (by decide) (by decide) hpPrime
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 430783 * 12 - 1) (by decide) (by decide) hpPrime
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 19 ∣ 430783 * 14 - 1) (by decide) (by decide) hpPrime
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 430783 * 16 - 1) (by decide) (by decide) hpPrime
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 227 ∣ 430783 * 18 - 1) (by decide) (by decide) hpPrime
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 13 ∣ 430783 * 20 - 1) (by decide) (by decide) hpPrime
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 430783 * 22 - 1) (by decide) (by decide) hpPrime
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 43 ∣ 430783 * 24 - 1) (by decide) (by decide) hpPrime
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 7 ∣ 430783 * 26 - 1) (by decide) (by decide) hpPrime
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 430783 * 28 - 1) (by decide) (by decide) hpPrime

/-- In the small multiplier range, a simple supplier of 1048573 is impossible. -/
theorem supplier_1048573_lower_of_balance {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (hp : p ∈ P) (hd : 1048573 ∣ p + 1) : 46137211 ≤ p := by
  have hpr := (hP p hp).1
  have hp2 := (hP p hp).2
  obtain ⟨_, _, _, h3src⟩ := setup5 hP (by norm_num : Nat.Prime 53) (by decide) E hm4
  by_contra! hfar
  obtain ⟨k, hk⟩ := hd
  have hkpos : 0 < k := by clear * - hk; omega
  have hklim : k < 44 := by clear * - hk hfar; omega
  have hodd := Nat.odd_iff.mp (hpr.odd_of_ne_two hp2)
  have htwo : 2 ∣ p + 1 := by clear * - hodd; omega
  have hkEven : 2 ∣ k := (Nat.prime_two.dvd_mul.mp (hk ▸ htwo)).resolve_left (by decide)
  have hpEq : p = 1048573 * k - 1 := by rw [← hk, Nat.add_sub_cancel]
  have hpPrime := hpEq ▸ hpr
  have hkc : k = 2 ∨ k = 4 ∨ k = 6 ∨ k = 8 ∨ k = 10 ∨ k = 12 ∨ k = 14 ∨ 
      k = 16 ∨ k = 18 ∨ k = 20 ∨ k = 22 ∨ k = 24 ∨ k = 26 ∨ k = 28 ∨ k = 30 ∨ k = 32 ∨ k = 34 ∨ k = 36 ∨ k = 38 ∨ k = 40 ∨ k = 42 := by
    clear * - hkpos hklim hkEven
    omega
  rcases hkc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 1048573 * 2 - 1) (by decide) (by decide) hpPrime
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 1048573 * 4 - 1) (by decide) (by decide) hpPrime
  · have heq := h3src p hp (hk.symm ▸ (by decide : 3 ∣ 1048573 * 6))
    clear * - heq hpEq
    omega
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 7 ∣ 1048573 * 8 - 1) (by decide) (by decide) hpPrime
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 1048573 * 10 - 1) (by decide) (by decide) hpPrime
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 1048573 * 12 - 1) (by decide) (by decide) hpPrime
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 2879 ∣ 1048573 * 14 - 1) (by decide) (by decide) hpPrime
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 1048573 * 16 - 1) (by decide) (by decide) hpPrime
  · have heq := h3src p hp (hk.symm ▸ (by decide : 3 ∣ 1048573 * 18))
    clear * - heq hpEq
    omega
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 19 ∣ 1048573 * 20 - 1) (by decide) (by decide) hpPrime
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 1048573 * 22 - 1) (by decide) (by decide) hpPrime
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 13 ∣ 1048573 * 24 - 1) (by decide) (by decide) hpPrime
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 59 ∣ 1048573 * 26 - 1) (by decide) (by decide) hpPrime
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 1048573 * 28 - 1) (by decide) (by decide) hpPrime
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 71 ∣ 1048573 * 30 - 1) (by decide) (by decide) hpPrime
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 1048573 * 32 - 1) (by decide) (by decide) hpPrime
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 1048573 * 34 - 1) (by decide) (by decide) hpPrime
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 7 ∣ 1048573 * 36 - 1) (by decide) (by decide) hpPrime
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 11 ∣ 1048573 * 38 - 1) (by decide) (by decide) hpPrime
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 1048573 * 40 - 1) (by decide) (by decide) hpPrime
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 1048573 * 42 - 1) (by decide) (by decide) hpPrime

end OMA.Erdos1052Z53With421.Branch6781
