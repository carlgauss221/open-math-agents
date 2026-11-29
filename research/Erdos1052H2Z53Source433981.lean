import Erdos1052H2Z53Without107773

namespace OMA.Erdos1052Z53With421.Branch6781

open scoped BigOperators
open OMA.Erdos1052Z53With421
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)

private theorem source_433981_table {i j a b : ℕ} (hi1 : 1 ≤ i) (hi : i ≤ 8)
    (hj : j ≤ 1) (ha : a ≤ 2) (hb : b ≤ 1)
    (hlim : 2 ^ i * 53 ^ j * 13 ^ a * 127 ^ b < 512)
    (hp : (433981 * (2 ^ i * 53 ^ j * 13 ^ a * 127 ^ b) - 1).Prime) :
    433981 * (2 ^ i * 53 ^ j * 13 ^ a * 127 ^ b) - 1 = 3471847 := by
  interval_cases i <;> interval_cases j <;> interval_cases a <;> interval_cases b
  all_goals norm_num at hlim
  all_goals first | rfl | norm_num at hp

/-- In the 6781 branch a simple supplier of 433981 is 3471847 or at least 222198271. -/
theorem supplier_433981_cutoff_of_mem_6781 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 4 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (hp : p ∈ P) (hd : 433981 ∣ p + 1) : p = 3471847 ∨ 222198271 ≤ p := by
  by_cases hfar : 222198271 ≤ p
  · exact Or.inr hfar
  left
  obtain ⟨k, hk⟩ := hd
  have hkpos : 0 < k := by clear * - hk; omega
  have hlim : k < 512 := by clear * - hk hfar; omega
  have hbig : 433980 ≤ p := by clear * - hk hkpos; omega
  have hodd := Nat.odd_iff.mp ((hP p hp).1.odd_of_ne_two (hP p hp).2)
  have htwo : 2 ∣ p + 1 := by clear * - hodd; omega
  have hkEven : 2 ∣ k := (Nat.prime_two.dvd_mul.mp (hk ▸ htwo)).resolve_left (by decide)
  have hz : Nat.Prime 53 := by norm_num
  obtain ⟨_, _, h5no, h3src⟩ := setup5 hP hz (by decide) E hm4
  have hK : ∀ c : ℕ, c.Prime → c ∣ 53 ^ e → c ∈ ({53} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨F1, _, F3, _, _, _, _, _⟩ := facts hP hK E
  have h13 := OMA.Erdos1052H2Frontier.thirteen_mem_of_large_balance
    (Or.inr (Or.inr rfl)) hP hzP E hm4 hm (by omega)
  let T : Finset ℕ := {2, 53, 13, 127}
  have hsub : k.primeFactors ⊆ T := by
    intro r hr
    by_contra hnT
    obtain ⟨hrPr, hrk, _⟩ := Nat.mem_primeFactors.mp hr
    have hr2 : r ≠ 2 := fun heq => hnT (by simp [T, heq])
    have hr53 : r ≠ 53 := fun heq => hnT (by simp [T, heq])
    have hr13 : r ≠ 13 := fun heq => hnT (by simp [T, heq])
    have hr127 : r ≠ 127 := fun heq => hnT (by simp [T, heq])
    have hrd : r ∣ p + 1 := hk.symm ▸ hrk.mul_left 433981
    have h2r := (hrPr.odd_of_ne_two hr2).coprime_two_left.mul_dvd_of_dvd_of_dvd hkEven hrk
    have hrSmall := Nat.le_of_dvd hkpos h2r
    have hrP := F1 r hrPr hr2 (Finset.notMem_singleton.mpr hr53) p hp hrd
    have hrCore : r ∈ core6781 := by
      by_contra hnCore
      have hcut := additional_simple_prime_bound hP hzP E hm4 hm he h127 h421 h3391 h6781 r hrP hnCore
      clear * - hcut hlim hrSmall
      omega
    have hrCase : r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 211 := by
      simp only [core6781, Finset.mem_insert, Finset.mem_singleton] at hrCore
      clear * - hrCore hr13 hr127 hrSmall hlim
      omega
    rcases hrCase with rfl | rfl | rfl | rfl
    · have heq := h3src p hp hrd
      clear * - heq hbig
      omega
    · exact h5no p hp hrd
    · have heq := F3 7 (by decide) (by decide) (by decide) p hp 13 h13 hrd (by decide)
      clear * - heq hbig
      omega
    · have heq := F3 211 (by norm_num) (by decide) (by decide) p hp 421 h421 hrd (by decide)
      clear * - heq hbig
      omega
  have hi1 : 1 ≤ k.factorization 2 :=
    (Nat.prime_two.dvd_iff_one_le_factorization (Nat.ne_of_gt hkpos)).mp hkEven
  have exponent_le {q b : ℕ} (hq : q.Prime) (hb : 512 ≤ q ^ (b + 1)) :
      k.factorization q ≤ b := by
    by_contra! hbad
    have hpow := (hq.pow_dvd_iff_le_factorization (Nat.ne_of_gt hkpos)).mpr
      (show b + 1 ≤ k.factorization q by omega)
    exact (Nat.not_le.mpr hlim) (hb.trans (Nat.le_of_dvd hkpos hpow))
  have hi := exponent_le (q := 2) (b := 8) Nat.prime_two (by decide)
  have hj := exponent_le (q := 53) (b := 1) hz (by decide)
  have ha := exponent_le (q := 13) (b := 2) (by norm_num) (by decide)
  have hb := exponent_le (q := 127) (b := 1) (by norm_num) (by decide)
  have hform : k = 2 ^ k.factorization 2 * 53 ^ k.factorization 53 *
      13 ^ k.factorization 13 * 127 ^ k.factorization 127 := by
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
  have hpEq : p = 433981 * (2 ^ k.factorization 2 * 53 ^ k.factorization 53 *
      13 ^ k.factorization 13 * 127 ^ k.factorization 127) - 1 := by
    rw [← hform, ← hk, Nat.add_sub_cancel]
  have hpPrime := (hP p hp).1
  rw [hform] at hlim
  rw [hpEq] at hpPrime ⊢
  exact source_433981_table hi1 hi hj ha hb hlim hpPrime

set_option exponentiation.threshold 2411 in
private theorem not_dvd_two_pow_add_one_433981 {m : ℕ} (hm20 : m % 20 ≠ 10) :
    ¬ 433981 ∣ 2 ^ m + 1 := by
  intro hd
  have hr : (2 : ℕ) ^ 2411 ≡ 243439 [MOD 433981] := by decide +kernel
  have hperiod : (243439 : ℕ) ^ 20 ≡ 1 [MOD 433981] := by decide
  have hmod : ((2 : ℕ) ^ m) ^ 2411 ≡ (243439 : ℕ) ^ (m % 20) [MOD 433981] := by
    rw [← pow_mul, Nat.mul_comm m 2411, pow_mul]
    calc
      ((2 : ℕ) ^ 2411) ^ m ≡ (243439 : ℕ) ^ m [MOD 433981] := hr.pow m
      _ = (243439 : ℕ) ^ (m % 20) * ((243439 : ℕ) ^ 20) ^ (m / 20) := by
        rw [← pow_mul, ← pow_add, Nat.mod_add_div]
      _ ≡ (243439 : ℕ) ^ (m % 20) [MOD 433981] := by
        simpa only [one_pow, mul_one] using
          (Nat.ModEq.refl ((243439 : ℕ) ^ (m % 20))).mul (hperiod.pow (m / 20))
  have hpow := hd.trans (Odd.nat_add_dvd_pow_add_pow (2 ^ m) 1 (by decide : Odd (2411 : ℕ)))
  rw [one_pow] at hpow
  have hd' := Nat.modEq_zero_iff_dvd.mp ((hmod.add_right 1).symm.trans hpow.modEq_zero_nat)
  have htable : ∀ j : Fin 20, 433981 ∣ (243439 : ℕ) ^ (j : ℕ) + 1 → (j : ℕ) = 10 := by
    decide +kernel
  exact hm20 (htable ⟨m % 20, Nat.mod_lt _ (by decide)⟩ hd')

set_option exponentiation.threshold 108495 in
private theorem not_dvd_fiftythree_pow_add_one_433981 {e : ℕ} (he2 : e % 2 = 0) :
    ¬ 433981 ∣ 53 ^ e + 1 := by
  intro hd
  have hp : ((53 : ℕ) ^ 2) ^ 108495 ≡ 1 [MOD 433981] := by decide +kernel
  have heq : 2 * (e / 2) = e := by omega
  have hpow := hd.trans (Odd.nat_add_dvd_pow_add_pow (53 ^ e) 1 (by decide : Odd (108495 : ℕ)))
  rw [one_pow, ← pow_mul, Nat.mul_comm e 108495, ← heq, Nat.mul_left_comm, pow_mul, pow_mul] at hpow
  have hmod := ((hp.pow (e / 2)).add_right 1).symm.trans hpow.modEq_zero_nat
  rw [one_pow] at hmod
  exact (by decide : ¬ 433981 ∣ (2 : ℕ)) (Nat.modEq_zero_iff_dvd.mp hmod)

/-- With the exclusion modulo 20 and even e, 433981 has a unique simple source. -/
theorem simple_supplier_of_433981_of_mem_6781 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 4 ≤ e)
    (hm20 : m % 20 ≠ 10) (he2 : e % 2 = 0)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (h433981 : 433981 ∈ P) :
    ∃! p : ℕ, p ∈ P ∧ 433981 ∣ p + 1 ∧ (p = 3471847 ∨ 222198271 ≤ p) := by
  obtain ⟨p, ⟨hp, hd⟩, hu⟩ := Source53887.supply_of_balance hP E h433981 (by decide)
    (not_dvd_two_pow_add_one_433981 hm20) (not_dvd_fiftythree_pow_add_one_433981 he2)
  refine ⟨p, ⟨hp, hd, supplier_433981_cutoff_of_mem_6781 hP hzP E hm4 hm he
    h127 h421 h3391 h6781 hp hd⟩, ?_⟩
  exact fun r hr => hu r ⟨hr.1, hr.2.1⟩

end OMA.Erdos1052Z53With421.Branch6781
