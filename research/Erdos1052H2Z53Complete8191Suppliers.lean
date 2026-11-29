import Erdos1052H2Z53Without6781
import Erdos1052H2Z53Source53887
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z53With421.Branch8191

open scoped BigOperators
open OMA.Erdos1052Z53With421
open OMA.Erdos1052Z53With421.BranchAbundanceLower (three_not_dvd_half_of_supplier_13)
open OMA.Erdos1052Z53With421.Branch6781.Source53887 (supply_of_balance)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)

open private no_geometric_divisor_of_odd_period from Erdos1052H2Z53Source53887

private def cofactorPrimes : Finset ℕ := {2, 53, 13, 127, 421, 3391}

private theorem twice_prime_le_of_dvd {r k : ℕ} (hr : r.Prime) (hr2 : r ≠ 2)
    (hk : 0 < k) (hk2 : 2 ∣ k) (hrk : r ∣ k) : 2 * r ≤ k :=
  Nat.le_of_dvd hk ((hr.odd_of_ne_two hr2).coprime_two_left.mul_dvd_of_dvd_of_dvd hk2 hrk)

private theorem complete_core_cofactor_form {m e p q k : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ r ∈ P, r)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 3 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h8191 : 8191 ∈ P) (h13567 : 13567 ∈ P)
    (hp : p ∈ P) (hbig : 421 < p) (hq : q.Prime) (hq2 : q ≠ 2) (hq53 : q ≠ 53)
    (hk : p + 1 = q * k) (hlim : k < 11813) :
    let i := k.factorization 2
    let j := k.factorization 53
    let a := k.factorization 13
    let b := k.factorization 127
    let c := k.factorization 421
    let d := k.factorization 3391
    1 ≤ i ∧ i ≤ 13 ∧ j ≤ 2 ∧ a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧ d ≤ 1 ∧
      2 ∣ k ∧ ¬ q ∣ k ∧ k = 2 ^ i * 53 ^ j * 13 ^ a * 127 ^ b * 421 ^ c * 3391 ^ d := by
  have hkpos : 0 < k := by
    apply Nat.pos_of_ne_zero
    intro h
    rw [h, Nat.mul_zero] at hk
    exact Nat.succ_ne_zero p hk
  have hodd := Nat.odd_iff.mp ((hP p hp).1.odd_of_ne_two (hP p hp).2)
  have htwo : 2 ∣ p + 1 := by clear * - hodd; omega
  have hkEven := (Nat.prime_two.dvd_mul.mp (hk ▸ htwo)).resolve_left
    (fun h => (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h |>.symm |> hq2)
  have hz : Nat.Prime 53 := by norm_num
  obtain ⟨_, _, h5no, h3src⟩ := setup5 hP hz (by decide) E hm4
  have hK : ∀ r : ℕ, r.Prime → r ∣ 53 ^ e → r ∈ ({53} : Finset ℕ) := fun r hr hd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hr hz).mp (hr.dvd_of_dvd_pow hd))
  obtain ⟨F1, _, F3, _, _, F6, _, _⟩ := facts hP hK E
  have h13 := OMA.Erdos1052H2Frontier.thirteen_mem_of_large_balance
    (Or.inr (Or.inr rfl)) hP hzP E hm4 hm he
  have hsub : k.primeFactors ⊆ cofactorPrimes := by
    intro r hr
    by_contra hn
    obtain ⟨hrPr, hrk, _⟩ := Nat.mem_primeFactors.mp hr
    have hr2 : r ≠ 2 := fun h => hn (by simp [cofactorPrimes, h])
    have hr53 : r ≠ 53 := fun h => hn (by simp [cofactorPrimes, h])
    have hr13 : r ≠ 13 := fun h => hn (by simp [cofactorPrimes, h])
    have hr127 : r ≠ 127 := fun h => hn (by simp [cofactorPrimes, h])
    have hr421 : r ≠ 421 := fun h => hn (by simp [cofactorPrimes, h])
    have hr3391 : r ≠ 3391 := fun h => hn (by simp [cofactorPrimes, h])
    have hrd : r ∣ p + 1 := hk.symm ▸ hrk.mul_left q
    have hrSmall := twice_prime_le_of_dvd hrPr hr2 hkpos hkEven hrk
    have hrP := F1 r hrPr hr2 (Finset.notMem_singleton.mpr hr53) p hp hrd
    have hrC : r ∈ insert 13567 core8191 := by
      by_contra hnC
      have hcut := (cutoffs_8191 hP hzP E hm4 hm he h127 h421 h3391 h8191).2.1 h13567
      have hfar := hcut r hrP hnC
      clear * - hfar hrSmall hlim
      omega
    have hrCases : r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 211 := by
      simp only [core8191, Finset.mem_insert, Finset.mem_singleton] at hrC
      clear * - hrC hr13 hr127 hr421 hr3391 hrSmall hlim
      omega
    rcases hrCases with rfl | rfl | rfl | rfl
    · have hEq := h3src p hp hrd
      clear * - hEq hbig
      omega
    · exact h5no p hp hrd
    · have hEq := F3 7 (by decide) (by decide) (by decide) p hp 13 h13 hrd (by decide)
      clear * - hEq hbig
      omega
    · have hEq := F3 211 (by norm_num) (by decide) (by decide) p hp 421 h421 hrd (by decide)
      clear * - hEq hbig
      omega
  have hfacOne {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hr53 : r ≠ 53) :
      k.factorization r ≤ 1 := by
    by_contra! h
    have hpow := (hr.pow_dvd_iff_le_factorization (Nat.ne_of_gt hkpos)).mpr (Nat.succ_le_of_lt h)
    exact F6 r hr hr2 (Finset.notMem_singleton.mpr hr53) p hp
      (hk.symm ▸ (show r * r ∣ k from by simpa only [pow_two] using hpow).mul_left q)
  have hi0 := (Nat.prime_two.dvd_iff_one_le_factorization (Nat.ne_of_gt hkpos)).mp hkEven
  have exponent_le {r b : ℕ} (hr : r.Prime) (hb : 11813 ≤ r ^ (b + 1)) :
      k.factorization r ≤ b := by
    by_contra! h
    have hpow := (hr.pow_dvd_iff_le_factorization (Nat.ne_of_gt hkpos)).mpr (Nat.succ_le_of_lt h)
    exact (Nat.not_le.mpr hlim) (hb.trans (Nat.le_of_dvd hkpos hpow))
  have hi := exponent_le (r := 2) (b := 13) Nat.prime_two (by decide)
  have hj := exponent_le (r := 53) (b := 2) hz (by decide)
  have hNoQ : ¬ q ∣ k := fun h => F6 q hq hq2 (Finset.notMem_singleton.mpr hq53) p hp
    (hk.symm ▸ Nat.mul_dvd_mul_left q h)
  refine ⟨hi0, hi, hj, hfacOne (by norm_num) (by decide) (by decide),
    hfacOne (by norm_num) (by decide) (by decide), hfacOne (by norm_num) (by decide) (by decide),
    hfacOne (by norm_num) (by decide) (by decide), hkEven, hNoQ, ?_⟩
  calc
    k = ∏ r ∈ k.primeFactors, r ^ k.factorization r :=
      Nat.prod_primeFactors_pow_factorization (Nat.ne_of_gt hkpos)
    _ = ∏ r ∈ cofactorPrimes, r ^ k.factorization r := by
      apply Finset.prod_subset hsub
      intro r _ hr
      have hzero : k.factorization r = 0 := by
        apply Finsupp.notMem_support_iff.mp
        simpa only [Nat.support_factorization] using hr
      simp [hzero]
    _ = _ := by norm_num [cofactorPrimes, Finset.prod_insert, Finset.prod_singleton, mul_assoc]

private theorem supplier_table_13567 {i j a b c : ℕ}
    (hi0 : 1 ≤ i) (hi : i ≤ 13) (hj : j ≤ 2) (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (hlim : 2 ^ i * 53 ^ j * 13 ^ a * 127 ^ b * 421 ^ c < 3392)
    (hp : (13567 * (2 ^ i * 53 ^ j * 13 ^ a * 127 ^ b * 421 ^ c) - 1).Prime) : 13567 * (2 ^ i * 53 ^ j * 13 ^ a * 127 ^ b * 421 ^ c) - 1 = 352741 ∨ 13567 * (2 ^ i * 53 ^ j * 13 ^ a * 127 ^ b * 421 ^ c) - 1 = 44798233 := by
  interval_cases i <;> interval_cases j <;> interval_cases a <;> interval_cases b <;> interval_cases c
  all_goals norm_num at hlim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 43) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 2267) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 691) (by decide) (by decide) (by decide) hp).elim
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 11) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 19) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 7) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 317) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 191) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 1129) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 11) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 7) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide) hp).elim

private theorem supplier_table_421 {i j a b : ℕ}
    (hi0 : 1 ≤ i) (hi : i ≤ 13) (hj : j ≤ 2) (ha : a ≤ 1) (hb : b ≤ 1)
    (hlim : 2 ^ i * 53 ^ j * 13 ^ a * 127 ^ b < 6782) (hlo : 114877 ≤ 421 * (2 ^ i * 53 ^ j * 13 ^ a * 127 ^ b) - 1)
    (hp : (421 * (2 ^ i * 53 ^ j * 13 ^ a * 127 ^ b) - 1).Prime) : 421 * (2 ^ i * 53 ^ j * 13 ^ a * 127 ^ b) - 1 = 862207 := by
  interval_cases i <;> interval_cases j <;> interval_cases a <;> interval_cases b
  all_goals norm_num at hlim
  all_goals norm_num at hlo
  · exact (Nat.not_prime_of_dvd_of_lt (m := 17) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 19) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 7) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 13) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 11) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 109) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 7) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · rfl
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim

private theorem supplier_table_127 {i j a : ℕ}
    (hi0 : 1 ≤ i) (hi : i ≤ 13) (hj : j ≤ 2) (ha : a ≤ 1)
    (hlim : 2 ^ i * 53 ^ j * 421 ^ a < 11812) (hlo : 430783 ≤ 127 * (2 ^ i * 53 ^ j * 421 ^ a) - 1)
    (hp : (127 * (2 ^ i * 53 ^ j * 421 ^ a) - 1).Prime) : 127 * (2 ^ i * 53 ^ j * 421 ^ a) - 1 = 430783 := by
  interval_cases i <;> interval_cases j <;> interval_cases a
  all_goals norm_num at hlim
  all_goals norm_num at hlo
  · exact (Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · rfl
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 17) (by decide) (by decide) (by decide) hp).elim

/-- The two small simple sources of 13567 in the complete 8191 core. -/
theorem supplier_13567_cases_with_8191 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ r ∈ P, r)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 3 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h8191 : 8191 ∈ P) (h13567 : 13567 ∈ P)
    (hp : p ∈ P) (hd : 13567 ∣ p + 1) :
    p = 352741 ∨ p = 44798233 ∨ 46019263 ≤ p := by
  by_cases hfar : 46019263 ≤ p
  · exact Or.inr (Or.inr hfar)
  have hp0 := Nat.le_of_dvd (Nat.succ_pos p) hd
  have hbig : 421 < p := by omega
  obtain ⟨k, hk⟩ := hd
  have hkpos : 0 < k := by clear * - hk; omega
  have hlim : k < 3392 := by clear * - hk hfar; omega
  obtain ⟨hi0, hi, hj, ha, hb, hc, _, hkEven, _, hform⟩ := complete_core_cofactor_form
    hP hzP E hm4 hm he h127 h421 h3391 h8191 h13567 hp hbig
    (by norm_num : Nat.Prime 13567) (by decide) (by decide) hk (hlim.trans (by decide))
  have hn3391 : ¬ 3391 ∣ k := fun h => (Nat.not_le.mpr hlim)
    ((by decide : 3392 ≤ 2 * 3391).trans (twice_prime_le_of_dvd (by norm_num) (by decide) hkpos hkEven h))
  simp only [Nat.factorization_eq_zero_of_not_dvd hn3391, pow_zero, mul_one] at hform
  have hpEq : p = 13567 * (2 ^ k.factorization 2 * 53 ^ k.factorization 53 *
      13 ^ k.factorization 13 * 127 ^ k.factorization 127 * 421 ^ k.factorization 421) - 1 := by
    rw [← hform, ← hk, Nat.add_sub_cancel]
  have hpr := (hP p hp).1
  rw [hform] at hlim
  rw [hpEq] at hpr ⊢
  exact (supplier_table_13567 hi0 hi hj ha hb hc hlim hpr).elim Or.inl (fun h => Or.inr (Or.inl h))

/-- With 13567 and 16381 present, a simple source of 421 is 862207 or at least 2855221. -/
theorem supplier_421_cases_with_13567_16381 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ r ∈ P, r)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 3 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h8191 : 8191 ∈ P)
    (h13567 : 13567 ∈ P) (h16381 : 16381 ∈ P) (hp : p ∈ P) (hd : 421 ∣ p + 1) :
    p = 862207 ∨ 2855221 ≤ p := by
  by_cases hfar : 2855221 ≤ p
  · exact Or.inr hfar
  left
  have hcut := (cutoffs_8191 hP hzP E hm4 hm he h127 h421 h3391 h8191).2.2.2.1 h13567 h16381
  let C := insert 13567 (insert 16381 core8191)
  have hNoCore : ∀ q ∈ C, ¬ 421 ∣ q + 1 := by decide
  have hlo := hcut p hp (fun hc => hNoCore p hc hd)
  have hbig : 421 < p := by omega
  obtain ⟨k, hk⟩ := hd
  have hkpos : 0 < k := by clear * - hk; omega
  have hlim : k < 6782 := by clear * - hk hfar; omega
  obtain ⟨hi0, hi, hj, ha, hb, _, _, hkEven, hn421, hform⟩ := complete_core_cofactor_form
    hP hzP E hm4 hm he h127 h421 h3391 h8191 h13567 hp hbig
    (by norm_num : Nat.Prime 421) (by decide) (by decide) hk (hlim.trans (by decide))
  have hn3391 : ¬ 3391 ∣ k := fun h => (Nat.not_le.mpr hlim)
    (twice_prime_le_of_dvd (by norm_num) (by decide) hkpos hkEven h)
  simp only [Nat.factorization_eq_zero_of_not_dvd hn421, Nat.factorization_eq_zero_of_not_dvd hn3391,
    pow_zero, mul_one] at hform
  have hpEq : p = 421 * (2 ^ k.factorization 2 * 53 ^ k.factorization 53 *
      13 ^ k.factorization 13 * 127 ^ k.factorization 127) - 1 := by
    rw [← hform, ← hk, Nat.add_sub_cancel]
  have hpr := (hP p hp).1
  rw [hform] at hlim
  rw [hpEq] at hpr hlo ⊢
  exact supplier_table_421 hi0 hi hj ha hb hlim hlo hpr

/-- With 3 dividing the half valuation, the source of 127 is 430783 or at least 1500123. -/
theorem supplier_127_cases_with_13567_16381_and_three {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ r ∈ P, r)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 3 ≤ e) (h3 : 3 ∣ m / 2)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h8191 : 8191 ∈ P)
    (h13567 : 13567 ∈ P) (h16381 : 16381 ∈ P) (hp : p ∈ P) (hd : 127 ∣ p + 1) :
    p = 430783 ∨ 1500123 ≤ p := by
  by_cases hfar : 1500123 ≤ p
  · exact Or.inr hfar
  left
  have hn3301 : 3301 ∉ P := fun h =>
    Required3301Or3391.not_both_3301_and_3391 hP hzP E hm4 hm he h127 h421 h h3391
  have hlo := (supplier_127_eq_or_large_fast hP hzP E hm4 hm he h127 h421 hp hd).resolve_left
    (fun h => hn3301 (h ▸ hp))
  have hbig : 421 < p := by omega
  obtain ⟨k, hk⟩ := hd
  have hlim : k < 11812 := by clear * - hk hfar; omega
  obtain ⟨hi0, hi, hj, _, _, hc, _, _, hn127, hform⟩ := complete_core_cofactor_form
    hP hzP E hm4 hm he h127 h421 h3391 h8191 h13567 hp hbig
    (by norm_num : Nat.Prime 127) (by decide) (by decide) hk (hlim.trans (by decide))
  have hn13 : ¬ 13 ∣ k := fun h =>
    three_not_dvd_half_of_supplier_13 hP E hm4 hp (hk.symm ▸ h.mul_left 127) h3
  have hn27127 := (forbidden_extensions hP hzP E hm4 hm he h127 h421 h3391 h8191 h13567 h16381).1
  have hn3391 : ¬ 3391 ∣ k := by
    intro h
    have hp3391 := (supplier_3391_eq_or_ge_1736191 hP hzP E hm4 hm he h127 h421 h3391 h8191
      hp (hk.symm ▸ h.mul_left 127)).resolve_left (fun h => hn27127 (h ▸ hp))
    exact hfar ((by decide : 1500123 ≤ 1736191).trans hp3391)
  simp only [Nat.factorization_eq_zero_of_not_dvd hn13, Nat.factorization_eq_zero_of_not_dvd hn127,
    Nat.factorization_eq_zero_of_not_dvd hn3391, pow_zero, mul_one] at hform
  have hpEq : p = 127 * (2 ^ k.factorization 2 * 53 ^ k.factorization 53 * 421 ^ k.factorization 421) - 1 := by
    rw [← hform, ← hk, Nat.add_sub_cancel]
  have hpr := (hP p hp).1
  rw [hform] at hlim
  rw [hpEq] at hpr hlo ⊢
  exact supplier_table_127 hi0 hi hj hc hlim hlo hpr

/-- The two low sources of 13567 supply 13 and are excluded if 3 divides the half valuation. -/
theorem supplier_13567_ge_46019263_with_three {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ r ∈ P, r)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 3 ≤ e) (h3 : 3 ∣ m / 2)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h8191 : 8191 ∈ P) (h13567 : 13567 ∈ P)
    (hp : p ∈ P) (hd : 13567 ∣ p + 1) : 46019263 ≤ p := by
  rcases supplier_13567_cases_with_8191 hP hzP E hm4 hm he h127 h421 h3391 h8191 h13567 hp hd
    with rfl | rfl | hfar
  · exact (three_not_dvd_half_of_supplier_13 hP E hm4 hp (by decide) h3).elim
  · exact (three_not_dvd_half_of_supplier_13 hP E hm4 hp (by decide) h3).elim
  · exact hfar

/-- The prime 13567 has a unique simple source in the complete 8191 core. -/
theorem simple_supplier_of_13567_with_8191 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ r ∈ P, r)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 3 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h8191 : 8191 ∈ P) (h13567 : 13567 ∈ P) :
    ∃! p, p ∈ P ∧ 13567 ∣ p + 1 ∧ (p = 352741 ∨ p = 44798233 ∨ 46019263 ≤ p) := by
  have hTwo := no_geometric_divisor_of_odd_period (q := 13567) (a := 2)
    (k := m) (t := 6783) (by decide) (by decide) (by decide +kernel)
  have hOther := no_geometric_divisor_of_odd_period (q := 13567) (a := 53)
    (k := e) (t := 6783) (by decide) (by decide) (by decide +kernel)
  obtain ⟨p, ⟨hp, hd⟩, hu⟩ := supply_of_balance hP E h13567 (by decide) hTwo hOther
  exact ⟨p, ⟨hp, hd, supplier_13567_cases_with_8191 hP hzP E hm4 hm he
    h127 h421 h3391 h8191 h13567 hp hd⟩, fun r hr => hu r ⟨hr.1, hr.2.1⟩⟩

private theorem no_421_from_two {m : ℕ}
    (hm4 : m % 4 = 2) (hm20 : m % 20 ≠ 10) : ¬ 421 ∣ 2 ^ m + 1 := by
  intro hd
  let primeFive : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hmod := (ZMod.natCast_eq_zero_iff ((2 : ℕ) ^ m + 1) 421).mpr hd
  push_cast at hmod
  have hneg : (2 : ZMod 421) ^ m = -1 := eq_neg_of_add_eq_zero_left hmod
  have hperiod : ((2 : ZMod 421) ^ 84) ^ 5 = 1 := by
    rw [← pow_mul]
    have hnum := (ZMod.natCast_eq_natCast_iff' ((2 : ℕ) ^ 420) 1 421).mpr (by decide +kernel)
    simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using hnum
  have hnontriv : (2 : ZMod 421) ^ 84 ≠ 1 := by
    intro h
    exact (by decide +kernel : (2 : ℕ) ^ 84 % 421 ≠ 1 % 421)
      ((ZMod.natCast_eq_natCast_iff' ((2 : ℕ) ^ 84) 1 421).mp
        (by simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using h))
  have ho : orderOf ((2 : ZMod 421) ^ 84) = 5 := orderOf_eq_prime hperiod hnontriv
  have hpow : ((2 : ZMod 421) ^ 84) ^ m = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, hneg, (by decide : Even (84 : ℕ)).neg_pow, one_pow]
  have hm5 : 5 ∣ m := ho ▸ orderOf_dvd_iff_pow_eq_one.mpr hpow
  exact hm20 (by omega)

/-- Under the modulo 20 exclusion and 4 dividing e, 421 has a unique simple source. -/
theorem simple_supplier_of_421_with_13567_16381 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ r ∈ P, r)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 3 ≤ e)
    (hm20 : m % 20 ≠ 10) (he4 : e % 4 = 0)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h8191 : 8191 ∈ P)
    (h13567 : 13567 ∈ P) (h16381 : 16381 ∈ P) :
    ∃! p, p ∈ P ∧ 421 ∣ p + 1 ∧ (p = 862207 ∨ 2855221 ≤ p) := by
  have hOther := no_geometric_divisor_of_odd_period (q := 421) (a := 53 ^ 4)
    (k := e / 4) (t := 105) (by decide) (by decide) (by decide +kernel)
  have heq : 4 * (e / 4) = e := by omega
  rw [← pow_mul, heq] at hOther
  obtain ⟨p, ⟨hp, hd⟩, hu⟩ := supply_of_balance hP E h421 (by decide)
    (no_421_from_two hm4 hm20) hOther
  exact ⟨p, ⟨hp, hd, supplier_421_cases_with_13567_16381 hP hzP E hm4 hm he
    h127 h421 h3391 h8191 h13567 h16381 hp hd⟩, fun r hr => hu r ⟨hr.1, hr.2.1⟩⟩

/-- The presence of 131071 excludes the small source of 421. -/
theorem supplier_421_ge_2855221_with_13567_16381_131071 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ r ∈ P, r)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 3 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h8191 : 8191 ∈ P)
    (h13567 : 13567 ∈ P) (h16381 : 16381 ∈ P) (h131071 : 131071 ∈ P)
    (hp : p ∈ P) (hd : 421 ∣ p + 1) : 2855221 ≤ p := by
  have hcut := (cutoffs_8191 hP hzP E hm4 hm he h127 h421 h3391 h8191).2.2.2.2
    h13567 h16381 h131071
  exact (supplier_421_cases_with_13567_16381 hP hzP E hm4 hm he h127 h421 h3391
    h8191 h13567 h16381 hp hd).resolve_left (fun heq =>
      (by decide : ¬ 929770 ≤ 862207) (hcut 862207 (heq ▸ hp) (by decide)))

end OMA.Erdos1052Z53With421.Branch8191
