import Erdos1052H2FrontierCutoffs

/-!
# The small-prime alternatives for the H2 case z = 53

The possible simple suppliers of 13 and 127 are constrained by the
cofactors they may contain. The product bound then forces exactly one of
3301 and 3391 among the simple factors.
-/

namespace OMA.Erdos1052Z53With421

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)

set_option maxHeartbeats 1000000 in
/-- The odd factors of a small supplier's multiplier can only be the
repeated prime, the other member of the pair {13,127}, and 421. -/
private theorem small_supplier_form {m e p c d k : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ r ∈ P, r)
    (hm : m % 4 = 2) (ha : 22 ≤ m) (he : 3 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (hp : p ∈ P)
    (hcd : (c = 13 ∧ d = 127) ∨ (c = 127 ∧ d = 13))
    (hk : p + 1 = c * k) (hlim : k < 3568) :
    ∃ i j a b : ℕ, 1 ≤ i ∧ i ≤ 11 ∧ j ≤ 2 ∧ a ≤ 1 ∧ b ≤ 1 ∧
      k = 2 ^ i * 53 ^ j * d ^ a * 421 ^ b := by
  classical
  have hk0 : k ≠ 0 := by
    intro h
    simp [h] at hk
  have hkPos : 0 < k := Nat.pos_of_ne_zero hk0
  have hpOdd := (hP p hp).1.odd_of_ne_two (hP p hp).2
  have h2 : 2 ∣ k := by
    obtain ⟨l, hl⟩ := hpOdd
    rcases hcd with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
  have hcPr : c.Prime := by
    rcases hcd with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> norm_num
  have hdPr : d.Prime := by
    rcases hcd with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> norm_num
  have hz : Nat.Prime 53 := by norm_num
  obtain ⟨_, _, h5no, h3src⟩ := setup5 hP hz (by decide) E hm
  have hK : ∀ r : ℕ, r.Prime → r ∣ 53 ^ e → r ∈ ({53} : Finset ℕ) :=
    fun r hr hrd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hr hz).mp (hr.dvd_of_dvd_pow hrd))
  obtain ⟨F1, _, F3, _, _, F6, _, _⟩ := facts hP hK E
  have h13 := OMA.Erdos1052H2Frontier.thirteen_mem_of_large_balance
    (Or.inr (Or.inr rfl)) hP hzP E hm ha he
  let S : Finset ℕ := {2, 53, d, 421}
  have hpFS : k.primeFactors ⊆ S := by
    intro r hr
    obtain ⟨hrPr, hrk, _⟩ := Nat.mem_primeFactors.mp hr
    by_cases hrS : r ∈ S
    · exact hrS
    exfalso
    have hr2 : r ≠ 2 := fun h => hrS (by simp [S, h])
    have hr53 : r ≠ 53 := fun h => hrS (by simp [S, h])
    have hrd : r ≠ d := fun h => hrS (by simp [S, h])
    have hr421 : r ≠ 421 := fun h => hrS (by simp [S, h])
    have hrOdd := hrPr.odd_of_ne_two hr2
    have h2r := Nat.le_of_dvd hkPos (hrOdd.coprime_two_left.mul_dvd_of_dvd_of_dvd h2 hrk)
    have hrSmall : r < 1784 := by omega
    have hrD : r ∣ p + 1 := hk.symm ▸ hrk.mul_left c
    by_cases hr3 : r = 3
    · have hp5 := h3src p hp (by simpa only [hr3] using hrD)
      rcases hcd with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
    by_cases hr5 : r = 5
    · exact h5no p hp (by simpa only [hr5] using hrD)
    by_cases hr7 : r = 7
    · have hp13 := F3 7 (by decide) (by decide) (by decide) p hp 13 h13
        (by simpa only [hr7] using hrD) (by decide)
      rcases hcd with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
    by_cases hr211 : r = 211
    · have hp421 := F3 211 (by norm_num) (by decide) (by decide) p hp 421 h421
        (by simpa only [hr211] using hrD) (by decide)
      rcases hcd with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
    by_cases hrc : r = c
    · have hcc : c * c ∣ p + 1 := hk.symm ▸ Nat.mul_dvd_mul_left c (hrc ▸ hrk)
      have hc2 : c ≠ 2 := by omega
      have hc53 : c ∉ ({53} : Finset ℕ) := Finset.notMem_singleton.mpr (by omega)
      exact F6 c hcPr hc2 hc53 p hp hcc
    have hr13 : r ≠ 13 := by omega
    have hr127 : r ≠ 127 := by omega
    have hrNot : r ∉ requiredSimplePrimes := by
      simp [requiredSimplePrimes, hr3, hr5, hr7, hr13, hr127, hr211, hr421]
    have hrMem := F1 r hrPr hr2 (Finset.notMem_singleton.mpr hr53) p hp hrD
    exact (not_le_of_gt hrSmall) ((additional_simple_prime_bounds hP hzP E hm ha he h127 h421).1 r hrMem hrNot)
  have hd2 : d ≠ 2 := by omega
  have hd53 : d ∉ ({53} : Finset ℕ) := Finset.notMem_singleton.mpr (by omega)
  have hfacOne (r : ℕ) (hr : r.Prime) (hr2 : r ≠ 2) (hr53 : r ∉ ({53} : Finset ℕ)) :
      k.factorization r ≤ 1 := by
    by_contra! hbad
    have hpow := (hr.pow_dvd_iff_le_factorization hk0).mpr (show 2 ≤ k.factorization r by omega)
    have hrpow : r * r ∣ k := by simpa only [pow_two] using hpow
    exact F6 r hr hr2 hr53 p hp (hk.symm ▸ hrpow.mul_left c)
  have hi : k.factorization 2 ≤ 11 := by
    by_contra! hbad
    have hpow := (Nat.prime_two.pow_dvd_iff_le_factorization hk0).mpr (show 12 ≤ k.factorization 2 by omega)
    exact (Nat.not_le.mpr hlim) ((by decide : 3568 ≤ 2 ^ 12).trans (Nat.le_of_dvd hkPos hpow))
  have hj : k.factorization 53 ≤ 2 := by
    by_contra! hbad
    have hpow := (hz.pow_dvd_iff_le_factorization hk0).mpr (show 3 ≤ k.factorization 53 by omega)
    exact (Nat.not_le.mpr hlim) ((by decide : 3568 ≤ 53 ^ 3).trans (Nat.le_of_dvd hkPos hpow))
  refine ⟨k.factorization 2, k.factorization 53, k.factorization d, k.factorization 421,
    (Nat.prime_two.dvd_iff_one_le_factorization hk0).mp h2, hi, hj, hfacOne d hdPr hd2 hd53,
    hfacOne 421 (by norm_num) (by decide) (by decide), ?_⟩
  calc
    k = ∏ r ∈ k.primeFactors, r ^ k.factorization r :=
      Nat.prod_primeFactors_pow_factorization hk0
    _ = ∏ r ∈ S, r ^ k.factorization r := by
      apply Finset.prod_subset hpFS
      intro r _ hr
      have hrf : k.factorization r = 0 := by
        apply Finsupp.notMem_support_iff.mp
        simpa only [Nat.support_factorization] using hr
      simp [hrf]
    _ = _ := by
      rcases hcd with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
        norm_num [S, Finset.prod_insert, Finset.prod_singleton, mul_assoc]

/-- A supplier of 13 below 43783 has to be the candidate 3301. -/
theorem supplier_13_eq_or_large {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ r ∈ P, r)
    (hm : m % 4 = 2) (ha : 22 ≤ m) (he : 3 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (hp : p ∈ P) (hdiv : 13 ∣ p + 1) :
    p = 3301 ∨ 43783 ≤ p := by
  by_cases hbig : 43783 ≤ p
  · exact Or.inr hbig
  left
  have hpS : p ∉ requiredSimplePrimes := by
    intro hmem
    simp only [requiredSimplePrimes, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num at hdiv
  have hmin := (additional_simple_prime_bounds hP hzP E hm ha he h127 h421).1 p hp hpS
  obtain ⟨k, hk⟩ := hdiv
  have hlim : k < 3368 := by omega
  obtain ⟨i, j, a, b, hi1, hi, hj, ha1, hb, rfl⟩ :=
    small_supplier_form hP hzP E hm ha he h127 h421 hp (Or.inl ⟨rfl, rfl⟩) hk (by omega)
  have hpEq : p = 13 * (2 ^ i * 53 ^ j * 127 ^ a * 421 ^ b) - 1 := by omega
  have hPr := (hP p hp).1
  rw [hpEq] at hPr hmin ⊢
  interval_cases i <;> interval_cases j <;> interval_cases a <;> interval_cases b
  all_goals norm_num at hlim
  all_goals norm_num at hmin
  all_goals norm_num at hPr
  all_goals norm_num

/-- A supplier of 127 below 430783 has to be the candidate 3301. -/
theorem supplier_127_eq_or_large_fast {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ r ∈ P, r)
    (hm : m % 4 = 2) (ha : 22 ≤ m) (he : 3 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (hp : p ∈ P) (hdiv : 127 ∣ p + 1) :
    p = 3301 ∨ 430783 ≤ p := by
  by_cases hbig : 430783 ≤ p
  · exact Or.inr hbig
  left
  obtain ⟨k, hk⟩ := hdiv
  have hlim : k < 3392 := by omega
  obtain ⟨i, j, a, b, hi1, hi, hj, ha1, hb, rfl⟩ :=
    small_supplier_form hP hzP E hm ha he h127 h421 hp (Or.inr ⟨rfl, rfl⟩) hk (by omega)
  have hpEq : p = 127 * (2 ^ i * 53 ^ j * 13 ^ a * 421 ^ b) - 1 := by omega
  have hPr := (hP p hp).1
  rw [hpEq] at hPr ⊢
  interval_cases i <;> interval_cases j <;> interval_cases a <;> interval_cases b
  all_goals norm_num at hlim
  all_goals norm_num at hPr
  all_goals norm_num

end OMA.Erdos1052Z53With421

namespace OMA.Erdos1052Z53With421

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts master_gen two_pow_of_no_odd_prime one_add_le_B
    two_pow_mul_pow_of_odd_primes_eq zleaf_bound fiber_bound B_nonneg)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1
  (setup5 far_step table_close kk_le)
open OMA.Erdos1052H2Bounds (mersenne_bound_sharp)

namespace Required3301Or3391

private def b13 : ℚ := (14 / 13) * (43784 / 43782)
private def b7 : ℚ := (8 / 7) * b13
private def b127 : ℚ := (128 / 127) * (430784 / 430782)
private def b421 : ℚ := (422 / 421) * (43784 / 43782)
private def b211 : ℚ := (212 / 211) * b421
private def b13567 : ℚ := 13568 / 13566
private def leafTail : ℚ := (148877 / 148874) * ((719104 / 719102) * (217088 / 217086))

private def weight (p : ℕ) : ℚ :=
  if p = 3 then 8 / 5 else if p = 5 then 6 / 5 else if p = 7 then b7 else
    if p = 13 then b13 else if p = 31 then 1 else if p = 127 then b127 else
    if p = 421 then b421 else if p = 211 then b211 else
    ((p : ℚ) + 1) / ((p : ℚ) - 1)

private theorem weight_bounds {p : ℕ} (hp : 2 ≤ p) (h31 : p ≠ 31) :
    1 + 1 / (p : ℚ) ≤ weight p ∧ weight p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  by_cases h3 : p = 3
  · subst p; norm_num [weight]
  by_cases h5 : p = 5
  · subst p; norm_num [weight]
  by_cases h7 : p = 7
  · subst p; norm_num [weight, b7, b13]
  by_cases h13 : p = 13
  · subst p; norm_num [weight, b13]
  by_cases h127 : p = 127
  · subst p; norm_num [weight, b127]
  by_cases h421 : p = 421
  · subst p; norm_num [weight, b421]
  by_cases h211 : p = 211
  · subst p; norm_num [weight, b211, b421]
  simp only [weight, if_neg h3, if_neg h5, if_neg h7, if_neg h13, if_neg h31,
    if_neg h127, if_neg h421, if_neg h211]
  exact ⟨one_add_le_B hp, le_rfl⟩

/-- Bound the leaves after removing the specified primes from the first two fibers. -/
private theorem zleaves_except_set {z s s2 : ℕ} {excluded : Finset ℕ} (hz : z.Prime) (hz5 : 5 ≤ z)
    (hs : ∀ k : ℕ, 1 ≤ k → k ≤ s → (2 ^ k * z - 1).Prime → 2 ^ k * z - 1 ∈ excluded)
    (hs2 : ∀ k : ℕ, 1 ≤ k → k ≤ s2 → (2 ^ k * z ^ 2 - 1).Prime → 2 ^ k * z ^ 2 - 1 ∈ excluded) {L : Finset ℕ}
    (hLp : ∀ x ∈ L, x.Prime ∧ x ≠ 2)
    (hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = z) :
    ∏ x ∈ (L.filter (fun x => z ∣ x + 1)).filter (fun x => x ∉ excluded),
        (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      ((z : ℚ) ^ 3 / ((z : ℚ) ^ 3 - 3)) *
        ((((2 ^ s2 * z ^ 2 : ℕ) : ℚ) / (((2 ^ s2 * z ^ 2 : ℕ) : ℚ) - 2)) *
          (((2 ^ s * z : ℕ) : ℚ) / (((2 ^ s * z : ℕ) : ℚ) - 2))) := by
  classical
  have hzpow : ∀ k : ℕ, ¬ z ∣ 2 ^ k := fun k h => by
    have := (Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp (hz.dvd_of_dvd_pow h)
    omega
  have hform : ∀ x ∈ L.filter (fun x => z ∣ x + 1),
      ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ x + 1 = 2 ^ k * z ^ j := by
    intro x hx
    obtain ⟨hxL, hxz⟩ := Finset.mem_filter.mp hx
    obtain ⟨k, j, hkj⟩ := two_pow_mul_pow_of_odd_primes_eq (M := x + 1) (z := z) (by omega)
      (hleaf x hxL)
    refine ⟨k, j, ?_, ?_, hkj⟩
    · by_contra hk
      have hk0 : k = 0 := by omega
      subst hk0
      have hodd : Odd x := (hLp x hxL).1.odd_of_ne_two (hLp x hxL).2
      have hzo : Odd (z ^ j) := Odd.pow (hz.odd_of_ne_two (by omega))
      rw [pow_zero, one_mul] at hkj
      rw [← hkj] at hzo
      rcases hodd with ⟨u, hu⟩
      rcases hzo with ⟨v, hv⟩
      omega
    · by_contra hj
      have hj0 : j = 0 := by omega
      subst hj0
      rw [pow_zero, mul_one] at hkj
      rw [hkj] at hxz
      exact hzpow k hxz
  have hB0 : ∀ x ∈ L, (0 : ℚ) ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := fun x hx =>
    B_nonneg (hLp x hx).1.one_lt.le
  have hu2 : 3 ≤ 2 ^ s2 * z ^ 2 :=
    le_trans (le_trans (by omega : 3 ≤ z) (Nat.le_self_pow (by norm_num) z))
      (Nat.le_mul_of_pos_left (z ^ 2) (pow_pos (by norm_num) s2))
  have key : ∀ T : Finset ℕ,
      (∀ x ∈ T, x ∈ L ∧ x ∉ excluded ∧ ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ x + 1 = 2 ^ k * z ^ j) →
      ∏ x ∈ T, (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
        ((z : ℚ) ^ 3 / ((z : ℚ) ^ 3 - 3)) *
          ((((2 ^ s2 * z ^ 2 : ℕ) : ℚ) / (((2 ^ s2 * z ^ 2 : ℕ) : ℚ) - 2)) *
            (((2 ^ s * z : ℕ) : ℚ) / (((2 ^ s * z : ℕ) : ℚ) - 2))) := by
    intro T hT
    have hA : ∏ x ∈ T.filter (fun x => z ^ 3 ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
        (z : ℚ) ^ 3 / ((z : ℚ) ^ 3 - 3) :=
      zleaf_bound (z := z) (by omega) 3 (by norm_num) _ (fun x hx => by
        obtain ⟨hx1, hzz⟩ := Finset.mem_filter.mp hx
        obtain ⟨-, -, k, j, hk, hj, hkj⟩ := hT x hx1
        refine ⟨k, j, hk, ?_, hkj⟩
        by_contra hj3
        have hj2 : j ≤ 2 := by omega
        have h3 : z ^ 3 = z ^ j * z ^ (3 - j) := by
          rw [← pow_add]
          congr 1
          omega
        rw [hkj, h3, mul_comm (2 ^ k)] at hzz
        have hd : z ^ (3 - j) ∣ 2 ^ k := Nat.dvd_of_mul_dvd_mul_left (pow_pos hz.pos j) hzz
        exact hzpow k (dvd_trans (dvd_pow_self z (by omega)) hd))
    have hB2 : ∏ x ∈ (T.filter (fun x => ¬ z ^ 3 ∣ x + 1)).filter (fun x => z ^ 2 ∣ x + 1),
        (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
          ((2 ^ s2 * z ^ 2 : ℕ) : ℚ) / (((2 ^ s2 * z ^ 2 : ℕ) : ℚ) - 2) :=
      fiber_bound (u := 2 ^ s2 * z ^ 2) hu2 _ (fun x hx => by
        obtain ⟨hx1, hz2⟩ := Finset.mem_filter.mp hx
        obtain ⟨hx2, hz3⟩ := Finset.mem_filter.mp hx1
        obtain ⟨hxL, hxex, k, j, hk, hj, hkj⟩ := hT x hx2
        have h1 : 2 ≤ j := by
          by_contra hlt
          have hj1 : j = 1 := by omega
          subst hj1
          rw [hkj, pow_one, pow_two] at hz2
          exact hzpow k (Nat.dvd_of_mul_dvd_mul_right hz.pos hz2)
        have h2 : j ≤ 2 := by
          by_contra hgt
          apply hz3
          rw [hkj]
          exact Dvd.dvd.mul_left (pow_dvd_pow z (by omega)) _
        have hj2 : j = 2 := by omega
        rw [hj2] at hkj
        have hks : s2 < k := by
          by_contra hle
          have hx' : x = 2 ^ k * z ^ 2 - 1 := by omega
          apply hxex
          rw [hx']
          exact hs2 k hk (by omega) (hx' ▸ (hLp x hxL).1)
        refine ⟨k - s2, by omega, ?_⟩
        rw [hkj, ← mul_assoc, ← pow_add]
        congr 2
        omega)
    have hB1 : ∏ x ∈ (T.filter (fun x => ¬ z ^ 3 ∣ x + 1)).filter (fun x => ¬ z ^ 2 ∣ x + 1),
        (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
          ((2 ^ s * z : ℕ) : ℚ) / (((2 ^ s * z : ℕ) : ℚ) - 2) :=
      fiber_bound (u := 2 ^ s * z)
        (le_trans (by omega : 3 ≤ z) (Nat.le_mul_of_pos_left z (pow_pos (by norm_num) s))) _
        (fun x hx => by
          obtain ⟨hx1, hzz⟩ := Finset.mem_filter.mp hx
          obtain ⟨hx2, -⟩ := Finset.mem_filter.mp hx1
          obtain ⟨hxL, hxex, k, j, hk, hj, hkj⟩ := hT x hx2
          have hj1 : j = 1 := by
            by_contra hne
            apply hzz
            rw [hkj]
            exact Dvd.dvd.mul_left (pow_dvd_pow z (by omega)) _
          rw [hj1, pow_one] at hkj
          have hks : s < k := by
            by_contra hle
            have hx' : x = 2 ^ k * z - 1 := by omega
            apply hxex
            rw [hx']
            exact hs k hk (by omega) (hx' ▸ (hLp x hxL).1)
          refine ⟨k - s, by omega, ?_⟩
          rw [hkj, ← mul_assoc, ← pow_add]
          congr 2
          omega)
    have hn : ∀ S : Finset ℕ, S ⊆ T → (0 : ℚ) ≤ ∏ x ∈ S, (((x : ℚ) + 1) / ((x : ℚ) - 1)) :=
      fun S hS => Finset.prod_nonneg fun x hx => hB0 x (hT x (hS hx)).1
    have h125 : (125 : ℚ) ≤ (z : ℚ) ^ 3 := by
      have h' : 125 ≤ z ^ 3 := le_trans (by norm_num) (Nat.pow_le_pow_left hz5 3)
      exact_mod_cast h'
    have hu2q : (3 : ℚ) ≤ ((2 ^ s2 * z ^ 2 : ℕ) : ℚ) := by exact_mod_cast hu2
    rw [← Finset.prod_filter_mul_prod_filter_not T (fun x => z ^ 3 ∣ x + 1),
      ← Finset.prod_filter_mul_prod_filter_not (T.filter (fun x => ¬ z ^ 3 ∣ x + 1))
        (fun x => z ^ 2 ∣ x + 1)]
    refine mul_le_mul hA (mul_le_mul hB2 hB1 ?_ ?_) ?_ ?_
    · exact hn _ (fun x hx => (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1)
    · exact div_nonneg (by positivity) (by linarith)
    · exact mul_nonneg
        (hn _ (fun x hx => (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1))
        (hn _ (fun x hx => (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1))
    · exact div_nonneg (by positivity) (by linarith)
  exact key _ (fun x hx =>
    ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1, (Finset.mem_filter.mp hx).2,
      hform x (Finset.mem_filter.mp hx).1⟩)

private theorem leaves53 {L : Finset ℕ}
    (hL : ∀ x ∈ L, x.Prime ∧ x ≠ 2)
    (hf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 53)
    (hn3391 : 3391 ∉ L)
    (hβ : ∀ x ∈ L, 1 ≤ weight x ∧ weight x ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1)) :
    ∏ x ∈ L.filter (fun x => 53 ∣ x + 1), weight x ≤
      (b211 * b13567) * leafTail := by
  classical
  let Q := L.filter (fun x => 53 ∣ x + 1)
  let T : Finset ℕ := {211, 3391, 13567}
  let U : Finset ℕ := {211, 13567}
  let R := Q.filter (fun x => x ∉ T)
  have hfirst : ∀ k : ℕ, 1 ≤ k → k ≤ 12 → (2 ^ k * 53 - 1).Prime → 2 ^ k * 53 - 1 ∈ T := by
    intro k hk hk12 hp
    interval_cases k <;> first | decide | norm_num at hp
  have hsecond : ∀ k : ℕ, 1 ≤ k → k ≤ 8 → (2 ^ k * 53 ^ 2 - 1).Prime → 2 ^ k * 53 ^ 2 - 1 ∈ T := by
    intro k hk hk8 hp
    interval_cases k <;> norm_num at hp
  have htail : ∏ x ∈ R, (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ leafTail := by
    have h := zleaves_except_set (z := 53) (s := 12) (s2 := 8) (excluded := T) (by norm_num)
      (by decide) hfirst hsecond hL hf
    norm_num [leafTail] at h ⊢
    exact h
  have hQ : Q ⊆ U ∪ R := by
    intro x hx
    by_cases ht : x ∈ T
    · apply Finset.mem_union_left
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with h | h | h
      · simp [U, h]
      · exact (hn3391 (h ▸ (Finset.mem_filter.mp hx).1)).elim
      · simp [U, h]
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, ht⟩)
  have hR {x : ℕ} (hx : x ∈ R) : x ∈ L :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
  have h211 : 1 ≤ weight 211 := by
    norm_num [weight, b211, b421]
  have hT : ∀ x ∈ U, 1 ≤ weight x := by
    intro x hx
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact h211
    · norm_num [weight, b13567]
  have hQheight : ∏ x ∈ Q, weight x ≤ (∏ x ∈ U, weight x) * ∏ x ∈ R, weight x := by
    have hUT : U ⊆ T := by decide
    have hD : Disjoint U R := Finset.disjoint_left.mpr (fun x hx hr => (Finset.mem_filter.mp hr).2 (hUT hx))
    rw [← Finset.prod_union hD]
    exact Finset.prod_le_prod_of_subset_of_one_le hQ
      (fun x hx => zero_le_one.trans (hβ x (Finset.mem_filter.mp hx).1).1)
      (fun x hx _ => (Finset.mem_union.mp hx).elim (hT x) (fun hr => (hβ x (hR hr)).1))
  have htW : ∏ x ∈ U, weight x = b211 * b13567 := by
    dsimp only [U]
    rw [Finset.prod_insert (by decide), Finset.prod_singleton]
    norm_num [weight, b13567]
  have hnonneg : 0 ≤ b211 * b13567 := by
    norm_num [b211, b421, b13567]
  rw [htW] at hQheight
  refine hQheight.trans (mul_le_mul_of_nonneg_left ?_ hnonneg)
  exact (Finset.prod_le_prod (fun x hx => zero_le_one.trans (hβ x (hR hx)).1)
    (fun x hx => (hβ x (hR hx)).2)).trans htail

/-- In the large 2-exponent case with repeated prime 53, at least one of
3301 and 3391 must occur. -/
theorem mem_3301_or_3391 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 3 ≤ e)
    (h127P : 127 ∈ P) (h421P : 421 ∈ P) :
    3301 ∈ P ∨ 3391 ∈ P := by
  classical
  by_contra! hno
  obtain ⟨hn3301, hn3391⟩ := hno
  have hz : Nat.Prime 53 := by norm_num
  obtain ⟨_, _, h5no, h3src⟩ := setup5 hP hz (by decide) E hm4
  have hK : ∀ c : ℕ, c.Prime → c ∣ 53 ^ e → c ∈ ({53} : Finset ℕ) := fun c hc hd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨_, _, F3, _, _, _, _, _⟩ := facts hP hK E
  have h13P := OMA.Erdos1052H2Frontier.thirteen_mem_of_large_balance
    (Or.inr (Or.inr rfl)) hP hzP E hm4 hm he
  have hn31 : 31 ∉ P := fun h =>
    (by decide : ¬ 1784 ≤ (31 : ℕ))
      ((additional_simple_prime_bounds hP hzP E hm4 hm he h127P h421P).1 31 h (by decide))
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ weight p ∧
      weight p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) :=
    fun p hp => weight_bounds (hP p hp).1.two_le (fun heq => hn31 (heq ▸ hp))
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({53} : Finset ℕ) → q ∣ p + 1 → c ≤ q) →
      weight c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) →
      (1 + 1 / (c : ℚ)) * weight p ≤ weight c := by
    intro p hp c hc hd _ hne
    have hwp := (hBd p hp).2
    by_cases h3 : c = 3
    · subst c
      rw [h3src p hp hd]
      norm_num [weight]
    by_cases h5 : c = 5
    · subst c
      exact (h5no p hp hd).elim
    by_cases h7 : c = 7
    · subst c
      have heq := F3 7 (by decide) (by decide) (by decide) p hp 13 h13P hd (by decide)
      rw [heq]
      norm_num [weight, b7, b13]
    by_cases h13 : c = 13
    · subst c
      rcases supplier_13_eq_or_large hP hzP E hm4 hm he h127P h421P hp hd with rfl | hfar
      · exact (hn3301 hp).elim
      · exact far_step (c := 13) (N := 43783) (by decide) hfar hwp (by norm_num [weight, b13])
    by_cases h127 : c = 127
    · subst c
      rcases supplier_127_eq_or_large_fast hP hzP E hm4 hm he h127P h421P hp hd with rfl | hfar
      · exact (hn3301 hp).elim
      · exact far_step (c := 127) (N := 430783) (by decide) hfar hwp (by norm_num [weight, b127])
    by_cases h211 : c = 211
    · subst c
      have heq := F3 211 (by norm_num) (by decide) (by decide) p hp 421 h421P hd (by decide)
      rw [heq]
      norm_num [weight, b211, b421]
    by_cases h421 : c = 421
    · subst c
      have hfar : 43783 ≤ p := by
        rcases supplier_421_eq_or_large hP hzP E hm4 hm he h127P h421P hp hd with rfl | hfar <;> omega
      exact far_step (c := 421) (N := 43783) (by decide) hfar hwp (by norm_num [weight, b421])
    have h31 : c ≠ 31 := fun heq => hn31 (heq ▸ hc)
    exact (hne (by simp [weight, h3, h5, h7, h13, h31, h127, h211, h421])).elim
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen hP hK (by positivity) E weight hBd h4
  have hL := fun x hx => hP x (hLP hx)
  have hf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 53 :=
    fun x hx c hc h2 hd => Finset.mem_singleton.mp (hLleaf x hx c hc h2 hd)
  have hβ : ∀ x ∈ L, 1 ≤ weight x ∧
      weight x ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := by
    intro x hx
    obtain ⟨h1,h2⟩ := hBd x (hLP hx)
    refine ⟨?_, h2⟩
    have hp : (0 : ℚ) ≤ 1 / (x : ℚ) := by positivity
    linarith
  let C := (weight 3 * weight 7 * weight 31 * weight 127) * ((8192 / 8190) * (32768 / 32767))
  let D := (b211 * b13567) * leafTail
  have h7one : 1 ≤ weight 7 := by
    norm_num [weight, b7, b13]
  have hM : ∏ x ∈ L.filter (fun x => ¬ 53 ∣ x + 1), weight x ≤ C := by
    apply mersenne_bound_sharp
    · intro x hx
      exact (hL x (Finset.mem_filter.mp hx).1).1
    · intro x hx
      obtain ⟨hLx, hnx⟩ := Finset.mem_filter.mp hx
      exact two_pow_of_no_odd_prime (fun c hc h2 hd => hnx (hf x hLx c hc h2 hd ▸ hd))
    · intro x hx
      obtain ⟨h1,h2⟩ := hβ x (Finset.mem_filter.mp hx).1
      exact ⟨zero_lt_one.trans_le h1, h2⟩
    · exact ⟨by norm_num [weight], h7one, by norm_num [weight], by norm_num [weight, b127]⟩
  have hZ : ∏ x ∈ L.filter (fun x => 53 ∣ x + 1), weight x ≤ D := leaves53 hL hf (fun hx => hn3391 (hLP hx)) hβ
  have hC0 : 0 ≤ C := by
    norm_num [C, weight, b7, b13, b127]
  have hD0 : 0 ≤ D := by
    norm_num [D, b211, b421, b13567, leafTail]
  have hX : ∏ x ∈ L, weight x ≤ C * D := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 53 ∣ x + 1), mul_comm]
    exact mul_le_mul hM hZ (Finset.prod_nonneg fun x hx =>
      zero_le_one.trans (hβ x (Finset.mem_filter.mp hx).1).1) hC0
  have hnum : (1 + 1 / (2 : ℚ) ^ 22) * (((1 + 53 ^ 3 : ℕ) : ℚ) / ((53 ^ 3 : ℕ) : ℚ)) *
      (C * D) < 2 := by
    norm_num [C, D, weight, b7, b13, b127, b211, b421, b13567, leafTail]
  apply table_close hm ?_ (by positivity) (kk_le (by decide : 1 ≤ (53 : ℕ)) (le_refl 53) he)
    hC0 hD0 (le_refl D) hnum
  exact hmain.trans (mul_le_mul_of_nonneg_left hX (by positivity))

/-- The two remaining small-prime alternatives cannot occur together. -/
theorem not_both_3301_and_3391 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 3 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3301 : 3301 ∈ P) (h3391 : 3391 ∈ P) : False := by
  have hcut := (additional_simple_prime_bounds hP hzP E hm4 hm he h127 h421).2.1
  exact (by decide : ¬ 3766 ≤ (3301 : ℕ)) (hcut h3391 3301 h3301 (by decide))

end Required3301Or3391
end OMA.Erdos1052Z53With421

namespace OMA.Erdos1052Z53With421.Required3301Or3391

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

/-- Exactly one of 3301 and 3391 divides a large H2 solution
with repeated odd prime 53. -/
theorem one_divides_large_h2 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53)
    (he : n.factorization 53 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) :
    (3301 ∣ n ∧ ¬ 3391 ∣ n) ∨ (3391 ∣ n ∧ ¬ 3301 ∣ n) := by
  have hz : Nat.Prime 53 := by norm_num
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  have hzpf := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({53} : Finset ℕ))
  have hzP : 53 ∉ P := fun hmem => (Finset.mem_filter.mp hmem).2 (Finset.mem_singleton_self 53)
  have memP (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (hp53 : p ≠ 53) (hd : p ∣ n) : p ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h2, Nat.mem_primeFactors.mpr ⟨hp, hd, h.2.ne'⟩⟩,
      fun ht => hp53 (Finset.mem_singleton.mp ht)⟩
  have dvd_of_mem (p : ℕ) (hp : p ∈ P) : p ∣ n :=
    Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1)
  have h127 := (OMA.Erdos1052Z53.divisor_127_of_large_h2 h hS he h4 ha).1
  have h421 := (OMA.Erdos1052Z53With421.divisors_of_large_h2 h hS he h4 ha).1
  have h127P := memP 127 (by norm_num) (by decide) (by decide) h127
  have h421P := memP 421 (by norm_num) (by decide) (by decide) h421
  have he2 : 2 ≤ n.factorization 53 :=
    (hz.pow_dvd_iff_le_factorization h.2.ne').mp ((hS 53).mpr rfl).2.2
  have he3 : 3 ≤ n.factorization 53 := by omega
  have hnot := not_both_3301_and_3391 hP hzP E h4 (by omega) he3 h127P h421P
  rcases mem_3301_or_3391 hP hzP E h4 (by omega) he3 h127P h421P with h3301 | h3391
  · exact Or.inl ⟨dvd_of_mem 3301 h3301, fun hd => hnot h3301
      (memP 3391 (by norm_num) (by decide) (by decide) hd)⟩
  · exact Or.inr ⟨dvd_of_mem 3391 h3391, fun hd => hnot
      (memP 3301 (by norm_num) (by decide) (by decide) hd) h3391⟩

end OMA.Erdos1052Z53With421.Required3301Or3391
