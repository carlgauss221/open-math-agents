import Erdos1052H2Z41FurtherDivisors

/-!
# The two small sources in the H2 case z = 41 without 1303

The source bounds for 8191 and 8521 leave one small alternative each.
The balance forces both of these small sources.
-/

namespace OMA.Erdos1052Z41SmallSources

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts master_gen two_pow_of_no_odd_prime one_add_le_B kernel_balance_one
    two_pow_mul_pow_of_odd_primes_eq zleaf_bound fiber_bound B_nonneg)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1
  (setup5 kill_7_13_31 nx7 far_step kept_parent_form table_close kk_le)
open OMA.Erdos1052H2Bounds (mersenne_bound_sharp)

private def b16381 : ℚ := (16382 / 16381) * (2686484 / 2686482)
private def b17041 : ℚ := (17042 / 17041) * (136328 / 136326)
private def b8191 (drop16381 : Bool) : ℚ :=
  (8192 / 8191) * (if drop16381 then 262112 / 262110 else b16381)
private def b8521 (drop16381 : Bool) : ℚ :=
  (8522 / 8521) * (if drop16381 then b17041 else 1397444 / 1397442)
private def b4261 (drop16381 : Bool) : ℚ := (4262 / 4261) * b8521 drop16381
private def b2131 (drop16381 : Bool) : ℚ := (2132 / 2131) * b4261 drop16381
private def b13 (drop16381 : Bool) : ℚ := (14 / 13) * b2131 drop16381
private def b7 (drop16381 : Bool) : ℚ := (8 / 7) * b13 drop16381
private def b127 : ℚ := (128 / 127) * (83312 / 83310)
private def b163 : ℚ := (164 / 163) * (26732 / 26730)
private def b3361 : ℚ := (3362 / 3361) * (853694 / 853692)
private def b41983 : ℚ := (41984 / 41983) * (2000001 / 1999999)
private def leafTail : ℚ :=
  ((2825761 / 2825758) * (2205472 / 2205470)) * ((1721344 / 1721342) * (167936 / 167934))
private def leafCap : ℚ := (b163 * b3361 * b41983 * (53792 / 53790)) * leafTail

private def weight (drop16381 : Bool) (p : ℕ) : ℚ :=
  if p = 3 then 8 / 5 else if p = 5 then 6 / 5 else if p = 7 then b7 drop16381 else
  if p = 13 then b13 drop16381 else if p = 31 then 1 else if p = 127 then b127 else
  if p = 163 then b163 else if p = 2131 then b2131 drop16381 else if p = 4261 then b4261 drop16381 else
  if p = 3361 then b3361 else if p = 8191 then b8191 drop16381 else if p = 8521 then b8521 drop16381 else
  if p = 16381 then b16381 else if p = 17041 then b17041 else if p = 41983 then b41983 else
  ((p : ℚ) + 1) / ((p : ℚ) - 1)

private theorem weight_bounds {p : ℕ} (drop16381 : Bool) (hp : 2 ≤ p) (h31 : p ≠ 31) :
    1 + 1 / (p : ℚ) ≤ weight drop16381 p ∧ weight drop16381 p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  rcases eq_or_ne p 3 with rfl | h3
  · norm_num [weight]
  rcases eq_or_ne p 5 with rfl | h5
  · norm_num [weight]
  rcases eq_or_ne p 7 with rfl | h7
  · cases drop16381 <;> norm_num [weight, b7, b13, b2131, b4261, b8521, b17041]
  rcases eq_or_ne p 13 with rfl | h13
  · cases drop16381 <;> norm_num [weight, b13, b2131, b4261, b8521, b17041]
  rcases eq_or_ne p 127 with rfl | h127
  · norm_num [weight, b127]
  rcases eq_or_ne p 163 with rfl | h163
  · norm_num [weight, b163]
  rcases eq_or_ne p 2131 with rfl | h2131
  · cases drop16381 <;> norm_num [weight, b2131, b4261, b8521, b17041]
  rcases eq_or_ne p 4261 with rfl | h4261
  · cases drop16381 <;> norm_num [weight, b4261, b8521, b17041]
  rcases eq_or_ne p 3361 with rfl | h3361
  · norm_num [weight, b3361]
  rcases eq_or_ne p 8191 with rfl | h8191
  · cases drop16381 <;> norm_num [weight, b8191, b16381]
  rcases eq_or_ne p 8521 with rfl | h8521
  · cases drop16381 <;> norm_num [weight, b8521, b17041]
  rcases eq_or_ne p 16381 with rfl | h16381
  · norm_num [weight, b16381]
  rcases eq_or_ne p 17041 with rfl | h17041
  · norm_num [weight, b17041]
  rcases eq_or_ne p 41983 with rfl | h41983
  · norm_num [weight, b41983]
  simp only [weight, if_neg h3, if_neg h5, if_neg h7, if_neg h13, if_neg h31, if_neg h127,
    if_neg h163, if_neg h2131, if_neg h4261, if_neg h3361, if_neg h8191, if_neg h8521,
    if_neg h16381, if_neg h17041, if_neg h41983]
  exact ⟨one_add_le_B hp, le_rfl⟩

private theorem kept_parent_cases {p c N : ℕ} {near : Finset ℕ}
    (hp : p.Prime) (hodd : p % 2 = 1) (hc : c.Prime) (hc2 : c ≠ 2)
    (hd : c ∣ p + 1) (hsq : ¬ c * c ∣ p + 1)
    (hl : ∀ t : ℕ, t.Prime → t ≠ 2 → t ∉ ({41} : Finset ℕ) → t ∣ p + 1 → c ≤ t)
    (hN : N + 1 ≤ 2 * c * (c + 1))
    (hforms : ∀ i j : ℕ, (c * (2 ^ i * 41 ^ j) - 1).Prime →
      c * (2 ^ i * 41 ^ j) - 1 ∈ near ∨ N ≤ c * (2 ^ i * 41 ^ j) - 1) :
    p ∈ near ∨ N ≤ p := by
  rcases kept_parent_form (z := 41) hc hc2 hd hsq hodd hl with ⟨i, j, hij⟩ | hbig
  · have he : p = c * (2 ^ i * 41 ^ j) - 1 := by omega
    rw [he]
    exact hforms i j (he ▸ hp)
  · exact Or.inr (by omega)

private theorem parent_forms {c N i0 i1 : ℕ} {near : Finset ℕ}
    (hc : 3 ≤ c) (hcodd : c % 2 = 1)
    (hN0 : N + 1 ≤ c * 2 ^ i0) (hN1 : N + 1 ≤ c * (2 ^ i1 * 41))
    (hN2 : N + 1 ≤ c * (2 * 41 ^ 2))
    (hs0 : ∀ i : ℕ, i < i0 → (c * 2 ^ i - 1).Prime → c * 2 ^ i - 1 ∈ near)
    (hs1 : ∀ i : ℕ, i < i1 → (c * (2 ^ i * 41) - 1).Prime → c * (2 ^ i * 41) - 1 ∈ near) :
    ∀ i j : ℕ, (c * (2 ^ i * 41 ^ j) - 1).Prime →
      c * (2 ^ i * 41 ^ j) - 1 ∈ near ∨ N ≤ c * (2 ^ i * 41 ^ j) - 1 := by
  intro i j hp
  by_cases hj0 : j = 0
  · subst j
    rw [pow_zero, mul_one] at hp ⊢
    by_cases hi : i < i0
    · exact Or.inl (hs0 i hi hp)
    · right
      have hpow : 2 ^ i0 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
      have h := hN0.trans (Nat.mul_le_mul_left c hpow)
      omega
  by_cases hj1 : j = 1
  · subst j
    rw [pow_one] at hp ⊢
    by_cases hi : i < i1
    · exact Or.inl (hs1 i hi hp)
    · right
      have hpow : 2 ^ i1 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
      have h := hN1.trans (Nat.mul_le_mul_left c (Nat.mul_le_mul_right 41 hpow))
      omega
  by_cases hi : i = 0
  · subst i
    rw [pow_zero, one_mul] at hp ⊢
    exfalso
    have hodd : (c * 41 ^ j) % 2 = 1 := by
      rw [Nat.mul_mod, Nat.pow_mod, hcodd]
      norm_num
    have hzj : 41 ≤ (41 : ℕ) ^ j := Nat.le_self_pow hj0 41
    have hbig : 3 * 3 ≤ c * 41 ^ j := Nat.mul_le_mul hc (le_trans (by decide) hzj)
    rcases hp.eq_two_or_odd with h2 | h2 <;> omega
  right
  have h2i : 2 ≤ (2 : ℕ) ^ i :=
    (by decide : 2 ≤ 2 ^ 1).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hzj : (41 : ℕ) ^ 2 ≤ 41 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
  have h := hN2.trans (Nat.mul_le_mul_left c (Nat.mul_le_mul h2i hzj))
  omega

private theorem forms163 : ∀ i j : ℕ, (163 * (2 ^ i * 41 ^ j) - 1).Prime →
    163 * (2 ^ i * 41 ^ j) - 1 ∈ ({1303} : Finset ℕ) ∨
      26731 ≤ 163 * (2 ^ i * 41 ^ j) - 1 := by
  apply parent_forms (i0 := 8) (i1 := 2) (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro i hi hp
    interval_cases i <;> first | decide | norm_num at hp
  · intro i hi hp
    interval_cases i <;> first | decide | norm_num at hp

private theorem forms127 : ∀ i j : ℕ, (127 * (2 ^ i * 41 ^ j) - 1).Prime →
    127 * (2 ^ i * 41 ^ j) - 1 ∈ (∅ : Finset ℕ) ∨
      83311 ≤ 127 * (2 ^ i * 41 ^ j) - 1 := by
  apply parent_forms (i0 := 10) (i1 := 4) (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro i hi hp
    interval_cases i <;> norm_num at hp
  · intro i hi hp
    interval_cases i <;> norm_num at hp

/-- The least odd prime divisor in the non-pure cofactor gives a lower
bound for a kept parent. -/
private theorem kept_parent_form_above {p c z N : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hd : c ∣ p + 1)
    (hsq : ¬ c * c ∣ p + 1) (hpodd : p % 2 = 1)
    (hr : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ z → r ≠ c → r ∣ p + 1 → N ≤ r) :
    (∃ i j : ℕ, p + 1 = c * (2 ^ i * z ^ j)) ∨ 2 * c * N ≤ p + 1 := by
  obtain ⟨M, hM⟩ := hd
  have hM0 : M ≠ 0 := by rintro rfl; omega
  by_cases hall : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ M → r = z
  · obtain ⟨i, j, hij⟩ := two_pow_mul_pow_of_odd_primes_eq hM0 hall
    exact Or.inl ⟨i, j, hM.trans (congrArg (fun x => c * x) hij)⟩
  · right
    push Not at hall
    obtain ⟨r, hprime, h2, hdiv, hz⟩ := hall
    have hpdiv : r ∣ p + 1 := by
      rw [hM]
      exact Dvd.dvd.mul_left hdiv c
    have hrc : r ≠ c := by
      rintro rfl
      exact hsq (by rw [hM]; exact mul_dvd_mul_left r hdiv)
    have hMeven : 2 ∣ M := by
      have hcodd := hc.eq_two_or_odd.resolve_left hc2
      have hprod : (c * M) % 2 = 0 := by rw [← hM]; omega
      rw [Nat.mul_mod, hcodd] at hprod
      simp only [one_mul, Nat.mod_mod] at hprod
      exact Nat.dvd_of_mod_eq_zero hprod
    have h2r : 2 * r ∣ M :=
      Nat.Coprime.mul_dvd_of_dvd_of_dvd ((Nat.coprime_primes Nat.prime_two hprime).mpr h2.symm)
        hMeven hdiv
    calc
      2 * c * N ≤ 2 * c * r := Nat.mul_le_mul_left _ (hr r hprime h2 hz hrc hpdiv)
      _ = c * (2 * r) := by ring
      _ ≤ c * M := Nat.mul_le_mul_left _ (Nat.le_of_dvd (Nat.pos_of_ne_zero hM0) h2r)
      _ = p + 1 := hM.symm

private theorem supplier127_bound {p : ℕ} (hp : p.Prime) (hodd : p % 2 = 1)
    (hd : 127 ∣ p + 1) (hsq : ¬ 127 * 127 ∣ p + 1)
    (hl : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∉ ({41} : Finset ℕ) → r ∣ p + 1 → 127 ≤ r)
    (hlarge : ∀ r : ℕ, r.Prime → 127 < r → r < 329 → r ≠ 163 → ¬ r ∣ p + 1) :
    83311 ≤ p := by
  classical
  by_contra! hsmall
  have h163 : ¬ 163 ∣ p + 1 := by
    intro h163
    have heven : 2 ∣ p + 1 := Nat.dvd_of_mod_eq_zero (by
      clear * - hodd
      omega)
    have hcop : Nat.Coprime 127 163 := (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by decide)
    have hc2 : Nat.Coprime 2 (127 * 163) := Nat.prime_two.coprime_iff_not_dvd.mpr (by decide)
    have hprod : 41402 ∣ p + 1 := hc2.mul_dvd_of_dvd_of_dvd heven
      (hcop.mul_dvd_of_dvd_of_dvd hd h163)
    obtain ⟨k, hk⟩ := hprod
    have hp' : p = 41401 ∨ p = 82803 := by
      clear * - hk hsmall
      omega
    rcases hp' with rfl | rfl <;> norm_num at hp
  have hr (r : ℕ) (hr : r.Prime) (hr2 : r ≠ 2) (hr41 : r ≠ 41) (hr127 : r ≠ 127)
      (hrd : r ∣ p + 1) : 329 ≤ r := by
    have h := hl r hr hr2 (Finset.notMem_singleton.mpr hr41) hrd
    by_contra! hs
    exact hlarge r hr (by omega) hs (fun he => h163 (he ▸ hrd)) hrd
  rcases kept_parent_form_above (N := 329) (by norm_num : Nat.Prime 127) (by decide)
      hd hsq hodd hr with ⟨i, j, hij⟩ | hle
  · have he : p = 127 * (2 ^ i * 41 ^ j) - 1 := by omega
    rcases forms127 i j (he ▸ hp) with hnear | hfar
    · simp at hnear
    · omega
  · omega

/-- Bound the leaves after removing the specified primes from the first three fibers. -/
private theorem zleaves_except_set {z s s2 s3 : ℕ} {excluded : Finset ℕ} (hz : z.Prime) (hz5 : 5 ≤ z)
    (hs : ∀ k : ℕ, 1 ≤ k → k ≤ s → (2 ^ k * z - 1).Prime → 2 ^ k * z - 1 ∈ excluded)
    (hs2 : ∀ k : ℕ, 1 ≤ k → k ≤ s2 → (2 ^ k * z ^ 2 - 1).Prime → 2 ^ k * z ^ 2 - 1 ∈ excluded)
    (hs3 : ∀ k : ℕ, 1 ≤ k → k ≤ s3 → ¬ (2 ^ k * z ^ 3 - 1).Prime) {L : Finset ℕ}
    (hLp : ∀ x ∈ L, x.Prime ∧ x ≠ 2)
    (hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = z) :
    ∏ x ∈ (L.filter (fun x => z ∣ x + 1)).filter (fun x => x ∉ excluded),
        (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      (((z : ℚ) ^ 4 / ((z : ℚ) ^ 4 - 3)) *
        (((2 ^ s3 * z ^ 3 : ℕ) : ℚ) / (((2 ^ s3 * z ^ 3 : ℕ) : ℚ) - 2))) *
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
        (((z : ℚ) ^ 4 / ((z : ℚ) ^ 4 - 3)) *
        (((2 ^ s3 * z ^ 3 : ℕ) : ℚ) / (((2 ^ s3 * z ^ 3 : ℕ) : ℚ) - 2))) *
          ((((2 ^ s2 * z ^ 2 : ℕ) : ℚ) / (((2 ^ s2 * z ^ 2 : ℕ) : ℚ) - 2)) *
            (((2 ^ s * z : ℕ) : ℚ) / (((2 ^ s * z : ℕ) : ℚ) - 2))) := by
    intro T hT
    have hexp {k j i : ℕ} : z ^ i ∣ 2 ^ k * z ^ j ↔ i ≤ j := by
      constructor
      · intro hd
        by_contra! hj
        have he : z ^ i = z ^ j * z ^ (i - j) := by
          rw [← pow_add]
          congr 1
          omega
        rw [he, mul_comm (2 ^ k)] at hd
        exact hzpow k (dvd_trans (dvd_pow_self z (by omega))
          (Nat.dvd_of_mul_dvd_mul_left (pow_pos hz.pos j) hd))
      · exact fun hi => Dvd.dvd.mul_left (pow_dvd_pow z hi) _
    let R := T.filter (fun x => ¬ z ^ 4 ∣ x + 1)
    let S := R.filter (fun x => ¬ z ^ 3 ∣ x + 1)
    have hA : ∏ x ∈ T.filter (fun x => z ^ 4 ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
        (z : ℚ) ^ 4 / ((z : ℚ) ^ 4 - 3) :=
      zleaf_bound (z := z) (by omega) 4 (by norm_num) _ (fun x hx => by
        obtain ⟨hx1, hzz⟩ := Finset.mem_filter.mp hx
        obtain ⟨-, -, k, j, hk, _, hkj⟩ := hT x hx1
        exact ⟨k, j, hk, hexp.mp (hkj ▸ hzz), hkj⟩)
    have hu3 : 3 ≤ 2 ^ s3 * z ^ 3 :=
      le_trans (le_trans (by omega : 3 ≤ z) (Nat.le_self_pow (by norm_num) z))
        (Nat.le_mul_of_pos_left (z ^ 3) (pow_pos (by norm_num) s3))
    have hB3 : ∏ x ∈ R.filter (fun x => z ^ 3 ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
        ((2 ^ s3 * z ^ 3 : ℕ) : ℚ) / (((2 ^ s3 * z ^ 3 : ℕ) : ℚ) - 2) :=
      fiber_bound hu3 _ (fun x hx => by
        obtain ⟨hxR, hz3⟩ := Finset.mem_filter.mp hx
        obtain ⟨hxT, hnz4⟩ := Finset.mem_filter.mp hxR
        obtain ⟨hxL, _, k, j, hk, _, hkj⟩ := hT x hxT
        have hj3 : 3 ≤ j := hexp.mp (hkj ▸ hz3)
        have hj4 : ¬ 4 ≤ j := fun h => hnz4 (hkj.symm ▸ hexp.mpr h)
        have hjeq : j = 3 := by omega
        rw [hjeq] at hkj
        have hks : s3 < k := by
          by_contra! hle
          have hxeq : x = 2 ^ k * z ^ 3 - 1 := by rw [← hkj, Nat.add_sub_cancel]
          exact hs3 k hk hle (hxeq ▸ (hLp x hxL).1)
        refine ⟨k - s3, by omega, ?_⟩
        rw [hkj, ← mul_assoc, ← pow_add]
        congr 2
        omega)
    have hB2 : ∏ x ∈ S.filter (fun x => z ^ 2 ∣ x + 1),
        (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
          ((2 ^ s2 * z ^ 2 : ℕ) : ℚ) / (((2 ^ s2 * z ^ 2 : ℕ) : ℚ) - 2) :=
      fiber_bound (u := 2 ^ s2 * z ^ 2) hu2 _ (fun x hx => by
        obtain ⟨hx1, hz2⟩ := Finset.mem_filter.mp hx
        obtain ⟨hxR, hz3⟩ := Finset.mem_filter.mp hx1
        obtain ⟨hxT, _⟩ := Finset.mem_filter.mp hxR
        obtain ⟨hxL, hxex, k, j, hk, hj, hkj⟩ := hT x hxT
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
    have hB1 : ∏ x ∈ S.filter (fun x => ¬ z ^ 2 ∣ x + 1),
        (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
          ((2 ^ s * z : ℕ) : ℚ) / (((2 ^ s * z : ℕ) : ℚ) - 2) :=
      fiber_bound (u := 2 ^ s * z)
        (le_trans (by omega : 3 ≤ z) (Nat.le_mul_of_pos_left z (pow_pos (by norm_num) s))) _
        (fun x hx => by
          obtain ⟨hx1, hzz⟩ := Finset.mem_filter.mp hx
          obtain ⟨hxR, -⟩ := Finset.mem_filter.mp hx1
          obtain ⟨hxT, _⟩ := Finset.mem_filter.mp hxR
          obtain ⟨hxL, hxex, k, j, hk, hj, hkj⟩ := hT x hxT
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
    have hu3q : (3 : ℚ) ≤ ((2 ^ s3 * z ^ 3 : ℕ) : ℚ) := by exact_mod_cast hu3
    have hz4q : (4 : ℚ) ≤ (z : ℚ) ^ 4 := by
      have h : 4 ≤ z ^ 4 := le_trans (by omega : 4 ≤ z) (Nat.le_self_pow (by norm_num) z)
      exact_mod_cast h
    have hR : R ⊆ T := Finset.filter_subset _ _
    have hS : S ⊆ T := (Finset.filter_subset _ _).trans hR
    have hsplit : ∏ x ∈ S, (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
        (((2 ^ s2 * z ^ 2 : ℕ) : ℚ) / (((2 ^ s2 * z ^ 2 : ℕ) : ℚ) - 2)) *
        (((2 ^ s * z : ℕ) : ℚ) / (((2 ^ s * z : ℕ) : ℚ) - 2)) := by
      rw [← Finset.prod_filter_mul_prod_filter_not S (fun x => z ^ 2 ∣ x + 1)]
      exact mul_le_mul hB2 hB1 (hn _ ((Finset.filter_subset _ _).trans hS))
        (div_nonneg (by positivity) (by linarith))
    rw [← Finset.prod_filter_mul_prod_filter_not T (fun x => z ^ 4 ∣ x + 1)]
    change _ * (∏ x ∈ R, _) ≤ _
    rw [← Finset.prod_filter_mul_prod_filter_not R (fun x => z ^ 3 ∣ x + 1)]
    change _ * (_ * (∏ x ∈ S, _)) ≤ _
    rw [← mul_assoc]
    exact mul_le_mul
      (mul_le_mul hA hB3 (hn _ ((Finset.filter_subset _ _).trans hR))
        (div_nonneg (by positivity) (by linarith))) hsplit (hn S hS)
      (mul_nonneg (div_nonneg (by positivity) (by linarith))
        (div_nonneg (by positivity) (by linarith)))
  exact key _ (fun x hx =>
    ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1, (Finset.mem_filter.mp hx).2,
      hform x (Finset.mem_filter.mp hx).1⟩)

private theorem forms16381 : ∀ i j : ℕ, (16381 * (2 ^ i * 41 ^ j) - 1).Prime →
    16381 * (2 ^ i * 41 ^ j) - 1 ∈ (∅ : Finset ℕ) ∨
      2686483 ≤ 16381 * (2 ^ i * 41 ^ j) - 1 := by
  apply parent_forms (i0 := 8) (i1 := 2) (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro i hi hp
    interval_cases i <;> norm_num at hp
  · intro i hi hp
    interval_cases i <;> norm_num at hp

private theorem forms17041 : ∀ i j : ℕ, (17041 * (2 ^ i * 41 ^ j) - 1).Prime →
    17041 * (2 ^ i * 41 ^ j) - 1 ∈ (∅ : Finset ℕ) ∨
      136327 ≤ 17041 * (2 ^ i * 41 ^ j) - 1 := by
  apply parent_forms (i0 := 3) (i1 := 0) (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro i hi hp
    interval_cases i <;> norm_num at hp
  · intro i hi hp
    omega

private theorem forms41983 : ∀ i j : ℕ, (41983 * (2 ^ i * 41 ^ j) - 1).Prime →
    41983 * (2 ^ i * 41 ^ j) - 1 ∈ (∅ : Finset ℕ) ∨
      2000000 ≤ 41983 * (2 ^ i * 41 ^ j) - 1 := by
  apply parent_forms (i0 := 6) (i1 := 1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro i hi hp
    interval_cases i <;> norm_num at hp
  · intro i hi hp
    have hi0 : i = 0 := by omega
    subst i
    norm_num at hp

private theorem leaves41 {L : Finset ℕ} (drop16381 : Bool)
    (hL : ∀ x ∈ L, x.Prime ∧ x ≠ 2)
    (hf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 41)
    (hβ : ∀ x ∈ L, 1 ≤ weight drop16381 x ∧ weight drop16381 x ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1)) :
    ∏ x ∈ L.filter (fun x => 41 ∣ x + 1), weight drop16381 x ≤ leafCap := by
  classical
  let Q := L.filter (fun x => 41 ∣ x + 1)
  let T : Finset ℕ := {163, 3361, 41983, 53791}
  let R := Q.filter (fun x => x ∉ T)
  have hfirst : ∀ k : ℕ, 1 ≤ k → k ≤ 12 → (2 ^ k * 41 - 1).Prime → 2 ^ k * 41 - 1 ∈ T := by
    intro k hk hk12 hp
    interval_cases k <;> first | decide | norm_num at hp
  have hsecond : ∀ k : ℕ, 1 ≤ k → k ≤ 10 → (2 ^ k * 41 ^ 2 - 1).Prime → 2 ^ k * 41 ^ 2 - 1 ∈ T := by
    intro k hk hk10 hp
    interval_cases k <;> first | decide | norm_num at hp
  have hthird : ∀ k : ℕ, 1 ≤ k → k ≤ 5 → ¬ (2 ^ k * 41 ^ 3 - 1).Prime := by
    intro k hk hk5 hp
    interval_cases k <;> norm_num at hp
  have htail : ∏ x ∈ R, (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ leafTail := by
    have h := zleaves_except_set (z := 41) (s := 12) (s2 := 10) (s3 := 5) (excluded := T) (by norm_num)
      (by decide) hfirst hsecond hthird hL hf
    norm_num [leafTail] at h ⊢
    exact h
  have hQ : Q ⊆ T ∪ R := by
    intro x hx
    by_cases ht : x ∈ T
    · exact Finset.mem_union_left _ ht
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, ht⟩)
  have hR {x : ℕ} (hx : x ∈ R) : x ∈ L :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
  have hT : ∀ x ∈ T, 1 ≤ weight drop16381 x := by
    intro x hx
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> norm_num [weight, b163, b3361, b41983]
  have hQheight : ∏ x ∈ Q, weight drop16381 x ≤ (∏ x ∈ T, weight drop16381 x) * ∏ x ∈ R, weight drop16381 x := by
    have hD : Disjoint T R := Finset.disjoint_left.mpr (fun x hx hr => (Finset.mem_filter.mp hr).2 hx)
    rw [← Finset.prod_union hD]
    exact Finset.prod_le_prod_of_subset_of_one_le hQ
      (fun x hx => zero_le_one.trans (hβ x (Finset.mem_filter.mp hx).1).1)
      (fun x hx _ => (Finset.mem_union.mp hx).elim (hT x) (fun hr => (hβ x (hR hr)).1))
  have htW : ∏ x ∈ T, weight drop16381 x = b163 * b3361 * (b41983) * (53792 / 53790) := by
    dsimp only [T]
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_singleton]
    norm_num [weight, b163, b3361, b41983]
  rw [htW] at hQheight
  unfold leafCap
  refine hQheight.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num [b163, b3361, b41983]))
  exact (Finset.prod_le_prod (fun x hx => zero_le_one.trans (hβ x (hR hx)).1)
    (fun x hx => (hβ x (hR hx)).2)).trans htail

private theorem mersenne_bound_with_first {β : ℕ → ℚ} (U : Finset ℕ)
    (hp : ∀ p ∈ U, p.Prime) (hf : ∀ p ∈ U, ∃ k, p + 1 = 2 ^ k)
    (hb : ∀ p ∈ U, 0 < β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (hsmall : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127) (h8191 : 1 ≤ β 8191) :
    ∏ p ∈ U, β p ≤ (β 3 * β 7 * β 31 * β 127) * (β 8191 * (32768 / 32767)) := by
  classical
  let V := U.erase 8191
  let γ (p : ℕ) := if p = 8191 then (8192 / 8190 : ℚ) else β p
  have hn : 8191 ∉ V := Finset.notMem_erase _ _
  have heq (p : ℕ) (hpv : p ∈ V) : γ p = β p := if_neg (Finset.ne_of_mem_erase hpv)
  have hbound := mersenne_bound_sharp γ (insert 8191 V)
    (by
      intro p hp'
      rcases Finset.mem_insert.mp hp' with rfl | hv
      · norm_num
      · exact hp p (Finset.mem_of_mem_erase hv))
    (by
      intro p hp'
      rcases Finset.mem_insert.mp hp' with rfl | hv
      · exact ⟨13, by decide⟩
      · exact hf p (Finset.mem_of_mem_erase hv))
    (by
      intro p hp'
      rcases Finset.mem_insert.mp hp' with rfl | hv
      · norm_num [γ]
      · rw [heq p hv]
        exact hb p (Finset.mem_of_mem_erase hv))
    (by simpa [γ] using hsmall)
  have hprod : ∏ p ∈ V, γ p = ∏ p ∈ V, β p := Finset.prod_congr rfl heq
  rw [Finset.prod_insert hn, hprod] at hbound
  simp only [γ, if_pos rfl, if_neg (by decide : (3 : ℕ) ≠ 8191),
    if_neg (by decide : (7 : ℕ) ≠ 8191), if_neg (by decide : (31 : ℕ) ≠ 8191),
    if_neg (by decide : (127 : ℕ) ≠ 8191)] at hbound
  have hpos : (0 : ℚ) < 8192 / 8190 := by norm_num
  have hTail : ∏ p ∈ V, β p ≤ (β 3 * β 7 * β 31 * β 127) * (32768 / 32767) := by
    apply (mul_le_mul_iff_right₀ hpos).mp
    calc
      (8192 / 8190) * ∏ p ∈ V, β p ≤
          (β 3 * β 7 * β 31 * β 127) * ((8192 / 8190) * (32768 / 32767)) := hbound
      _ = (8192 / 8190) * ((β 3 * β 7 * β 31 * β 127) * (32768 / 32767)) := by ring
  have hU : ∏ p ∈ U, β p ≤ β 8191 * ∏ p ∈ V, β p := by
    by_cases hx : 8191 ∈ U
    · exact (Finset.mul_prod_erase U β hx).symm.le
    · dsimp only [V]
      rw [Finset.erase_eq_of_notMem hx]
      have h0 : 0 ≤ ∏ p ∈ U, β p := Finset.prod_nonneg (fun p hp' => (hb p hp').1.le)
      simpa only [one_mul] using mul_le_mul_of_nonneg_right h8191 h0
  refine hU.trans ((mul_le_mul_of_nonneg_left hTail (zero_le_one.trans h8191)).trans ?_)
  exact le_of_eq (by ring)

private theorem excludes_missing {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 41 ∉ P)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h163 : 163 ∈ P) (hn103 : 103 ∉ P)
    (hn1303 : 1303 ∉ P) (drop16381 : Bool)
    (hmissing : (if drop16381 then 16381 else 17041) ∉ P) : False := by
  classical
  have hz : Nat.Prime 41 := by norm_num
  obtain ⟨h3P, h5P, h5no, h3src⟩ := setup5 hP hz (by decide) E hm4
  have hK : ∀ c : ℕ, c.Prime → c ∣ 41 ^ e → c ∈ ({41} : Finset ℕ) := fun c hc hd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨F1, _, F3, _, _, F6, _, _⟩ := facts hP hK E
  have hcz : ∀ c ∈ P, c ∉ ({41} : Finset ℕ) := fun c hc hcz =>
    hzP (Finset.mem_singleton.mp hcz ▸ hc)
  have h13P : 13 ∈ P := OMA.Erdos1052H2Frontier.thirteen_mem_of_large_balance
    (Or.inr (Or.inl rfl)) hP hzP E hm4 hm (by omega)
  have h7P : 7 ∈ P := F1 7 (by decide) (by decide) (by decide) 13 h13P (by decide)
  have hn31 : 31 ∉ P := fun h31 => kill_7_13_31 hP hz E h3P h5P h7P h13P h31
  obtain ⟨h2131, h4261, _⟩ := OMA.Erdos1052Z41Further2131.requires_2131_4261_3361
    hP hzP E hm4 hm (by omega) h127 h163 hn103 hn1303
  have h8521 := OMA.Erdos1052Z41Requires8521.requires_8521 hP hzP E hm4 hm he h127 h163 hn103 hn1303
  have cutoff := OMA.Erdos1052Z41Requires8521.additional_simple_prime_bound
    hP hzP E hm4 hm he h127 h163 hn103 hn1303
  have shapes {q p : ℕ} (hp : p ∈ P) (hq : q = 3361 ∨ q = 8191 ∨ q = 8521) (hd : q ∣ p + 1) :=
    OMA.Erdos1052Z41SourceBounds.source_shapes hP hzP E hm4 hm he h127 h163 hn103 hn1303 hp hq hd
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ weight drop16381 p ∧
      weight drop16381 p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) :=
    fun p hp => weight_bounds drop16381 (hP p hp).1.two_le (fun heq => hn31 (heq ▸ hp))
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({41} : Finset ℕ) → q ∣ p + 1 → c ≤ q) →
      weight drop16381 c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) →
      (1 + 1 / (c : ℚ)) * weight drop16381 p ≤ weight drop16381 c := by
    intro p hp c hc hd hl hne
    have hpp := (hP p hp).1
    have hodd := hpp.eq_two_or_odd.resolve_left (hP p hp).2
    have hwp := (hBd p hp).2
    have hsq {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hq41 : q ≠ 41) :=
      F6 q hq hq2 (Finset.notMem_singleton.mpr hq41) p hp
    by_cases h3 : c = 3
    · subst c
      rw [h3src p hp hd]
      norm_num [weight]
    by_cases h5 : c = 5
    · subst c
      exact (h5no p hp hd).elim
    by_cases h7 : c = 7
    · subst c
      rcases nx7 (z := 41) (by decide) hpp hd
        (F6 7 (by decide) (by decide) (hcz 7 hc) p hp) hl with rfl | hfar
      · norm_num [weight, b7]
      · exact far_step (c := 7) (N := 181) (by decide) hfar hwp
          (by cases drop16381 <;> norm_num [weight, b7, b13, b2131, b4261, b8521, b17041])
    by_cases h13 : c = 13
    · subst c
      rw [F3 13 (by norm_num) (by decide) (by decide) p hp 2131 h2131 hd (by decide)]
      norm_num [weight, b13]
    by_cases h127' : c = 127
    · subst c
      have hfar := supplier127_bound hpp hodd hd
        (hsq (by norm_num) (by decide) (by decide)) hl (by
          intro r hpr hlow hhigh hr163 hrd
          have hrP := F1 r hpr (by omega) (Finset.notMem_singleton.mpr (by omega)) p hp hrd
          have h := cutoff r hrP (by simp; omega)
          omega)
      exact far_step (c := 127) (N := 83311) (by decide) hfar hwp (by norm_num [weight, b127])
    by_cases h163' : c = 163
    · subst c
      rcases kept_parent_cases hpp hodd (by norm_num) (by decide) hd
          (hsq (by norm_num) (by decide) (by decide)) hl (by decide)
          forms163 with hnear | hfar
      · rw [Finset.mem_singleton.mp hnear] at hp
        exact (hn1303 hp).elim
      · exact far_step (c := 163) (N := 26731) (by decide) hfar hwp (by norm_num [weight, b163])
    by_cases h2131' : c = 2131
    · subst c
      rw [F3 2131 (by norm_num) (by decide) (by decide) p hp 4261 h4261 hd (by decide)]
      norm_num [weight, b2131]
    by_cases h4261' : c = 4261
    · subst c
      rw [F3 4261 (by norm_num) (by decide) (by decide) p hp 8521 h8521 hd (by decide)]
      norm_num [weight, b4261]
    by_cases h3361' : c = 3361
    · subst c
      exact far_step (c := 3361) (N := 853693) (by decide)
        ((shapes hp (Or.inl rfl) hd).1 rfl) hwp (by norm_num [weight, b3361])
    by_cases h8191' : c = 8191
    · subst c
      rcases (shapes hp (Or.inr (Or.inl rfl)) hd).2.1 rfl with rfl | hfar
      · cases drop16381
        · norm_num [weight, b8191]
        · exact (hmissing hp).elim
      · exact far_step (c := 8191) (N := 262111) (by decide) hfar hwp
          (by cases drop16381 <;> norm_num [weight, b8191, b16381])
    by_cases h8521' : c = 8521
    · subst c
      rcases (shapes hp (Or.inr (Or.inr rfl)) hd).2.2 rfl with rfl | hfar
      · cases drop16381
        · exact (hmissing hp).elim
        · norm_num [weight, b8521]
      · exact far_step (c := 8521) (N := 1397443) (by decide) hfar hwp
          (by cases drop16381 <;> norm_num [weight, b8521, b17041])
    by_cases h16381' : c = 16381
    · subst c
      have hprime : Nat.Prime 16381 := by norm_num
      rcases kept_parent_cases hpp hodd hprime (by decide) hd
          (hsq hprime (by decide) (by decide)) hl (by decide) forms16381 with hnear | hfar
      · simp at hnear
      · exact far_step (c := 16381) (N := 2686483) (by decide) hfar hwp (by norm_num [weight, b16381])
    by_cases h17041' : c = 17041
    · subst c
      have hprime : Nat.Prime 17041 := by norm_num
      rcases kept_parent_cases hpp hodd hprime (by decide) hd
          (hsq hprime (by decide) (by decide)) hl (by decide) forms17041 with hnear | hfar
      · simp at hnear
      · exact far_step (c := 17041) (N := 136327) (by decide) hfar hwp (by norm_num [weight, b17041])
    by_cases h41983' : c = 41983
    · subst c
      have hprime : Nat.Prime 41983 := by norm_num
      rcases kept_parent_cases hpp hodd hprime (by decide) hd
          (hsq hprime (by decide) (by decide)) hl (by decide) forms41983 with hnear | hfar
      · simp at hnear
      · exact far_step (c := 41983) (N := 2000000) (by decide) hfar hwp (by norm_num [weight, b41983])
    have h31 : c ≠ 31 := fun heq => hn31 (heq ▸ hc)
    exact (hne (by simp [weight, h3, h5, h7, h13, h31, h127', h163', h2131', h4261', h3361',
      h8191', h8521', h16381', h17041', h41983'])).elim
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen hP hK (by positivity) E (weight drop16381) hBd h4
  have hL := fun x hx => hP x (hLP hx)
  have hf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 41 :=
    fun x hx c hc h2 hd => Finset.mem_singleton.mp (hLleaf x hx c hc h2 hd)
  have hβ : ∀ x ∈ L, 1 ≤ weight drop16381 x ∧
      weight drop16381 x ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := by
    intro x hx
    obtain ⟨h1, h2⟩ := hBd x (hLP hx)
    have hp : (0 : ℚ) ≤ 1 / (x : ℚ) := by positivity
    exact ⟨by linarith, h2⟩
  let C := (weight drop16381 3 * weight drop16381 7 * weight drop16381 31 * weight drop16381 127) *
    (weight drop16381 8191 * (32768 / 32767))
  let U := L.filter (fun x => ¬ 41 ∣ x + 1)
  have hM : ∏ x ∈ U, weight drop16381 x ≤ C := by
    apply mersenne_bound_with_first
    · intro x hx
      exact (hL x (Finset.mem_filter.mp hx).1).1
    · intro x hx
      obtain ⟨hLx, hnx⟩ := Finset.mem_filter.mp hx
      exact two_pow_of_no_odd_prime (fun c hc h2 hd => hnx (hf x hLx c hc h2 hd ▸ hd))
    · intro x hx
      obtain ⟨h1, h2⟩ := hβ x (Finset.mem_filter.mp hx).1
      exact ⟨zero_lt_one.trans_le h1, h2⟩
    · cases drop16381 <;> norm_num [weight, b7, b13, b2131, b4261, b8521, b17041, b127]
    · cases drop16381 <;> norm_num [weight, b8191, b16381]
  have hZ : ∏ x ∈ L.filter (fun x => 41 ∣ x + 1), weight drop16381 x ≤ leafCap :=
    leaves41 drop16381 hL hf hβ
  have hC0 : 0 ≤ C := by
    cases drop16381 <;> norm_num [C, weight, b7, b13, b2131, b4261, b8521, b17041, b127, b8191, b16381]
  have hX : ∏ x ∈ L, weight drop16381 x ≤ C * leafCap := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 41 ∣ x + 1), mul_comm]
    exact mul_le_mul hM hZ (Finset.prod_nonneg fun x hx =>
      zero_le_one.trans (hβ x (Finset.mem_filter.mp hx).1).1) hC0
  have hnum : (1 + 1 / (2 : ℚ) ^ 22) * (((1 + 41 ^ 32 : ℕ) : ℚ) / ((41 ^ 32 : ℕ) : ℚ)) *
      (C * leafCap) < 2 := by
    cases drop16381 <;> norm_num [C, weight, b7, b13, b2131, b4261, b8521, b17041, b127, b8191, b16381,
      leafCap, leafTail, b163, b3361, b41983]
  apply table_close hm ?_ (by positivity) (kk_le (by decide : 1 ≤ (41 : ℕ)) (le_refl 41) he)
    hC0 (by norm_num [leafCap, leafTail, b163, b3361, b41983]) (le_refl leafCap) hnum
  exact hmain.trans (mul_le_mul_of_nonneg_left hX (by positivity))

/-- The large case with 1303 absent forces the two small simple sources. -/
theorem requires_16381_17041 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 41 ∉ P)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h163 : 163 ∈ P) (hn103 : 103 ∉ P)
    (hn1303 : 1303 ∉ P) : 16381 ∈ P ∧ 17041 ∈ P := by
  constructor
  · by_contra h
    exact excludes_missing hP hzP E hm4 hm he h127 h163 hn103 hn1303 true h
  · by_contra h
    exact excludes_missing hP hzP E hm4 hm he h127 h163 hn103 hn1303 false h

/-- If 1303 is absent, the large H2 case for z = 41 forces 16381 and 17041 to divide n. -/
theorem divisors_16381_17041_of_large_h2_without_1303 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 41)
    (he : n.factorization 41 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) (hd1303 : ¬ 1303 ∣ n) :
    16381 ∣ n ∧ 17041 ∣ n := by
  have hd163 := OMA.Erdos1052Z41Further.divisor_163_of_large_h2 h hS he h4 ha
  obtain ⟨hd127, hd103⟩ := OMA.Erdos1052Z41.divisor_127_of_large_h2 h hS he h4 ha
  have hz : Nat.Prime 41 := by norm_num
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  have hzpf := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  have he2 : 2 ≤ n.factorization 41 :=
    (hz.pow_dvd_iff_le_factorization h.2.ne').mp ((hS 41).mpr rfl).2.2
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({41} : Finset ℕ))
  have hzP : 41 ∉ P := fun hp => (Finset.mem_filter.mp hp).2 (Finset.mem_singleton_self 41)
  have dvd_of_mem (p : ℕ) (hp : p ∈ P) : p ∣ n :=
    (Nat.mem_primeFactors.mp (Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1)).2.1
  have mem_of_dvd (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hp41 : p ≠ 41) (hd : p ∣ n) : p ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hp2,
      Nat.mem_primeFactors.mpr ⟨hp, hd, h.2.ne'⟩⟩,
      fun hpz => hp41 (Finset.mem_singleton.mp hpz)⟩
  have he32 : 32 ≤ n.factorization 41 := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero he)
  obtain ⟨h16381, h17041⟩ := requires_16381_17041 hP hzP E h4 (by omega) he32
    (mem_of_dvd 127 (by norm_num) (by decide) (by decide) hd127)
    (mem_of_dvd 163 (by norm_num) (by decide) (by decide) hd163)
    (fun hp => hd103 (dvd_of_mem 103 hp)) (fun hp => hd1303 (dvd_of_mem 1303 hp))
  exact ⟨dvd_of_mem 16381 h16381, dvd_of_mem 17041 h17041⟩


end OMA.Erdos1052Z41SmallSources


namespace OMA.Erdos1052Z41SmallSourceCorollaries

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)
open OMA.Erdos1052Z41SmallSources (requires_16381_17041)

/-- The two forced primes uniquely supply 8191 and 8521, respectively. -/
theorem unique_simple_sources {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 41 ∉ P)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h163 : 163 ∈ P) (hn103 : 103 ∉ P) (hn1303 : 1303 ∉ P) :
    (∀ p ∈ P, 8191 ∣ p + 1 ↔ p = 16381) ∧ (∀ p ∈ P, 8521 ∣ p + 1 ↔ p = 17041) := by
  have hz : Nat.Prime 41 := by norm_num
  have hK : ∀ c : ℕ, c.Prime → c ∣ 41 ^ e → c ∈ ({41} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨_, _, F3, _, _, _, _, _⟩ := facts hP hK E
  obtain ⟨h16381, h17041⟩ := requires_16381_17041 hP hzP E hm4 hm he h127 h163 hn103 hn1303
  constructor
  · intro p hp
    exact ⟨fun hd => F3 8191 (by norm_num) (by decide) (by decide) p hp 16381 h16381 hd (by decide),
      by rintro rfl; decide⟩
  · intro p hp
    exact ⟨fun hd => F3 8521 (by norm_num) (by decide) (by decide) p hp 17041 h17041 hd (by decide),
      by rintro rfl; decide⟩

/-- All simple primes outside the thirteen forced primes are at least 5425. -/
theorem additional_simple_prime_bound {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 41 ∉ P)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h163 : 163 ∈ P) (hn103 : 103 ∉ P) (hn1303 : 1303 ∉ P) :
    ∀ p ∈ P, p ∉ ({3, 5, 7, 13, 127, 163, 2131, 4261, 3361, 8191, 8521, 16381, 17041} : Finset ℕ) →
      5425 ≤ p := by
  have hz : Nat.Prime 41 := by norm_num
  obtain ⟨h3, h5, _, _⟩ := setup5 hP hz (by decide) E hm4
  have hK : ∀ c : ℕ, c.Prime → c ∣ 41 ^ e → c ∈ ({41} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨F1, _, _, _, _, _, _, _⟩ := facts hP hK E
  have h13 := OMA.Erdos1052H2Frontier.thirteen_mem_of_large_balance
    (Or.inr (Or.inl rfl)) hP hzP E hm4 hm (by omega)
  have h7 := F1 7 (by decide) (by decide) (by decide) 13 h13 (by decide)
  obtain ⟨h2131, h4261, h3361⟩ := OMA.Erdos1052Z41Further2131.requires_2131_4261_3361
    hP hzP E hm4 hm (by omega) h127 h163 hn103 hn1303
  have h8191 := OMA.Erdos1052Z41Requires8521.requires_8191 hP hzP E hm4 hm he h127 h163 hn103 hn1303
  have h8521 := OMA.Erdos1052Z41Requires8521.requires_8521 hP hzP E hm4 hm he h127 h163 hn103 hn1303
  obtain ⟨h16381, h17041⟩ := requires_16381_17041 hP hzP E hm4 hm he h127 h163 hn103 hn1303
  let S : Finset ℕ := {3, 5, 7, 13, 127, 163, 2131, 4261, 3361, 8191, 8521, 16381, 17041}
  have hS : S ⊆ P := by
    intro p hp
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hcap : (2 : ℚ) ≤ (1 + 1 / (5424 : ℚ)) * ∏ p ∈ S, (1 + 1 / (p : ℚ)) := by
    norm_num [S, Finset.prod_insert, Finset.prod_singleton]
  exact fun p hp hn => Nat.succ_le_of_lt (OMA.Erdos1052Z83.lower_prod_cutoff hP hz E hS hcap p hp hn)

end OMA.Erdos1052Z41SmallSourceCorollaries

