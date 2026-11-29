import Erdos1052H2Z41Source1303
import Erdos1052H2Z41Source17053

/-!
# Restrictions in the large H2 case z = 41

The required prime 1303 has a simple source at least 166783.
The balance additionally forces one of 2131, 3361, and 8191.
-/

namespace OMA.Erdos1052Z41Branch1303

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts master_gen two_pow_of_no_odd_prime one_add_le_B kernel_balance_one
    two_pow_mul_pow_of_odd_primes_eq zleaf_bound fiber_bound B_nonneg mersenne_small tail_bound)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1
  (setup5 kill_7_13_31 nx7 far_step kept_parent_form table_close kk_le)

private def b1663 : ℚ := (1664 / 1663) * (212864 / 212862)
private def b13 (withoutCandidates : Bool) : ℚ :=
  (14 / 13) * (if withoutCandidates then b1663 else 135512 / 135510)
private def b7 (withoutCandidates : Bool) : ℚ := (8 / 7) * b13 withoutCandidates
private def b127 : ℚ := (128 / 127) * (83312 / 83310)
private def b1303 : ℚ := (1304 / 1303) * (135512 / 135510)
private def b163 : ℚ := (164 / 163) * b1303
private def b3361 (withoutCandidates : Bool) : ℚ :=
  if withoutCandidates then 1 else (3362 / 3361) * (853694 / 853692)
private def b8191 (withoutCandidates : Bool) : ℚ := if withoutCandidates then 1 else 8192 / 8190
private def leafTail : ℚ :=
  ((2825761 / 2825758) * (2205472 / 2205470)) * ((1721344 / 1721342) * (335872 / 335870))
private def leafCap (withoutCandidates : Bool) : ℚ :=
  (b163 * b3361 withoutCandidates * (41984 / 41982) * (53792 / 53790)) * leafTail

private def weight (withoutCandidates : Bool) (p : ℕ) : ℚ :=
  if p = 3 then 8 / 5 else if p = 5 then 6 / 5 else if p = 7 then b7 withoutCandidates else
  if p = 13 then b13 withoutCandidates else if p = 31 then 1 else if p = 127 then b127 else
  if p = 163 then b163 else if p = 1303 then b1303 else if p = 1663 then b1663 else
  if p = 3361 then b3361 withoutCandidates else if p = 8191 then b8191 withoutCandidates else
  ((p : ℚ) + 1) / ((p : ℚ) - 1)

private theorem weight_bounds {p : ℕ} (withoutCandidates : Bool) (hp : 2 ≤ p) (h31 : p ≠ 31)
    (hAbsent : withoutCandidates = true → p ≠ 3361 ∧ p ≠ 8191) :
    1 + 1 / (p : ℚ) ≤ weight withoutCandidates p ∧
      weight withoutCandidates p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  rcases eq_or_ne p 3 with rfl | h3
  · norm_num [weight]
  rcases eq_or_ne p 5 with rfl | h5
  · norm_num [weight]
  rcases eq_or_ne p 7 with rfl | h7
  · cases withoutCandidates <;> norm_num [weight, b7, b13, b1663]
  rcases eq_or_ne p 13 with rfl | h13
  · cases withoutCandidates <;> norm_num [weight, b13, b1663]
  rcases eq_or_ne p 127 with rfl | h127
  · norm_num [weight, b127]
  rcases eq_or_ne p 163 with rfl | h163
  · norm_num [weight, b163, b1303]
  rcases eq_or_ne p 1303 with rfl | h1303
  · norm_num [weight, b1303]
  rcases eq_or_ne p 1663 with rfl | h1663
  · norm_num [weight, b1663]
  rcases eq_or_ne p 3361 with rfl | h3361
  · cases withoutCandidates
    · norm_num [weight, b3361]
    · exact ((hAbsent rfl).1 rfl).elim
  rcases eq_or_ne p 8191 with rfl | h8191
  · cases withoutCandidates
    · norm_num [weight, b8191]
    · exact ((hAbsent rfl).2 rfl).elim
  simp only [weight, if_neg h3, if_neg h5, if_neg h7, if_neg h13, if_neg h31, if_neg h127,
    if_neg h163, if_neg h1303, if_neg h1663, if_neg h3361, if_neg h8191]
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

private theorem forms13 : ∀ i j : ℕ, (13 * (2 ^ i * 41 ^ j) - 1).Prime →
    13 * (2 ^ i * 41 ^ j) - 1 ∈ ({103, 1663, 2131} : Finset ℕ) ∨
      3301 ≤ 13 * (2 ^ i * 41 ^ j) - 1 := by
  apply parent_forms (i0 := 8) (i1 := 3) (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro i hi hp
    interval_cases i <;> first | decide | norm_num at hp
  · intro i hi hp
    interval_cases i <;> first | decide | norm_num at hp

private theorem forms1663 : ∀ i j : ℕ, (1663 * (2 ^ i * 41 ^ j) - 1).Prime →
    1663 * (2 ^ i * 41 ^ j) - 1 ∈ (∅ : Finset ℕ) ∨
      212863 ≤ 1663 * (2 ^ i * 41 ^ j) - 1 := by
  apply parent_forms (i0 := 7) (i1 := 2) (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro i hi hp
    interval_cases i <;> norm_num at hp
  · intro i hi hp
    interval_cases i <;> norm_num at hp

private theorem forms3361 : ∀ i j : ℕ, (3361 * (2 ^ i * 41 ^ j) - 1).Prime →
    3361 * (2 ^ i * 41 ^ j) - 1 ∈ (∅ : Finset ℕ) ∨
      853693 ≤ 3361 * (2 ^ i * 41 ^ j) - 1 := by
  apply parent_forms (i0 := 8) (i1 := 3) (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro i hi hp
    interval_cases i <;> norm_num at hp
  · intro i hi hp
    interval_cases i <;> norm_num at hp

private theorem leaves41 {L : Finset ℕ} (withoutCandidates : Bool)
    (hL : ∀ x ∈ L, x.Prime ∧ x ≠ 2)
    (hf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 41)
    (hβ : ∀ x ∈ L, 1 ≤ weight withoutCandidates x ∧ weight withoutCandidates x ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1)) :
    ∏ x ∈ L.filter (fun x => 41 ∣ x + 1), weight withoutCandidates x ≤ leafCap withoutCandidates := by
  classical
  let Q := L.filter (fun x => 41 ∣ x + 1)
  let T : Finset ℕ := {163, 3361, 41983, 53791}
  let R := Q.filter (fun x => x ∉ T)
  have hfirst : ∀ k : ℕ, 1 ≤ k → k ≤ 13 → (2 ^ k * 41 - 1).Prime → 2 ^ k * 41 - 1 ∈ T := by
    intro k hk hk12 hp
    interval_cases k <;> first | decide | norm_num at hp
  have hsecond : ∀ k : ℕ, 1 ≤ k → k ≤ 10 → (2 ^ k * 41 ^ 2 - 1).Prime → 2 ^ k * 41 ^ 2 - 1 ∈ T := by
    intro k hk hk10 hp
    interval_cases k <;> first | decide | norm_num at hp
  have hthird : ∀ k : ℕ, 1 ≤ k → k ≤ 5 → ¬ (2 ^ k * 41 ^ 3 - 1).Prime := by
    intro k hk hk5 hp
    interval_cases k <;> norm_num at hp
  have htail : ∏ x ∈ R, (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ leafTail := by
    have h := zleaves_except_set (z := 41) (s := 13) (s2 := 10) (s3 := 5) (excluded := T) (by norm_num)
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
  have hT : ∀ x ∈ T, 1 ≤ weight withoutCandidates x := by
    intro x hx
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> cases withoutCandidates <;> norm_num [weight, b163, b1303, b3361]
  have hQheight : ∏ x ∈ Q, weight withoutCandidates x ≤ (∏ x ∈ T, weight withoutCandidates x) * ∏ x ∈ R, weight withoutCandidates x := by
    have hD : Disjoint T R := Finset.disjoint_left.mpr (fun x hx hr => (Finset.mem_filter.mp hr).2 hx)
    rw [← Finset.prod_union hD]
    exact Finset.prod_le_prod_of_subset_of_one_le hQ
      (fun x hx => zero_le_one.trans (hβ x (Finset.mem_filter.mp hx).1).1)
      (fun x hx _ => (Finset.mem_union.mp hx).elim (hT x) (fun hr => (hβ x (hR hr)).1))
  have htW : ∏ x ∈ T, weight withoutCandidates x = b163 * b3361 withoutCandidates * (41984 / 41982) * (53792 / 53790) := by
    dsimp only [T]
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_singleton]
    cases withoutCandidates <;> norm_num [weight, b163, b1303, b3361]
  rw [htW] at hQheight
  unfold leafCap
  refine hQheight.trans (mul_le_mul_of_nonneg_left ?_ (by cases withoutCandidates <;> norm_num [b163, b1303, b3361]))
  exact (Finset.prod_le_prod (fun x hx => zero_le_one.trans (hβ x (hR hx)).1)
    (fun x hx => (hβ x (hR hx)).2)).trans htail

private theorem mersenne_bound {U : Finset ℕ} (withoutCandidates : Bool)
    (hp : ∀ p ∈ U, p.Prime) (hf : ∀ p ∈ U, ∃ k, p + 1 = 2 ^ k)
    (hb : ∀ p ∈ U, 1 ≤ weight withoutCandidates p ∧ weight withoutCandidates p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1)) :
    ∏ p ∈ U, weight withoutCandidates p ≤ (weight withoutCandidates 3 * weight withoutCandidates 7 * weight withoutCandidates 31 * weight withoutCandidates 127 * weight withoutCandidates 8191) *
      ((131072 / 131070) * (131072 / 131071)) := by
  classical
  let T : Finset ℕ := {3, 7, 31, 127, 8191, 131071}
  let R := U.filter (fun p => p ∉ T)
  have hR {p : ℕ} (hpR : p ∈ R) : p ∈ U := (Finset.mem_filter.mp hpR).1
  have hl : ∀ p ∈ R, 524287 ≤ p := by
    intro p hpR
    obtain ⟨hpU, hpT⟩ := Finset.mem_filter.mp hpR
    obtain ⟨k, hk⟩ := hf p hpU
    have hpP := hp p hpU
    have hplo : 8191 ≤ p := by
      by_contra! hlt
      apply hpT
      rcases mersenne_small hpP hk hlt with rfl | rfl | rfl | rfl <;> decide
    by_contra! hlt
    have hk13 : 13 ≤ k := by
      by_contra! hs
      have h2 : (2 : ℕ) ^ k ≤ 2 ^ 12 := Nat.pow_le_pow_right (by decide) (by omega)
      norm_num at h2
      omega
    have hk19 : k < 19 := by
      by_contra! hs
      have h2 : (2 : ℕ) ^ 19 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hs
      norm_num at h2
      omega
    have hpeq : p = 2 ^ k - 1 := by rw [← hk, Nat.add_sub_cancel]
    interval_cases k <;> rw [hpeq] at hpT hpP <;> first | exact hpT (by decide) | norm_num at hpP
  have hgap : ∀ p ∈ R, ∀ q ∈ R, p < q → 2 * p + 1 ≤ q := by
    intro p hpR q hqR hpq
    obtain ⟨i, hi⟩ := hf p (hR hpR)
    obtain ⟨j, hj⟩ := hf q (hR hqR)
    have hij : i < j := by
      by_contra! h
      have := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) h
      omega
    have hpow : (2 : ℕ) ^ (i + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_succ] at hpow
    omega
  have htail : ∏ p ∈ R, weight withoutCandidates p ≤ (131072 / 131071 : ℚ) := by
    refine (Finset.prod_le_prod (fun p hpR => zero_le_one.trans (hb p (hR hpR)).1)
      (fun p hpR => (hb p (hR hpR)).2)).trans ?_
    have ht := tail_bound R.card R 524287 rfl (by decide) hl hgap
    norm_num at ht ⊢
    exact ht
  have hsub : U ⊆ T ∪ R := by
    intro p hpU
    by_cases hin : p ∈ T
    · exact Finset.mem_union_left _ hin
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hpU, hin⟩)
  have hT : ∀ p ∈ T, 1 ≤ weight withoutCandidates p := by
    intro p hpT
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hpT
    rcases hpT with rfl | rfl | rfl | rfl | rfl | rfl <;>
      cases withoutCandidates <;> norm_num [weight, b7, b13, b1663, b127, b8191]
  have hprod : ∏ p ∈ U, weight withoutCandidates p ≤ (∏ p ∈ T, weight withoutCandidates p) * ∏ p ∈ R, weight withoutCandidates p := by
    have hd : Disjoint T R := Finset.disjoint_left.mpr (fun p hpT hpR => (Finset.mem_filter.mp hpR).2 hpT)
    rw [← Finset.prod_union hd]
    exact Finset.prod_le_prod_of_subset_of_one_le hsub
      (fun p hpU => zero_le_one.trans (hb p hpU).1)
      (fun p hpTR _ => (Finset.mem_union.mp hpTR).elim (hT p) (fun hpR => (hb p (hR hpR)).1))
  have htprod : ∏ p ∈ T, weight withoutCandidates p = (weight withoutCandidates 3 * weight withoutCandidates 7 * weight withoutCandidates 31 * weight withoutCandidates 127 * weight withoutCandidates 8191) *
      (131072 / 131070) := by
    dsimp only [T]
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton,
      show weight withoutCandidates 131071 = (131072 / 131070 : ℚ) by norm_num [weight]]
    ring
  have h0 : 0 ≤ ∏ p ∈ T, weight withoutCandidates p := Finset.prod_nonneg (fun p hpT => zero_le_one.trans (hT p hpT))
  exact hprod.trans ((mul_le_mul_of_nonneg_left htail h0).trans (le_of_eq (by rw [htprod, mul_assoc])))

private theorem excludes_configuration {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 41 ∉ P)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h163 : 163 ∈ P) (hn103 : 103 ∉ P)
    (h1303 : 1303 ∈ P) (withoutCandidates : Bool)
    (hcase : if withoutCandidates then 2131 ∉ P ∧ 3361 ∉ P ∧ 8191 ∉ P else 135511 ∈ P) : False := by
  classical
  have hz : Nat.Prime 41 := by norm_num
  obtain ⟨h3, h5, h5no, h3src⟩ := setup5 hP hz (by decide) E hm4
  have hK : ∀ c : ℕ, c.Prime → c ∣ 41 ^ e → c ∈ ({41} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨F1, _, F3, _, _, F6, _, _⟩ := facts hP hK E
  have h13 := OMA.Erdos1052H2Frontier.thirteen_mem_of_large_balance
    (Or.inr (Or.inl rfl)) hP hzP E hm4 hm (by omega)
  have h7 := F1 7 (by decide) (by decide) (by decide) 13 h13 (by decide)
  have hn31 : 31 ∉ P := fun h31 => kill_7_13_31 hP hz E h3 h5 h7 h13 h31
  let S : Finset ℕ := {3, 5, 7, 13, 127, 163, 1303}
  have hS : S ⊆ P := by
    intro p hp
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hcap : (2 : ℚ) ≤ (1 + 1 / (1285 : ℚ)) * ∏ q ∈ S, (1 + 1 / (q : ℚ)) := by
    norm_num [S, Finset.prod_insert, Finset.prod_singleton]
  have hcut := OMA.Erdos1052Z83.lower_prod_cutoff hP hz E hS hcap
  obtain ⟨s, hs, hds, hshape, _⟩ := OMA.Erdos1052Z41Source1303.source_of_1303
    hP hzP E hm4 hm he h127 h163 hn103
  have hsmin : 135511 ≤ s := by rcases hshape with rfl | h <;> omega
  have hMissing (ht : withoutCandidates = true) : 2131 ∉ P ∧ 3361 ∉ P ∧ 8191 ∉ P := by
    simpa [ht] using hcase
  have hSmall (hf : withoutCandidates = false) : 135511 ∈ P := by
    simpa [hf] using hcase
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ weight withoutCandidates p ∧
      weight withoutCandidates p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    apply weight_bounds withoutCandidates (hP p hp).1.two_le (fun eq => hn31 (eq ▸ hp))
    intro ht
    exact ⟨fun eq => (hMissing ht).2.1 (eq ▸ hp), fun eq => (hMissing ht).2.2 (eq ▸ hp)⟩
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({41} : Finset ℕ) → q ∣ p + 1 → c ≤ q) →
      weight withoutCandidates c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) →
      (1 + 1 / (c : ℚ)) * weight withoutCandidates p ≤ weight withoutCandidates c := by
    intro p hp c hc hd hl hne
    have hpp := (hP p hp).1
    have hodd := hpp.eq_two_or_odd.resolve_left (hP p hp).2
    have hwp := (hBd p hp).2
    have hsq {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hq41 : q ≠ 41) :=
      F6 q hq hq2 (Finset.notMem_singleton.mpr hq41) p hp
    by_cases h3' : c = 3
    · subst c
      rw [h3src p hp hd]
      norm_num [weight]
    by_cases h5' : c = 5
    · subst c
      exact (h5no p hp hd).elim
    by_cases h7' : c = 7
    · subst c
      rcases nx7 (z := 41) (by decide) hpp hd
        (hsq (by norm_num) (by decide) (by decide)) hl with rfl | hfar
      · norm_num [weight, b7]
      · exact far_step (c := 7) (N := 181) (by decide) hfar hwp
          (by cases withoutCandidates <;> norm_num [weight, b7, b13, b1663])
    by_cases h13' : c = 13
    · subst c
      cases withoutCandidates
      · have hSource := F3 13 (by norm_num) (by decide) (by decide) p hp 135511
          (hSmall rfl) hd (by decide)
        have hNear : 135511 ≤ p := hSource ▸ le_rfl
        exact far_step (c := 13) (N := 135511) (by decide) hNear hwp (by norm_num [weight, b13])
      · have hr (r : ℕ) (hpr : r.Prime) (hr2 : r ≠ 2) (hr41 : r ≠ 41) (hr13 : r ≠ 13)
            (hrd : r ∣ p + 1) : 127 ≤ r := by
          by_contra! hlt
          have hrP := F1 r hpr hr2 (Finset.notMem_singleton.mpr hr41) p hp hrd
          have hrS : r ∈ S := by
            by_contra hn
            have hrBound := hcut r hrP hn
            have hs : r ≤ 1285 := by clear * - hlt; omega
            exact (not_lt_of_ge hs) hrBound
          simp only [S, Finset.mem_insert, Finset.mem_singleton] at hrS
          rcases hrS with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · rw [h3src p hp hrd] at hd
            exact (by decide : ¬ 13 ∣ 5 + 1) hd
          · exact h5no p hp hrd
          · rw [F3 7 (by decide) (by decide) (by decide) p hp 13 h13 hrd (by decide)] at hd
            exact (by decide : ¬ 13 ∣ 13 + 1) hd
          · exact hr13 rfl
          · exact (by decide : ¬ (127 : ℕ) < 127) hlt
          · exact (by decide : ¬ (163 : ℕ) < 127) hlt
          · exact (by decide : ¬ (1303 : ℕ) < 127) hlt
        have choose := kept_parent_form_above (N := 127) (by norm_num : Nat.Prime 13) (by decide) hd
          (hsq (by norm_num) (by decide) (by decide)) hodd hr
        have hnear_or_far : p ∈ ({103, 1663, 2131} : Finset ℕ) ∨ 3301 ≤ p := by
          rcases choose with ⟨i, j, heq⟩ | hfar
          · have hpEq : p = 13 * (2 ^ i * 41 ^ j) - 1 := by rw [← heq, Nat.add_sub_cancel]
            rw [hpEq]
            exact forms13 i j (hpEq ▸ hpp)
          · right
            clear * - hfar
            omega
        rcases hnear_or_far with hNear | hfar
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hNear
          rcases hNear with rfl | rfl | rfl
          · exact (hn103 hp).elim
          · norm_num [weight, b13]
          · exact ((hMissing rfl).1 hp).elim
        · exact far_step (c := 13) (N := 3301) (by decide) hfar hwp
            (by norm_num [weight, b13, b1663])
    by_cases h127' : c = 127
    · subst c
      have hfar := supplier127_bound hpp hodd hd
        (hsq (by norm_num) (by decide) (by decide)) hl (by
          intro r hpr hlow hhigh hr163 hrd
          have hrP := F1 r hpr (by omega) (Finset.notMem_singleton.mpr (by omega)) p hp hrd
          have hrBound := hcut r hrP (by simp [S]; omega)
          have hs : r ≤ 1285 := by clear * - hhigh; omega
          exact (not_lt_of_ge hs) hrBound)
      exact far_step (c := 127) (N := 83311) (by decide) hfar hwp (by norm_num [weight, b127])
    by_cases h163' : c = 163
    · subst c
      rw [F3 163 (by norm_num) (by decide) (by decide) p hp 1303 h1303 hd (by decide)]
      norm_num [weight, b163]
    by_cases h1303' : c = 1303
    · subst c
      have heq := F3 1303 (by norm_num) (by decide) (by decide) p hp s hs hd hds
      have hfar : 135511 ≤ p := heq ▸ hsmin
      exact far_step (c := 1303) (N := 135511) (by decide) hfar hwp (by norm_num [weight, b1303])
    by_cases h1663' : c = 1663
    · subst c
      rcases kept_parent_cases hpp hodd (by norm_num) (by decide) hd
          (hsq (by norm_num) (by decide) (by decide)) hl (by decide) forms1663 with hnear | hfar
      · simp at hnear
      · exact far_step (c := 1663) (N := 212863) (by decide) hfar hwp (by norm_num [weight, b1663])
    by_cases h3361' : c = 3361
    · subst c
      cases withoutCandidates
      · rcases kept_parent_cases hpp hodd (by norm_num) (by decide) hd
            (hsq (by norm_num) (by decide) (by decide)) hl (by decide) forms3361 with hnear | hfar
        · simp at hnear
        · exact far_step (c := 3361) (N := 853693) (by decide) hfar hwp (by norm_num [weight, b3361])
      · exact ((hMissing rfl).2.1 hc).elim
    by_cases h8191' : c = 8191
    · subst c
      cases withoutCandidates
      · exact (hne (by norm_num [weight, b8191])).elim
      · exact ((hMissing rfl).2.2 hc).elim
    have h31 : c ≠ 31 := fun eq => hn31 (eq ▸ hc)
    exact (hne (by simp [weight, h3', h5', h7', h13', h31, h127', h163', h1303', h1663', h3361', h8191'])).elim
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen hP hK (by positivity) E (weight withoutCandidates) hBd h4
  have hL := fun x hx => hP x (hLP hx)
  have hf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 41 :=
    fun x hx c hc h2 hd => Finset.mem_singleton.mp (hLleaf x hx c hc h2 hd)
  have hβ : ∀ x ∈ L, 1 ≤ weight withoutCandidates x ∧
      weight withoutCandidates x ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := by
    intro x hx
    obtain ⟨h1, h2⟩ := hBd x (hLP hx)
    have hp : (0 : ℚ) ≤ 1 / (x : ℚ) := by positivity
    exact ⟨by linarith, h2⟩
  let C := (weight withoutCandidates 3 * weight withoutCandidates 7 * weight withoutCandidates 31 *
    weight withoutCandidates 127 * weight withoutCandidates 8191) * ((131072 / 131070) * (131072 / 131071))
  let U := L.filter (fun x => ¬ 41 ∣ x + 1)
  have hM : ∏ x ∈ U, weight withoutCandidates x ≤ C := by
    apply mersenne_bound withoutCandidates
    · intro x hx
      exact (hL x (Finset.mem_filter.mp hx).1).1
    · intro x hx
      obtain ⟨hLx, hnx⟩ := Finset.mem_filter.mp hx
      exact two_pow_of_no_odd_prime (fun c hc h2 hd => hnx (hf x hLx c hc h2 hd ▸ hd))
    · exact fun x hx => hβ x (Finset.mem_filter.mp hx).1
  have hZ : ∏ x ∈ L.filter (fun x => 41 ∣ x + 1), weight withoutCandidates x ≤ leafCap withoutCandidates :=
    leaves41 withoutCandidates hL hf hβ
  have hC0 : 0 ≤ C := by
    cases withoutCandidates <;> norm_num [C, weight, b7, b13, b1663, b127, b8191]
  have hX : ∏ x ∈ L, weight withoutCandidates x ≤ C * leafCap withoutCandidates := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 41 ∣ x + 1), mul_comm]
    exact mul_le_mul hM hZ (Finset.prod_nonneg fun x hx =>
      zero_le_one.trans (hβ x (Finset.mem_filter.mp hx).1).1) hC0
  have hnum : (1 + 1 / (2 : ℚ) ^ 22) * (((1 + 41 ^ 32 : ℕ) : ℚ) / ((41 ^ 32 : ℕ) : ℚ)) *
      (C * leafCap withoutCandidates) < 2 := by
    cases withoutCandidates <;> norm_num [C, weight, b7, b13, b1663, b127, b8191, leafCap,
      leafTail, b163, b1303, b3361]
  apply table_close hm ?_ (by positivity) (kk_le (by decide : 1 ≤ (41 : ℕ)) (le_refl 41) he) hC0
    (by cases withoutCandidates <;> norm_num [leafCap, leafTail, b163, b1303, b3361])
    (le_refl (leafCap withoutCandidates)) hnum
  exact hmain.trans (mul_le_mul_of_nonneg_left hX (by positivity))

/-- A simple prime 135511 contradicts the large H2 balance in the 1303 branch. -/
theorem excludes_135511 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 41 ∉ P)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h163 : 163 ∈ P) (hn103 : 103 ∉ P) (h1303 : 1303 ∈ P) : 135511 ∉ P := by
  intro h
  exact excludes_configuration hP hzP E hm4 hm he h127 h163 hn103 h1303 false h

/-- In the 1303 branch the balance forces at least one of these three simple primes. -/
theorem requires_2131_3361_or_8191 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 41 ∉ P)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h163 : 163 ∈ P) (hn103 : 103 ∉ P) (h1303 : 1303 ∈ P) :
    2131 ∈ P ∨ 3361 ∈ P ∨ 8191 ∈ P := by
  by_contra! h
  exact excludes_configuration hP hzP E hm4 hm he h127 h163 hn103 h1303 true h

/-- The unique simple source of 1303 is at least 166783. -/
theorem source_at_least_166783 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 41 ∉ P)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h163 : 163 ∈ P) (hn103 : 103 ∉ P) :
    ∃ p ∈ P, 1303 ∣ p + 1 ∧ 166783 ≤ p := by
  have h1303 := OMA.Erdos1052Z41Requires1303.requires_1303 hP hzP E hm4 hm he h127 h163 hn103
  have hn := excludes_135511 hP hzP E hm4 hm he h127 h163 hn103 h1303
  obtain ⟨p, hp, hd, hShape, _⟩ := OMA.Erdos1052Z41Source1303.source_of_1303
    hP hzP E hm4 hm he h127 h163 hn103
  exact ⟨p, hp, hd, hShape.resolve_left (fun eq => hn (eq ▸ hp))⟩

/-- If 1663 occurs, 8191 must occur and all additional simple primes are at least 18383. -/
theorem consequences_of_1663 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 41 ∉ P)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h163 : 163 ∈ P) (hn103 : 103 ∉ P) (h1663 : 1663 ∈ P) :
    8191 ∈ P ∧ ∀ p ∈ P, p ∉ ({3, 5, 7, 13, 127, 163, 1303, 1663, 8191} : Finset ℕ) →
      18383 ≤ p := by
  have hz : Nat.Prime 41 := by norm_num
  obtain ⟨h3, h5, _, _⟩ := setup5 hP hz (by decide) E hm4
  have hK : ∀ c : ℕ, c.Prime → c ∣ 41 ^ e → c ∈ ({41} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨F1, _, _, _, _, _, _, _⟩ := facts hP hK E
  have h13 := OMA.Erdos1052H2Frontier.thirteen_mem_of_large_balance
    (Or.inr (Or.inl rfl)) hP hzP E hm4 hm (by omega)
  have h7 := F1 7 (by decide) (by decide) (by decide) 13 h13 (by decide)
  have h1303 := OMA.Erdos1052Z41Requires1303.requires_1303 hP hzP E hm4 hm he h127 h163 hn103
  let S : Finset ℕ := {3, 5, 7, 13, 127, 163, 1303, 1663}
  have hS : S ⊆ P := by
    intro p hp
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hcap : (2 : ℚ) ≤ (1 + 1 / (5666 : ℚ)) * ∏ p ∈ S, (1 + 1 / (p : ℚ)) := by
    norm_num [S, Finset.prod_insert, Finset.prod_singleton]
  have hcut := OMA.Erdos1052Z83.lower_prod_cutoff hP hz E hS hcap
  have hn2131 : 2131 ∉ P := fun hp => (by decide : ¬ 5666 < 2131) (hcut _ hp (by decide))
  have hn3361 : 3361 ∉ P := fun hp => (by decide : ¬ 5666 < 3361) (hcut _ hp (by decide))
  have h8191 := ((requires_2131_3361_or_8191 hP hzP E hm4 hm he h127 h163 hn103 h1303).resolve_left
    hn2131).resolve_left hn3361
  have hS2 := Finset.insert_subset h8191 hS
  have hcap2 : (2 : ℚ) ≤ (1 + 1 / (18382 : ℚ)) * ∏ p ∈ insert 8191 S, (1 + 1 / (p : ℚ)) := by
    norm_num [S, Finset.prod_insert, Finset.prod_singleton]
  refine ⟨h8191, fun p hp hn => Nat.succ_le_of_lt (OMA.Erdos1052Z83.lower_prod_cutoff hP hz E hS2 hcap2 p hp ?_)⟩
  simpa [S, Finset.mem_insert, Finset.mem_singleton, or_assoc, or_left_comm, or_comm] using hn

/-- Divisibility restrictions in the large H2 case for z = 41. -/
theorem large_h2_restrictions {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 41)
    (he : n.factorization 41 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) : ¬ 135511 ∣ n ∧ (2131 ∣ n ∨ 3361 ∣ n ∨ 8191 ∣ n) := by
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
  have hp127 := mem_of_dvd 127 (by norm_num) (by decide) (by decide) hd127
  have hp163 := mem_of_dvd 163 (by norm_num) (by decide) (by decide) hd163
  have hn103 : 103 ∉ P := fun hp => hd103 (dvd_of_mem 103 hp)
  have h1303 := OMA.Erdos1052Z41Requires1303.requires_1303 hP hzP E h4 (by omega) he32 hp127 hp163 hn103
  have hn135511 := excludes_135511 hP hzP E h4 (by omega) he32 hp127 hp163 hn103 h1303
  have hchoice := requires_2131_3361_or_8191 hP hzP E h4 (by omega) he32 hp127 hp163 hn103 h1303
  refine ⟨fun hd => hn135511 (mem_of_dvd 135511 (by norm_num) (by decide) (by decide) hd), ?_⟩
  rcases hchoice with h | h | h
  · exact Or.inl (dvd_of_mem 2131 h)
  · exact Or.inr (Or.inl (dvd_of_mem 3361 h))
  · exact Or.inr (Or.inr (dvd_of_mem 8191 h))

end OMA.Erdos1052Z41Branch1303


/-!
# Two required alternatives in the large H2 case z = 41

If 2131 and 8191 are absent, 3361 must occur. The balance then
contradicts both possibilities for the simple prime 3301.
-/

namespace OMA.Erdos1052Z41TwoAlternatives

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts master_gen two_pow_of_no_odd_prime one_add_le_B kernel_balance_one
    two_pow_mul_pow_of_odd_primes_eq zleaf_bound fiber_bound B_nonneg mersenne_small tail_bound)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1
  (setup5 kill_7_13_31 nx7 far_step kept_parent_form table_close kk_le)

private inductive ProductCase where
  | no8191
  | no3361
  | far13
  | no17053
  | completion (missing : ℕ)

private def omitted : ProductCase → ℕ
  | .completion missing => missing
  | _ => 0

private def omitWeight (p : ℕ) (primeCase : ProductCase) (b : ℚ) : ℚ :=
  if p = omitted primeCase then 1 else b

private def allowed (P : Finset ℕ) : ProductCase → Prop
  | .no8191 => 3361 ∈ P ∧ 8191 ∉ P
  | .no3361 => 3361 ∉ P ∧ 1663 ∉ P
  | .far13 => 3361 ∈ P ∧ 3301 ∉ P ∧ 8527 ∉ P
  | .no17053 => 3361 ∈ P ∧ 8527 ∈ P ∧ 17053 ∉ P
  | .completion missing => 3361 ∈ P ∧ 8527 ∈ P ∧ 17053 ∈ P ∧
      missing ∈ ({0, 16381, 41983, 53791, 131071} : Finset ℕ) ∧ missing ∉ P

private def b52813 : ℚ := (52814 / 52813) * (400001 / 399999)
private def b26407 : ℚ := (26408 / 26407) * b52813
private def b3301 : ℚ := (3302 / 3301) * b26407
private def b17053 : ℚ := (17054 / 17053) * (11186768 / 11186766)
private def b8527 : ProductCase → ℚ
  | .no17053 => (8528 / 8527) * (272864 / 272862)
  | .completion _ => (8528 / 8527) * b17053
  | _ => 8528 / 8526

private def b13 (primeCase : ProductCase) (uses3301 : Bool) : ℚ :=
  (14 / 13) * (match primeCase with
    | .no17053 => b8527 .no17053
    | .completion q => b8527 (.completion q)
    | .far13 => if uses3301 then b3301 else 13001 / 12999
    | _ => if uses3301 then b3301 else 7001 / 6999)
private def b7 (primeCase : ProductCase) (uses3301 : Bool) : ℚ := (8 / 7) * b13 primeCase uses3301
private def b83311 : ℚ := (83312 / 83311) * (499866 / 499864)
private def b127 (primeCase : ProductCase) (uses3301 : Bool) : ℚ :=
  (128 / 127) * (if uses3301 then 1 else match primeCase with
    | .completion _ => b83311
    | _ => 83312 / 83310)
private def b131071 : ProductCase → ℚ
  | .completion _ => (131072 / 131071) * (4194272 / 4194270)
  | _ => 131072 / 131070
private def b1303 : ℚ := (1304 / 1303) * (166784 / 166782)
private def b163 : ℚ := (164 / 163) * b1303
private def b3361 : ProductCase → ℚ
  | .no3361 => 1
  | _ => (3362 / 3361) * (853694 / 853692)

private def b16381 : ℚ := (16382 / 16381) * (2686484 / 2686482)
private def b8191 : ProductCase → ℚ
  | .no8191 => 1
  | .no3361 => 8192 / 8190
  | .completion q => (8192 / 8191) * (if q = 16381 then 262112 / 262110 else b16381)
  | _ => (8192 / 8191) * b16381
private def b41983 : ℚ := (41984 / 41983) * (2000001 / 1999999)
private def leafTail : ℚ :=
  ((2825761 / 2825758) * (2205472 / 2205470)) * ((1721344 / 1721342) * (335872 / 335870))
private def leafCap (primeCase : ProductCase) : ℚ :=
  (b163 * b3361 primeCase * omitWeight 41983 primeCase b41983 *
    omitWeight 53791 primeCase (53792 / 53790)) * leafTail

private def weight (primeCase : ProductCase) (uses3301 : Bool) (p : ℕ) : ℚ :=
  if p = 3 then 8 / 5 else if p = 5 then 6 / 5 else if p = 7 then b7 primeCase uses3301 else
  if p = 13 then b13 primeCase uses3301 else if p = 31 then 1 else if p = 127 then b127 primeCase uses3301 else
  if p = 163 then b163 else if p = 1303 then b1303 else if p = 3301 then b3301 else
  if p = 3361 then b3361 primeCase else if p = 8191 then b8191 primeCase else if p = 8527 then b8527 primeCase else if p = 16381 then b16381 else if p = 26407 then b26407 else
  if p = 17053 then (match primeCase with | .completion _ => b17053 | _ => 17054 / 17052) else if p = 41983 then b41983 else if p = 52813 then b52813 else
  if p = 83311 then (match primeCase with | .completion _ => b83311 | _ => 83312 / 83310) else
  if p = 131071 then b131071 primeCase else
    ((p : ℚ) + 1) / ((p : ℚ) - 1)

private def cappedWeight (primeCase : ProductCase) (uses3301 : Bool) (p : ℕ) : ℚ :=
  omitWeight p primeCase (weight primeCase uses3301 p)

private def mersenneTail (primeCase : ProductCase) : ℚ :=
  omitWeight 131071 primeCase (b131071 primeCase) * (131072 / 131071)

private theorem weight_bounds {p : ℕ} (primeCase : ProductCase) (uses3301 : Bool) (hp : 2 ≤ p) (h31 : p ≠ 31)
    (h8191 : primeCase = .no8191 → p ≠ 8191) (h3361 : primeCase = .no3361 → p ≠ 3361) :
    1 + 1 / (p : ℚ) ≤ weight primeCase uses3301 p ∧
      weight primeCase uses3301 p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  rcases eq_or_ne p 3 with rfl | h3
  · norm_num [weight]
  rcases eq_or_ne p 5 with rfl | h5
  · norm_num [weight]
  rcases eq_or_ne p 7 with rfl | h7
  · cases uses3301 <;> cases primeCase <;> norm_num [weight, b7, b13, b3301, b26407, b52813, b8527, b17053]
  rcases eq_or_ne p 13 with rfl | h13
  · cases uses3301 <;> cases primeCase <;> norm_num [weight, b13, b3301, b26407, b52813, b8527, b17053]
  rcases eq_or_ne p 127 with rfl | h127
  · cases uses3301 <;> cases primeCase <;> norm_num [weight, b127, b83311]
  rcases eq_or_ne p 163 with rfl | h163
  · norm_num [weight, b163, b1303]
  rcases eq_or_ne p 1303 with rfl | h1303
  · norm_num [weight, b1303]
  rcases eq_or_ne p 3301 with rfl | h3301
  · norm_num [weight, b3301, b26407, b52813]
  rcases eq_or_ne p 3361 with rfl | h3361'
  · cases primeCase
    · norm_num [weight, b3361]
    · exact (h3361 rfl rfl).elim
    · norm_num [weight, b3361]
    · norm_num [weight, b3361]
    · norm_num [weight, b3361]
  rcases eq_or_ne p 8191 with rfl | h8191'
  · cases primeCase
    · exact (h8191 rfl rfl).elim
    · norm_num [weight, b8191]
    · norm_num [weight, b8191, b16381, b8527]
    · norm_num [weight, b8191, b16381, b8527]
    · rename_i q
      by_cases hq : q = 16381 <;> norm_num [weight, b8191, b16381, hq]
  rcases eq_or_ne p 8527 with rfl | h8527
  · cases primeCase <;> norm_num [weight, b8527, b17053]
  rcases eq_or_ne p 16381 with rfl | h16381
  · norm_num [weight, b16381]
  rcases eq_or_ne p 17053 with rfl | h17053
  · cases primeCase <;> norm_num [weight, b17053]
  rcases eq_or_ne p 26407 with rfl | h26407
  · norm_num [weight, b26407, b52813]
  rcases eq_or_ne p 41983 with rfl | h41983
  · norm_num [weight, b41983]
  rcases eq_or_ne p 52813 with rfl | h52813
  · norm_num [weight, b52813]
  rcases eq_or_ne p 83311 with rfl | h83311
  · cases primeCase <;> norm_num [weight, b83311]
  rcases eq_or_ne p 131071 with rfl | h131071
  · cases primeCase <;> norm_num [weight, b131071]
  simp only [weight, if_neg h3, if_neg h5, if_neg h7, if_neg h13, if_neg h31, if_neg h127,
    if_neg h163, if_neg h1303, if_neg h3301, if_neg h3361', if_neg h8191', if_neg h8527, if_neg h16381, if_neg h17053, if_neg h26407,
    if_neg h41983, if_neg h52813, if_neg h83311, if_neg h131071]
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

private theorem forms127_refined : ∀ i j : ℕ, (127 * (2 ^ i * 41 ^ j) - 1).Prime →
    127 * (2 ^ i * 41 ^ j) - 1 ∈ ({83311} : Finset ℕ) ∨
      125000 ≤ 127 * (2 ^ i * 41 ^ j) - 1 := by
  apply parent_forms (i0 := 10) (i1 := 5) (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro i hi hp
    interval_cases i <;> norm_num at hp
  · intro i hi hp
    interval_cases i <;> first | decide | norm_num at hp

private theorem forms131071 : ∀ i j : ℕ, (131071 * (2 ^ i * 41 ^ j) - 1).Prime →
    131071 * (2 ^ i * 41 ^ j) - 1 ∈ (∅ : Finset ℕ) ∨
      4194271 ≤ 131071 * (2 ^ i * 41 ^ j) - 1 := by
  apply parent_forms (i0 := 5) (i1 := 0) (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro i hi hp
    interval_cases i <;> norm_num at hp
  · intro i hi hp
    omega

private theorem supplier83311_bound {p : ℕ} (hp : p.Prime) (hodd : p % 2 = 1)
    (hd : 83311 ∣ p + 1) : 499865 ≤ p := by
  by_contra! hsmall
  have heven : 2 ∣ p + 1 := Nat.dvd_of_mod_eq_zero (by clear * - hodd; omega)
  have hc : Nat.Coprime 2 83311 := Nat.prime_two.coprime_iff_not_dvd.mpr (by decide)
  obtain ⟨k, hk⟩ := hc.mul_dvd_of_dvd_of_dvd heven hd
  have hp' : p = 166621 ∨ p = 333243 := by
    norm_num at hk
    clear * - hk hsmall
    omega
  rcases hp' with rfl | rfl <;> norm_num at hp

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

private theorem forms13 : ∀ i j : ℕ, (13 * (2 ^ i * 41 ^ j) - 1).Prime →
    13 * (2 ^ i * 41 ^ j) - 1 ∈ ({103, 1663, 2131, 8527} : Finset ℕ) ∨
      13000 ≤ 13 * (2 ^ i * 41 ^ j) - 1 := by
  apply parent_forms (i0 := 10) (i1 := 5) (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro i hi hp
    interval_cases i <;> first | decide | norm_num at hp
  · intro i hi hp
    interval_cases i <;> first | decide | norm_num at hp

private theorem forms3361 : ∀ i j : ℕ, (3361 * (2 ^ i * 41 ^ j) - 1).Prime →
    3361 * (2 ^ i * 41 ^ j) - 1 ∈ (∅ : Finset ℕ) ∨
      853693 ≤ 3361 * (2 ^ i * 41 ^ j) - 1 := by
  apply parent_forms (i0 := 8) (i1 := 3) (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro i hi hp
    interval_cases i <;> norm_num at hp
  · intro i hi hp
    interval_cases i <;> norm_num at hp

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

private theorem leaves41 {L : Finset ℕ} (primeCase : ProductCase) (uses3301 : Bool)
    (hL : ∀ x ∈ L, x.Prime ∧ x ≠ 2) (hOmitted : omitted primeCase ∉ L)
    (hO163 : omitted primeCase ≠ 163) (hO3361 : omitted primeCase ≠ 3361)
    (hf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 41)
    (hβ : ∀ x ∈ L, 1 ≤ weight primeCase uses3301 x ∧ weight primeCase uses3301 x ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1)) :
    ∏ x ∈ L.filter (fun x => 41 ∣ x + 1), weight primeCase uses3301 x ≤ leafCap primeCase := by
  classical
  let Q := L.filter (fun x => 41 ∣ x + 1)
  let T : Finset ℕ := {163, 3361, 41983, 53791}
  let R := Q.filter (fun x => x ∉ T)
  have hfirst : ∀ k : ℕ, 1 ≤ k → k ≤ 13 → (2 ^ k * 41 - 1).Prime → 2 ^ k * 41 - 1 ∈ T := by
    intro k hk hk12 hp
    interval_cases k <;> first | decide | norm_num at hp
  have hsecond : ∀ k : ℕ, 1 ≤ k → k ≤ 10 → (2 ^ k * 41 ^ 2 - 1).Prime → 2 ^ k * 41 ^ 2 - 1 ∈ T := by
    intro k hk hk10 hp
    interval_cases k <;> first | decide | norm_num at hp
  have hthird : ∀ k : ℕ, 1 ≤ k → k ≤ 5 → ¬ (2 ^ k * 41 ^ 3 - 1).Prime := by
    intro k hk hk5 hp
    interval_cases k <;> norm_num at hp
  have htail : ∏ x ∈ R, (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ leafTail := by
    have h := zleaves_except_set (z := 41) (s := 13) (s2 := 10) (s3 := 5) (excluded := T) (by norm_num)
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
  have hT : ∀ x ∈ T, 1 ≤ cappedWeight primeCase uses3301 x := by
    intro x hx
    unfold cappedWeight omitWeight
    split
    · exact le_rfl
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> cases primeCase <;>
      norm_num [weight, b163, b1303, b3361, b41983]
  have hsame (x : ℕ) (hx : x ∈ L) : cappedWeight primeCase uses3301 x = weight primeCase uses3301 x := by
    exact if_neg (fun (eq : x = omitted primeCase) => hOmitted (eq ▸ hx))
  have hQheight : ∏ x ∈ Q, weight primeCase uses3301 x ≤
      (∏ x ∈ T, cappedWeight primeCase uses3301 x) * ∏ x ∈ R, weight primeCase uses3301 x := by
    rw [Finset.prod_congr rfl (fun x hx => (hsame x (Finset.mem_filter.mp hx).1).symm),
      Finset.prod_congr rfl (fun x hx => (hsame x (hR hx)).symm)]
    have hD : Disjoint T R := Finset.disjoint_left.mpr (fun x hx hr => (Finset.mem_filter.mp hr).2 hx)
    rw [← Finset.prod_union hD]
    exact Finset.prod_le_prod_of_subset_of_one_le hQ
      (fun x hx => by rw [hsame x (Finset.mem_filter.mp hx).1]; exact zero_le_one.trans (hβ x (Finset.mem_filter.mp hx).1).1)
      (fun x hx _ => (Finset.mem_union.mp hx).elim (hT x) (fun hr => by rw [hsame x (hR hr)]; exact (hβ x (hR hr)).1))
  have htW : ∏ x ∈ T, cappedWeight primeCase uses3301 x = b163 * b3361 primeCase *
      omitWeight 41983 primeCase b41983 * omitWeight 53791 primeCase (53792 / 53790) := by
    dsimp only [T]
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_singleton]
    simp only [cappedWeight, omitWeight, if_neg (Ne.symm hO163), if_neg (Ne.symm hO3361)]
    cases primeCase <;> norm_num [weight, b163, b1303, b3361, b41983]
  rw [htW] at hQheight
  unfold leafCap
  refine hQheight.trans (mul_le_mul_of_nonneg_left ?_ ?_)
  · exact (Finset.prod_le_prod (fun x hx => zero_le_one.trans (hβ x (hR hx)).1)
      (fun x hx => (hβ x (hR hx)).2)).trans htail
  · unfold omitWeight
    split <;> split <;> cases primeCase <;> norm_num [b163, b1303, b3361, b41983]

private theorem mersenne_bound {U : Finset ℕ} (primeCase : ProductCase) (uses3301 : Bool)
    (hp : ∀ p ∈ U, p.Prime) (hf : ∀ p ∈ U, ∃ k, p + 1 = 2 ^ k)
    (hOmitted : omitted primeCase ∉ U)
    (hO3 : omitted primeCase ≠ 3) (hO7 : omitted primeCase ≠ 7) (hO31 : omitted primeCase ≠ 31)
    (hO127 : omitted primeCase ≠ 127) (hO8191 : omitted primeCase ≠ 8191)
    (hb : ∀ p ∈ U, 1 ≤ weight primeCase uses3301 p ∧ weight primeCase uses3301 p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1)) :
    ∏ p ∈ U, weight primeCase uses3301 p ≤ (weight primeCase uses3301 3 * weight primeCase uses3301 7 * weight primeCase uses3301 31 * weight primeCase uses3301 127 * weight primeCase uses3301 8191) *
      mersenneTail primeCase := by
  classical
  let T : Finset ℕ := {3, 7, 31, 127, 8191, 131071}
  let R := U.filter (fun p => p ∉ T)
  have hR {p : ℕ} (hpR : p ∈ R) : p ∈ U := (Finset.mem_filter.mp hpR).1
  have hl : ∀ p ∈ R, 524287 ≤ p := by
    intro p hpR
    obtain ⟨hpU, hpT⟩ := Finset.mem_filter.mp hpR
    obtain ⟨k, hk⟩ := hf p hpU
    have hpP := hp p hpU
    have hplo : 8191 ≤ p := by
      by_contra! hlt
      apply hpT
      rcases mersenne_small hpP hk hlt with rfl | rfl | rfl | rfl <;> decide
    by_contra! hlt
    have hk13 : 13 ≤ k := by
      by_contra! hs
      have h2 : (2 : ℕ) ^ k ≤ 2 ^ 12 := Nat.pow_le_pow_right (by decide) (by omega)
      norm_num at h2
      omega
    have hk19 : k < 19 := by
      by_contra! hs
      have h2 : (2 : ℕ) ^ 19 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hs
      norm_num at h2
      omega
    have hpeq : p = 2 ^ k - 1 := by rw [← hk, Nat.add_sub_cancel]
    interval_cases k <;> rw [hpeq] at hpT hpP <;> first | exact hpT (by decide) | norm_num at hpP
  have hgap : ∀ p ∈ R, ∀ q ∈ R, p < q → 2 * p + 1 ≤ q := by
    intro p hpR q hqR hpq
    obtain ⟨i, hi⟩ := hf p (hR hpR)
    obtain ⟨j, hj⟩ := hf q (hR hqR)
    have hij : i < j := by
      by_contra! h
      have := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) h
      omega
    have hpow : (2 : ℕ) ^ (i + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_succ] at hpow
    omega
  have htail : ∏ p ∈ R, weight primeCase uses3301 p ≤ (131072 / 131071 : ℚ) := by
    refine (Finset.prod_le_prod (fun p hpR => zero_le_one.trans (hb p (hR hpR)).1)
      (fun p hpR => (hb p (hR hpR)).2)).trans ?_
    have ht := tail_bound R.card R 524287 rfl (by decide) hl hgap
    norm_num at ht ⊢
    exact ht
  have hsub : U ⊆ T ∪ R := by
    intro p hpU
    by_cases hin : p ∈ T
    · exact Finset.mem_union_left _ hin
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hpU, hin⟩)
  have hT : ∀ p ∈ T, 1 ≤ cappedWeight primeCase uses3301 p := by
    intro p hpT
    unfold cappedWeight omitWeight
    split
    · exact le_rfl
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hpT
    rcases hpT with rfl | rfl | rfl | rfl | rfl | rfl <;>
      cases uses3301 <;> cases primeCase <;>
        norm_num [weight, b7, b13, b127, b83311, b131071, b3301, b26407, b52813, b8191, b16381, b8527, b17053]
    all_goals split <;> norm_num
  have hsame (p : ℕ) (hpU : p ∈ U) : cappedWeight primeCase uses3301 p = weight primeCase uses3301 p := by
    exact if_neg (fun (eq : p = omitted primeCase) => hOmitted (eq ▸ hpU))
  have hprod : ∏ p ∈ U, weight primeCase uses3301 p ≤
      (∏ p ∈ T, cappedWeight primeCase uses3301 p) * ∏ p ∈ R, weight primeCase uses3301 p := by
    rw [Finset.prod_congr rfl (fun p hpU => (hsame p hpU).symm),
      Finset.prod_congr rfl (fun p hpR => (hsame p (hR hpR)).symm)]
    have hd : Disjoint T R := Finset.disjoint_left.mpr (fun p hpT hpR => (Finset.mem_filter.mp hpR).2 hpT)
    rw [← Finset.prod_union hd]
    exact Finset.prod_le_prod_of_subset_of_one_le hsub
      (fun p hpU => by rw [hsame p hpU]; exact zero_le_one.trans (hb p hpU).1)
      (fun p hpTR _ => (Finset.mem_union.mp hpTR).elim (hT p) (fun hpR => by rw [hsame p (hR hpR)]; exact (hb p (hR hpR)).1))
  have htprod : ∏ p ∈ T, cappedWeight primeCase uses3301 p =
      (weight primeCase uses3301 3 * weight primeCase uses3301 7 * weight primeCase uses3301 31 *
        weight primeCase uses3301 127 * weight primeCase uses3301 8191) *
        omitWeight 131071 primeCase (b131071 primeCase) := by
    dsimp only [T]
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_singleton]
    simp only [cappedWeight, omitWeight, if_neg (Ne.symm hO3), if_neg (Ne.symm hO7),
      if_neg (Ne.symm hO31), if_neg (Ne.symm hO127), if_neg (Ne.symm hO8191),
      show weight primeCase uses3301 131071 = b131071 primeCase by norm_num [weight]]
    ring
  have h0 : 0 ≤ ∏ p ∈ T, cappedWeight primeCase uses3301 p := Finset.prod_nonneg (fun p hpT => zero_le_one.trans (hT p hpT))
  exact hprod.trans ((mul_le_mul_of_nonneg_left htail h0).trans (le_of_eq (by rw [htprod, mul_assoc, mersenneTail])))

private theorem forms3301 : ∀ i j : ℕ, (3301 * (2 ^ i * 41 ^ j) - 1).Prime →
    3301 * (2 ^ i * 41 ^ j) - 1 ∈ ({26407} : Finset ℕ) ∨
      100000 ≤ 3301 * (2 ^ i * 41 ^ j) - 1 := by
  apply parent_forms (i0 := 5) (i1 := 0) (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro i hi hp
    interval_cases i <;> first | decide | norm_num at hp
  · intro i hi hp
    omega

private theorem forms26407 : ∀ i j : ℕ, (26407 * (2 ^ i * 41 ^ j) - 1).Prime →
    26407 * (2 ^ i * 41 ^ j) - 1 ∈ ({52813} : Finset ℕ) ∨
      300000 ≤ 26407 * (2 ^ i * 41 ^ j) - 1 := by
  apply parent_forms (i0 := 4) (i1 := 0) (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro i hi hp
    interval_cases i <;> first | decide | norm_num at hp
  · intro i hi hp
    omega

private theorem forms52813 : ∀ i j : ℕ, (52813 * (2 ^ i * 41 ^ j) - 1).Prime →
    52813 * (2 ^ i * 41 ^ j) - 1 ∈ (∅ : Finset ℕ) ∨
      400000 ≤ 52813 * (2 ^ i * 41 ^ j) - 1 := by
  apply parent_forms (i0 := 3) (i1 := 0) (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro i hi hp
    interval_cases i <;> norm_num at hp
  · intro i hi hp
    omega

private theorem no_127_of_small_source_of_13 {p : ℕ} (hpp : p.Prime) (ho : p % 2 = 1)
    (hd : 13 ∣ p + 1) (hn3301 : p ≠ 3301) (hs : p < 13000) : ¬ 127 ∣ p + 1 := by
  intro h127
  have h2 : 2 ∣ p + 1 := Nat.dvd_of_mod_eq_zero (by clear * - ho; omega)
  have hcop : Nat.Coprime 13 127 := (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by decide)
  have hc2 : Nat.Coprime 2 (13 * 127) := Nat.prime_two.coprime_iff_not_dvd.mpr (by decide)
  have hprod : 3302 ∣ p + 1 := hc2.mul_dvd_of_dvd_of_dvd h2 (hcop.mul_dvd_of_dvd_of_dvd hd h127)
  obtain ⟨k, hk⟩ := hprod
  have heq : p = 6603 ∨ p = 9905 := by clear * - hk hn3301 hs; omega
  rcases heq with rfl | rfl <;> norm_num at hpp

private theorem forms8191 : ∀ i j : ℕ, (8191 * (2 ^ i * 41 ^ j) - 1).Prime →
    8191 * (2 ^ i * 41 ^ j) - 1 ∈ ({16381} : Finset ℕ) ∨
      262111 ≤ 8191 * (2 ^ i * 41 ^ j) - 1 := by
  apply parent_forms (i0 := 5) (i1 := 0) (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro i hi hp
    interval_cases i <;> first | decide | norm_num at hp
  · intro i hi hp
    omega

private theorem forms16381 : ∀ i j : ℕ, (16381 * (2 ^ i * 41 ^ j) - 1).Prime →
    16381 * (2 ^ i * 41 ^ j) - 1 ∈ (∅ : Finset ℕ) ∨
      2686483 ≤ 16381 * (2 ^ i * 41 ^ j) - 1 := by
  apply parent_forms (i0 := 8) (i1 := 2) (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro i hi hp
    interval_cases i <;> norm_num at hp
  · intro i hi hp
    interval_cases i <;> norm_num at hp

private theorem forms8527 : ∀ i j : ℕ, (8527 * (2 ^ i * 41 ^ j) - 1).Prime →
    8527 * (2 ^ i * 41 ^ j) - 1 ∈ ({17053} : Finset ℕ) ∨
      272863 ≤ 8527 * (2 ^ i * 41 ^ j) - 1 := by
  apply parent_forms (i0 := 5) (i1 := 0) (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro i hi hp
    interval_cases i <;> first | decide | norm_num at hp
  · intro i hi hp
    omega

private theorem excludes_configuration {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 41 ∉ P)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h163 : 163 ∈ P) (hn103 : 103 ∉ P)
    (h1303 : 1303 ∈ P) (hn2131 : 2131 ∉ P) (primeCase : ProductCase) (uses3301 : Bool)
    (hprimes : allowed P primeCase)
    (hcase : if uses3301 then 3301 ∈ P else 3301 ∉ P) : False := by
  classical
  have hz : Nat.Prime 41 := by norm_num
  obtain ⟨h3, h5, h5no, h3src⟩ := setup5 hP hz (by decide) E hm4
  have hK : ∀ c : ℕ, c.Prime → c ∣ 41 ^ e → c ∈ ({41} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨F1, _, F3, _, _, F6, _, _⟩ := facts hP hK E
  have h13 := OMA.Erdos1052H2Frontier.thirteen_mem_of_large_balance
    (Or.inr (Or.inl rfl)) hP hzP E hm4 hm (by omega)
  have h7 := F1 7 (by decide) (by decide) (by decide) 13 h13 (by decide)
  have hn31 : 31 ∉ P := fun h31 => kill_7_13_31 hP hz E h3 h5 h7 h13 h31
  let S : Finset ℕ := {3, 5, 7, 13, 127, 163, 1303}
  have hS : S ⊆ P := by
    intro p hp
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hcap : (2 : ℚ) ≤ (1 + 1 / (1285 : ℚ)) * ∏ q ∈ S, (1 + 1 / (q : ℚ)) := by
    norm_num [S, Finset.prod_insert, Finset.prod_singleton]
  have hcut := OMA.Erdos1052Z83.lower_prod_cutoff hP hz E hS hcap
  have hOmit (ht : primeCase = .no8191) : 3361 ∈ P ∧ 8191 ∉ P := by simpa [ht, allowed] using hprimes
  have hKeep (hf : primeCase = .no3361) : 3361 ∉ P ∧ 1663 ∉ P := by simpa [hf, allowed] using hprimes
  have hFar13 (hf : primeCase = .far13) : 3361 ∈ P ∧ 3301 ∉ P ∧ 8527 ∉ P := by
    simpa [hf, allowed] using hprimes
  have hNo17053 (hf : primeCase = .no17053) : 3361 ∈ P ∧ 8527 ∈ P ∧ 17053 ∉ P := by
    simpa [hf, allowed] using hprimes
  have hComp {q : ℕ} (hc : primeCase = .completion q) : 3361 ∈ P ∧ 8527 ∈ P ∧ 17053 ∈ P ∧
      q ∈ ({0, 16381, 41983, 53791, 131071} : Finset ℕ) ∧ q ∉ P := by
    simpa [hc, allowed] using hprimes
  have hOmitted : omitted primeCase ∉ P := by
    cases primeCase
    all_goals first | exact (hComp rfl).2.2.2.2 | exact fun hp => (by decide : ¬ Nat.Prime 0) (hP 0 hp).1
  have hOmitNe (j : ℕ) (hj : j ≠ 0) (hj' : j ∉ ({0, 16381, 41983, 53791, 131071} : Finset ℕ)) :
      omitted primeCase ≠ j := by
    cases primeCase
    all_goals first | exact fun heq => hj' (heq ▸ (hComp rfl).2.2.2.1) | exact Ne.symm hj
  have no1663 (h3361 : 3361 ∈ P) : 1663 ∉ P := by
    have hcap3361 : (2 : ℚ) ≤ (1 + 1 / (2082 : ℚ)) * ∏ q ∈ insert 3361 S, (1 + 1 / (q : ℚ)) := by
      norm_num [S, Finset.prod_insert, Finset.prod_singleton]
    have hcut3361 := OMA.Erdos1052Z83.lower_prod_cutoff hP hz E
      (Finset.insert_subset h3361 hS) hcap3361
    exact fun hp => (by decide : ¬ 2082 < 1663) (hcut3361 1663 hp (by decide))
  have hn1663 : 1663 ∉ P := by
    cases primeCase
    · exact no1663 (hOmit rfl).1
    · exact (hKeep rfl).2
    · exact no1663 (hFar13 rfl).1
    · exact no1663 (hNo17053 rfl).1
    · exact no1663 (hComp rfl).1
  obtain ⟨s, hs, hds, hsmin⟩ := OMA.Erdos1052Z41Branch1303.source_at_least_166783
    hP hzP E hm4 hm he h127 h163 hn103
  have hNear (ht : uses3301 = true) : 3301 ∈ P := by simpa [ht] using hcase
  have hFar (hf : uses3301 = false) : 3301 ∉ P := by simpa [hf] using hcase
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ weight primeCase uses3301 p ∧
      weight primeCase uses3301 p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    exact weight_bounds primeCase uses3301 (hP p hp).1.two_le (fun eq => hn31 (eq ▸ hp))
      (fun ht eq => (hOmit ht).2 (eq ▸ hp)) (fun hf eq => (hKeep hf).1 (eq ▸ hp))
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({41} : Finset ℕ) → q ∣ p + 1 → c ≤ q) →
      weight primeCase uses3301 c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) →
      (1 + 1 / (c : ℚ)) * weight primeCase uses3301 p ≤ weight primeCase uses3301 c := by
    intro p hp c hc hd hl hne
    have hpp := (hP p hp).1
    have hodd := hpp.eq_two_or_odd.resolve_left (hP p hp).2
    have hwp := (hBd p hp).2
    have hsq {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hq41 : q ≠ 41) :=
      F6 q hq hq2 (Finset.notMem_singleton.mpr hq41) p hp
    by_cases h3' : c = 3
    · subst c
      rw [h3src p hp hd]
      norm_num [weight]
    by_cases h5' : c = 5
    · subst c
      exact (h5no p hp hd).elim
    by_cases h7' : c = 7
    · subst c
      rcases nx7 (z := 41) (by decide) hpp hd
        (hsq (by norm_num) (by decide) (by decide)) hl with rfl | hfar
      · norm_num [weight, b7]
      · exact far_step (c := 7) (N := 181) (by decide) hfar hwp
          (by cases uses3301 <;> cases primeCase <;> norm_num [weight, b7, b13, b3301, b26407, b52813, b8527, b17053])
    by_cases h13' : c = 13
    · subst c
      by_cases hmode : primeCase = .no17053
      · subst primeCase
        rw [F3 13 (by norm_num) (by decide) (by decide) p hp 8527 (hNo17053 rfl).2.1 hd (by decide)]
        norm_num [weight, b13]
      by_cases hmode' : ∃ q, primeCase = .completion q
      · obtain ⟨q, rfl⟩ := hmode'
        rw [F3 13 (by norm_num) (by decide) (by decide) p hp 8527 (hComp rfl).2.1 hd (by decide)]
        norm_num [weight, b13]
      cases uses3301
      · have hcases : p = 8527 ∨ 13000 ≤ p := by
          by_contra! hsmall
          obtain ⟨hn8527, hsmall⟩ := hsmall
          have hpn : p ≠ 3301 := fun eq => hFar rfl (eq ▸ hp)
          have hn127 := no_127_of_small_source_of_13 hpp hodd hd hpn hsmall
          have hr (r : ℕ) (hpr : r.Prime) (hr2 : r ≠ 2) (hr41 : r ≠ 41) (hr13 : r ≠ 13)
              (hrd : r ∣ p + 1) : 501 ≤ r := by
            by_contra! hlt
            have hrP := F1 r hpr hr2 (Finset.notMem_singleton.mpr hr41) p hp hrd
            have hrS : r ∈ S := by
              by_contra hn
              have hs : r ≤ 1285 := by clear * - hlt; omega
              exact (not_lt_of_ge hs) (hcut r hrP hn)
            simp only [S, Finset.mem_insert, Finset.mem_singleton] at hrS
            rcases hrS with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · rw [h3src p hp hrd] at hd
              exact (by decide : ¬ 13 ∣ 5 + 1) hd
            · exact h5no p hp hrd
            · rw [F3 7 (by decide) (by decide) (by decide) p hp 13 h13 hrd (by decide)] at hd
              exact (by decide : ¬ 13 ∣ 13 + 1) hd
            · exact hr13 rfl
            · exact hn127 hrd
            · rw [F3 163 (by norm_num) (by decide) (by decide) p hp 1303 h1303 hrd (by decide)] at hd
              exact (by decide : ¬ 13 ∣ 1303 + 1) hd
            · exact (by decide : ¬ (1303 : ℕ) < 501) hlt
          rcases kept_parent_form_above (N := 501) (by norm_num : Nat.Prime 13) (by decide) hd
            (hsq (by norm_num) (by decide) (by decide)) hodd hr with ⟨i, j, heq⟩ | hlarge
          · have hpEq : p = 13 * (2 ^ i * 41 ^ j) - 1 := by rw [← heq, Nat.add_sub_cancel]
            rcases forms13 i j (hpEq ▸ hpp) with hNear | hFar
            · rw [← hpEq] at hNear
              simp only [Finset.mem_insert, Finset.mem_singleton] at hNear
              rcases hNear with rfl | rfl | rfl | rfl
              · exact hn103 hp
              · exact hn1663 hp
              · exact hn2131 hp
              · exact hn8527 rfl
            · rw [← hpEq] at hFar
              exact (not_le_of_gt hsmall) hFar
          · clear * - hsmall hlarge
            omega
        have hfar : 7000 ≤ p := hcases.elim (fun h => h ▸ (by decide : 7000 ≤ 8527))
          (fun h => (by decide : 7000 ≤ 13000).trans h)
        cases primeCase
        · exact far_step (c := 13) (N := 7000) (by decide) hfar hwp (by norm_num [weight, b13])
        · exact far_step (c := 13) (N := 7000) (by decide) hfar hwp (by norm_num [weight, b13])
        · have hfar' := hcases.resolve_left (fun eq => (hFar13 rfl).2.2 (eq ▸ hp))
          exact far_step (c := 13) (N := 13000) (by decide) hfar' hwp (by norm_num [weight, b13])
        · exact (hmode rfl).elim
        · exact (hmode' ⟨_, rfl⟩).elim
      · rw [F3 13 (by norm_num) (by decide) (by decide) p hp 3301 (hNear rfl) hd (by decide)]
        cases primeCase <;> first | exact (hmode rfl).elim | exact (hmode' ⟨_, rfl⟩).elim | norm_num [weight, b13]
    by_cases h127' : c = 127
    · subst c
      cases uses3301
      · by_cases hComplete : ∃ q, primeCase = .completion q
        · obtain ⟨q, rfl⟩ := hComplete
          have hother (r : ℕ) (hpr : r.Prime) (hr2 : r ≠ 2) (hr41 : r ≠ 41) (hr127 : r ≠ 127)
              (hrd : r ∣ p + 1) : 493 ≤ r := by
            by_contra! hrsm
            have hrlo := hl r hpr hr2 (Finset.notMem_singleton.mpr hr41) hrd
            have hrP := F1 r hpr hr2 (Finset.notMem_singleton.mpr hr41) p hp hrd
            by_cases hr163 : r = 163
            · subst r
              rw [F3 163 (by norm_num) (by decide) (by decide) p hp 1303 h1303 hrd (by decide)] at hd
              exact (by decide : ¬ 127 ∣ 1303 + 1) hd
            have hrS : r ∉ S := by simp [S]; omega
            have hrBound := hcut r hrP hrS
            exact (not_lt_of_ge (show r ≤ 1285 by clear * - hrsm; omega)) hrBound
          rcases kept_parent_form_above (N := 493) (by norm_num : Nat.Prime 127) (by decide) hd
              (hsq (by norm_num) (by decide) (by decide)) hodd hother with ⟨i, j, hEq⟩ | hbound
          · have hnum : p = 127 * (2 ^ i * 41 ^ j) - 1 := by rw [← hEq, Nat.add_sub_cancel]
            rcases forms127_refined i j (hnum ▸ hpp) with hnear | hfar
            · have hpEq : p = 83311 := hnum.trans (Finset.mem_singleton.mp hnear)
              rw [hpEq]
              norm_num [weight, b127]
            · exact far_step (c := 127) (N := 125000) (by decide) (hnum ▸ hfar) hwp
                (by norm_num [weight, b127, b83311])
          · have hfar : 125000 ≤ p := by clear * - hbound; omega
            exact far_step (c := 127) (N := 125000) (by decide) hfar hwp (by norm_num [weight, b127, b83311])
        have hfar := supplier127_bound hpp hodd hd
          (hsq (by norm_num) (by decide) (by decide)) hl (by
            intro r hpr hlow hhigh hr163 hrd
            have hrP := F1 r hpr (by omega) (Finset.notMem_singleton.mpr (by omega)) p hp hrd
            have hrBound := hcut r hrP (by simp [S]; omega)
            have hs : r ≤ 1285 := by clear * - hhigh; omega
            exact (not_lt_of_ge hs) hrBound)
        exact far_step (c := 127) (N := 83311) (by decide) hfar hwp (by
          cases primeCase <;> first | exact (hComplete ⟨_, rfl⟩).elim | norm_num [weight, b127])
      · have heq := F3 127 (by norm_num) (by decide) (by decide) p hp 3301 (hNear rfl) hd (by decide)
        subst p
        exact ((by decide : ¬ (127 : ℕ) ≤ 13) (hl 13 (by norm_num) (by decide) (by decide) (by decide))).elim
    by_cases h163' : c = 163
    · subst c
      rw [F3 163 (by norm_num) (by decide) (by decide) p hp 1303 h1303 hd (by decide)]
      norm_num [weight, b163]
    by_cases h1303' : c = 1303
    · subst c
      have heq := F3 1303 (by norm_num) (by decide) (by decide) p hp s hs hd hds
      have hfar : 166783 ≤ p := heq ▸ hsmin
      exact far_step (c := 1303) (N := 166783) (by decide) hfar hwp (by norm_num [weight, b1303])
    by_cases h3301' : c = 3301
    · subst c
      rcases kept_parent_cases hpp hodd (by norm_num) (by decide) hd
          (hsq (by norm_num) (by decide) (by decide)) hl (by decide) forms3301 with hnear | hfar
      · rw [Finset.mem_singleton.mp hnear]
        norm_num [weight, b3301]
      · exact far_step (c := 3301) (N := 100000) (by decide) hfar hwp (by norm_num [weight, b3301, b26407, b52813])
    by_cases h3361' : c = 3361
    · subst c
      have hfar : 853693 ≤ p :=
        (kept_parent_cases hpp hodd (by norm_num) (by decide) hd
          (hsq (by norm_num) (by decide) (by decide)) hl (by decide) forms3361).resolve_left (by simp)
      cases primeCase
      · exact far_step (c := 3361) (N := 853693) (by decide) hfar hwp (by norm_num [weight, b3361])
      · exact ((hKeep rfl).1 hc).elim
      · exact far_step (c := 3361) (N := 853693) (by decide) hfar hwp (by norm_num [weight, b3361])
      · exact far_step (c := 3361) (N := 853693) (by decide) hfar hwp (by norm_num [weight, b3361])
      · exact far_step (c := 3361) (N := 853693) (by decide) hfar hwp (by norm_num [weight, b3361])
    by_cases h8527' : c = 8527
    · subst c
      cases primeCase
      · exact (hne (by norm_num [weight, b8527])).elim
      · exact (hne (by norm_num [weight, b8527])).elim
      · exact (hne (by norm_num [weight, b8527])).elim
      · rcases kept_parent_cases hpp hodd (by norm_num) (by decide) hd
            (hsq (by norm_num) (by decide) (by decide)) hl (by decide) forms8527 with hnear | hfar
        · rw [Finset.mem_singleton.mp hnear] at hp
          exact ((hNo17053 rfl).2.2 hp).elim
        · exact far_step (c := 8527) (N := 272863) (by decide) hfar hwp (by norm_num [weight, b8527])
      · rw [F3 8527 (by norm_num) (by decide) (by decide) p hp 17053 (hComp rfl).2.2.1 hd (by decide)]
        norm_num [weight, b8527]
    by_cases h17053' : c = 17053
    · subst c
      by_cases hex : ∃ q, primeCase = .completion q
      · obtain ⟨q, rfl⟩ := hex
        have hfar := OMA.Erdos1052Z41Source17053.simple_source_bound hP hzP E hm4 hm he h127 h163 hn103
          (hComp rfl).2.1 hp hd
        exact far_step (c := 17053) (N := 11186767) (by decide) hfar hwp (by norm_num [weight, b17053])
      exact (hne (by cases primeCase <;> first | exact (hex ⟨_, rfl⟩).elim | norm_num [weight, b17053])).elim
    by_cases h16381' : c = 16381
    · subst c
      have hfar : 2686483 ≤ p :=
        (kept_parent_cases hpp hodd (by norm_num) (by decide) hd
          (hsq (by norm_num) (by decide) (by decide)) hl (by decide) forms16381).resolve_left (by simp)
      exact far_step (c := 16381) (N := 2686483) (by decide) hfar hwp (by norm_num [weight, b16381])
    by_cases h26407' : c = 26407
    · subst c
      rcases kept_parent_cases hpp hodd (by norm_num) (by decide) hd
          (hsq (by norm_num) (by decide) (by decide)) hl (by decide) forms26407 with hnear | hfar
      · rw [Finset.mem_singleton.mp hnear]
        norm_num [weight, b26407]
      · exact far_step (c := 26407) (N := 300000) (by decide) hfar hwp (by norm_num [weight, b26407, b52813])
    by_cases h41983' : c = 41983
    · subst c
      rcases kept_parent_cases hpp hodd (by norm_num) (by decide) hd
          (hsq (by norm_num) (by decide) (by decide)) hl (by decide) forms41983 with hnear | hfar
      · simp at hnear
      · exact far_step (c := 41983) (N := 2000000) (by decide) hfar hwp (by norm_num [weight, b41983])
    by_cases h52813' : c = 52813
    · subst c
      rcases kept_parent_cases hpp hodd (by norm_num) (by decide) hd
          (hsq (by norm_num) (by decide) (by decide)) hl (by decide) forms52813 with hnear | hfar
      · simp at hnear
      · exact far_step (c := 52813) (N := 400000) (by decide) hfar hwp (by norm_num [weight, b52813])
    by_cases h83311' : c = 83311
    · subst c
      by_cases hComplete : ∃ q, primeCase = .completion q
      · obtain ⟨q, rfl⟩ := hComplete
        exact far_step (c := 83311) (N := 499865) (by decide) (supplier83311_bound hpp hodd hd) hwp
          (by norm_num [weight, b83311])
      exact (hne (by cases primeCase <;> first | exact (hComplete ⟨_, rfl⟩).elim | norm_num [weight])).elim
    by_cases h131071' : c = 131071
    · subst c
      by_cases hComplete : ∃ q, primeCase = .completion q
      · obtain ⟨q, rfl⟩ := hComplete
        have hfar : 4194271 ≤ p :=
          (kept_parent_cases hpp hodd (by norm_num) (by decide) hd
            (hsq (by norm_num) (by decide) (by decide)) hl (by decide) forms131071).resolve_left (by simp)
        exact far_step (c := 131071) (N := 4194271) (by decide) hfar hwp (by norm_num [weight, b131071])
      exact (hne (by cases primeCase <;> first | exact (hComplete ⟨_, rfl⟩).elim | norm_num [weight, b131071])).elim
    have h31 : c ≠ 31 := fun eq => hn31 (eq ▸ hc)
    by_cases h8191 : c = 8191
    · subst c
      cases primeCase
      · exact ((hOmit rfl).2 hc).elim
      · exact (hne (by norm_num [weight, b8191])).elim
      · rcases kept_parent_cases hpp hodd (by norm_num) (by decide) hd
            (hsq (by norm_num) (by decide) (by decide)) hl (by decide) forms8191 with hnear | hfar
        · rw [Finset.mem_singleton.mp hnear]
          norm_num [weight, b8191]
        · exact far_step (c := 8191) (N := 262111) (by decide) hfar hwp
            (by norm_num [weight, b8191, b16381, b8527])
      · rcases kept_parent_cases hpp hodd (by norm_num) (by decide) hd
            (hsq (by norm_num) (by decide) (by decide)) hl (by decide) forms8191 with hnear | hfar
        · rw [Finset.mem_singleton.mp hnear]
          norm_num [weight, b8191]
        · exact far_step (c := 8191) (N := 262111) (by decide) hfar hwp
            (by norm_num [weight, b8191, b16381, b8527])
      · rename_i q
        by_cases hq : q = 16381
        · subst q
          have hfar := (kept_parent_cases hpp hodd (by norm_num) (by decide) hd
            (hsq (by norm_num) (by decide) (by decide)) hl (by decide) forms8191).resolve_left
            (fun hn => (hComp rfl).2.2.2.2 ((Finset.mem_singleton.mp hn) ▸ hp))
          exact far_step (c := 8191) (N := 262111) (by decide) hfar hwp (by norm_num [weight, b8191])
        rcases kept_parent_cases hpp hodd (by norm_num) (by decide) hd
            (hsq (by norm_num) (by decide) (by decide)) hl (by decide) forms8191 with hnear | hfar
        · rw [Finset.mem_singleton.mp hnear]
          norm_num [weight, b8191, hq]
        · exact far_step (c := 8191) (N := 262111) (by decide) hfar hwp
            (by norm_num [weight, b8191, b16381, hq])
    exact (hne (by simp [weight, h3', h5', h7', h13', h31, h127', h163', h1303', h3301', h3361',
      h8191, h8527', h16381', h17053', h26407', h41983', h52813', h83311', h131071'])).elim
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen hP hK (by positivity) E (weight primeCase uses3301) hBd h4
  have hL := fun x hx => hP x (hLP hx)
  have hf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 41 :=
    fun x hx c hc h2 hd => Finset.mem_singleton.mp (hLleaf x hx c hc h2 hd)
  have hβ : ∀ x ∈ L, 1 ≤ weight primeCase uses3301 x ∧
      weight primeCase uses3301 x ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := by
    intro x hx
    obtain ⟨h1, h2⟩ := hBd x (hLP hx)
    have hp : (0 : ℚ) ≤ 1 / (x : ℚ) := by positivity
    exact ⟨by linarith, h2⟩
  let C := (weight primeCase uses3301 3 * weight primeCase uses3301 7 * weight primeCase uses3301 31 *
    weight primeCase uses3301 127 * weight primeCase uses3301 8191) * mersenneTail primeCase
  let U := L.filter (fun x => ¬ 41 ∣ x + 1)
  have hM : ∏ x ∈ U, weight primeCase uses3301 x ≤ C := by
    refine mersenne_bound primeCase uses3301 (fun x hx => (hL x (Finset.mem_filter.mp hx).1).1)
      (fun x hx => ?_) (fun hx => hOmitted (hLP (Finset.mem_filter.mp hx).1))
      (hOmitNe _ (by decide) (by decide)) (hOmitNe _ (by decide) (by decide))
      (hOmitNe _ (by decide) (by decide)) (hOmitNe _ (by decide) (by decide))
      (hOmitNe _ (by decide) (by decide)) (fun x hx => hβ x (Finset.mem_filter.mp hx).1)
    obtain ⟨hLx, hnx⟩ := Finset.mem_filter.mp hx
    exact two_pow_of_no_odd_prime (fun c hc h2 hd => hnx (hf x hLx c hc h2 hd ▸ hd))
  have hZ : ∏ x ∈ L.filter (fun x => 41 ∣ x + 1), weight primeCase uses3301 x ≤ leafCap primeCase :=
    leaves41 primeCase uses3301 hL (fun hx => hOmitted (hLP hx))
      (hOmitNe _ (by decide) (by decide)) (hOmitNe _ (by decide) (by decide)) hf hβ
  have hC0 : 0 ≤ C := by
    cases uses3301 <;> cases primeCase <;>
      norm_num [C, weight, b7, b13, b3301, b26407, b52813, b127, b83311, b131071, b8191, b16381, b8527, b17053,
        mersenneTail, omitWeight, omitted]
    all_goals split <;> split <;> norm_num
  have hX : ∏ x ∈ L, weight primeCase uses3301 x ≤ C * leafCap primeCase := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 41 ∣ x + 1), mul_comm]
    exact mul_le_mul hM hZ (Finset.prod_nonneg fun x hx =>
      zero_le_one.trans (hβ x (Finset.mem_filter.mp hx).1).1) hC0
  have hnum : (1 + 1 / (2 : ℚ) ^ 22) * (((1 + 41 ^ 32 : ℕ) : ℚ) / ((41 ^ 32 : ℕ) : ℚ)) *
      (C * leafCap primeCase) < 2 := by
    cases uses3301 <;> cases primeCase <;> first
    | exact ((hFar13 rfl).2.1 (hNear rfl)).elim
    | (have hq := (hComp rfl).2.2.2.1
       simp only [Finset.mem_insert, Finset.mem_singleton] at hq
       rcases hq with rfl | rfl | rfl | rfl | rfl <;>
         norm_num [C, weight, b7, b13, b3301, b26407, b52813, b127, b83311, b131071, leafCap, leafTail, b163,
           b1303, b3361, b41983, b8191, b16381, b8527, b17053, mersenneTail, omitWeight, omitted])
    | norm_num [C, weight, b7, b13, b3301, b26407, b52813, b127, b83311, b131071, leafCap, leafTail, b163,
        b1303, b3361, b41983, b8191, b16381, b8527, b17053, mersenneTail, omitWeight, omitted]
  apply table_close hm ?_ (by positivity) (kk_le (by decide : 1 ≤ (41 : ℕ)) (le_refl 41) he) hC0
    (by unfold leafCap omitWeight
        split <;> split <;> cases primeCase <;> norm_num [leafTail, b163, b1303, b3361, b41983])
    (le_refl (leafCap primeCase)) hnum
  exact hmain.trans (mul_le_mul_of_nonneg_left hX (by positivity))

/-- The large H2 balance for z = 41 forces at least one of 2131 and 8191. -/
theorem requires_2131_or_8191 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 41 ∉ P)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h163 : 163 ∈ P) (hn103 : 103 ∉ P) : 2131 ∈ P ∨ 8191 ∈ P := by
  by_contra! hmissing
  obtain ⟨hn2131, hn8191⟩ := hmissing
  have h1303 := OMA.Erdos1052Z41Requires1303.requires_1303 hP hzP E hm4 hm he h127 h163 hn103
  have h3361 := ((OMA.Erdos1052Z41Branch1303.requires_2131_3361_or_8191 hP hzP E hm4 hm he
    h127 h163 hn103 h1303).resolve_left hn2131).resolve_right hn8191
  by_cases h3301 : 3301 ∈ P
  · exact excludes_configuration hP hzP E hm4 hm he h127 h163 hn103 h1303 hn2131 .no8191 true ⟨h3361, hn8191⟩ h3301
  · exact excludes_configuration hP hzP E hm4 hm he h127 h163 hn103 h1303 hn2131 .no8191 false ⟨h3361, hn8191⟩ h3301

/-- In the large H2 case for z = 41, either 2131 or 8191 divides n. -/
theorem divisors_2131_or_8191_of_large_h2 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 41)
    (he : n.factorization 41 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) : 2131 ∣ n ∨ 8191 ∣ n := by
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
  have hchoice := requires_2131_or_8191 hP hzP E h4 (by omega) he32
    (mem_of_dvd 127 (by norm_num) (by decide) (by decide) hd127)
    (mem_of_dvd 163 (by norm_num) (by decide) (by decide) hd163) (fun hp => hd103 (dvd_of_mem 103 hp))
  exact hchoice.imp (dvd_of_mem 2131) (dvd_of_mem 8191)

/-- In the absence of 2131, precisely one of 1663 and 3361 occurs. -/
theorem alternatives_without_2131 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 41 ∉ P)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h163 : 163 ∈ P) (hn103 : 103 ∉ P) (hn2131 : 2131 ∉ P) :
    (1663 ∈ P ∧ 3361 ∉ P) ∨ (3361 ∈ P ∧ 1663 ∉ P) := by
  by_cases h1663 : 1663 ∈ P
  · have hcut := (OMA.Erdos1052Z41Branch1303.consequences_of_1663
      hP hzP E hm4 hm he h127 h163 hn103 h1663).2
    exact Or.inl ⟨h1663, fun hp => (by decide : ¬ 18383 ≤ 3361) (hcut _ hp (by decide))⟩
  by_cases h3361 : 3361 ∈ P
  · exact Or.inr ⟨h3361, h1663⟩
  exfalso
  have h1303 := OMA.Erdos1052Z41Requires1303.requires_1303 hP hzP E hm4 hm he h127 h163 hn103
  by_cases h3301 : 3301 ∈ P
  · exact excludes_configuration hP hzP E hm4 hm he h127 h163 hn103 h1303 hn2131 .no3361 true ⟨h3361, h1663⟩ h3301
  · exact excludes_configuration hP hzP E hm4 hm he h127 h163 hn103 h1303 hn2131 .no3361 false ⟨h3361, h1663⟩ h3301

/-- If 2131 is absent in the large H2 case, 8191 and exactly one of 1663 and 3361 divide n. -/
theorem divisors_without_2131_of_large_h2 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 41)
    (he : n.factorization 41 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) (hn2131 : ¬ 2131 ∣ n) :
    8191 ∣ n ∧ ((1663 ∣ n ∧ ¬ 3361 ∣ n) ∨ (3361 ∣ n ∧ ¬ 1663 ∣ n)) := by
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
  refine ⟨(divisors_2131_or_8191_of_large_h2 h hS he h4 ha).resolve_left hn2131, ?_⟩
  have hChoice := alternatives_without_2131 hP hzP E h4 (by omega) he32
    (mem_of_dvd 127 (by norm_num) (by decide) (by decide) hd127)
    (mem_of_dvd 163 (by norm_num) (by decide) (by decide) hd163)
    (fun hp => hd103 (dvd_of_mem 103 hp)) (fun hp => hn2131 (dvd_of_mem 2131 hp))
  rcases hChoice with ⟨hp, hn⟩ | ⟨hp, hn⟩
  · exact Or.inl ⟨dvd_of_mem 1663 hp, fun hd => hn (mem_of_dvd 3361 (by norm_num) (by decide) (by decide) hd)⟩
  · exact Or.inr ⟨dvd_of_mem 3361 hp, fun hd => hn (mem_of_dvd 1663 (by norm_num) (by decide) (by decide) hd)⟩

/-- If 3361 occurs and 2131 is absent, 3301 or 8527 occurs. -/
theorem requires_3301_or_8527_of_3361 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 41 ∉ P)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h163 : 163 ∈ P) (hn103 : 103 ∉ P)
    (hn2131 : 2131 ∉ P) (h3361 : 3361 ∈ P) : 3301 ∈ P ∨ 8527 ∈ P := by
  by_contra! h
  have h1303 := OMA.Erdos1052Z41Requires1303.requires_1303 hP hzP E hm4 hm he h127 h163 hn103
  exact excludes_configuration hP hzP E hm4 hm he h127 h163 hn103 h1303 hn2131 .far13 false
    ⟨h3361, h.1, h.2⟩ h.1

/-- If 3361 divides n and 2131 is absent in the large H2 case, 3301 or 8527 divides n. -/
theorem divisors_3301_or_8527_of_3361 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 41)
    (he : n.factorization 41 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) (hn2131 : ¬ 2131 ∣ n) (hd3361 : 3361 ∣ n) :
    3301 ∣ n ∨ 8527 ∣ n := by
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
  have he32 : 32 ≤ n.factorization 41 :=
    Nat.le_of_dvd (Nat.lt_of_lt_of_le (by decide : 0 < 2) he2) (Nat.dvd_of_mod_eq_zero he)
  have hChoice := requires_3301_or_8527_of_3361 hP hzP E h4 (Nat.succ_le_of_lt ha) he32
    (mem_of_dvd 127 (by norm_num) (by decide) (by decide) hd127)
    (mem_of_dvd 163 (by norm_num) (by decide) (by decide) hd163)
    (fun hp => hd103 (dvd_of_mem 103 hp)) (fun hp => hn2131 (dvd_of_mem 2131 hp))
    (mem_of_dvd 3361 (by norm_num) (by decide) (by decide) hd3361)
  exact hChoice.imp (dvd_of_mem 3301) (dvd_of_mem 8527)

/-- In the branch containing 3361 and 8527 with 2131 absent, 17053 is required. -/
theorem requires_17053_of_8527 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 41 ∉ P)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h163 : 163 ∈ P) (hn103 : 103 ∉ P)
    (hn2131 : 2131 ∉ P) (h3361 : 3361 ∈ P) (h8527 : 8527 ∈ P) : 17053 ∈ P := by
  by_contra hn17053
  have h1303 := OMA.Erdos1052Z41Requires1303.requires_1303 hP hzP E hm4 hm he h127 h163 hn103
  by_cases h3301 : 3301 ∈ P
  · exact excludes_configuration hP hzP E hm4 hm he h127 h163 hn103 h1303 hn2131 .no17053 true
      ⟨h3361, h8527, hn17053⟩ h3301
  · exact excludes_configuration hP hzP E hm4 hm he h127 h163 hn103 h1303 hn2131 .no17053 false
      ⟨h3361, h8527, hn17053⟩ h3301

/-- The two sources of 13 in this branch are exclusive, and 8527 forces 17053. -/
theorem cases_of_3361_without_2131 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 41 ∉ P)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h163 : 163 ∈ P) (hn103 : 103 ∉ P)
    (hn2131 : 2131 ∉ P) (h3361 : 3361 ∈ P) :
    (3301 ∈ P ∧ 8527 ∉ P) ∨ (8527 ∈ P ∧ 3301 ∉ P ∧ 17053 ∈ P) := by
  have hz : Nat.Prime 41 := by norm_num
  have hK : ∀ c : ℕ, c.Prime → c ∣ 41 ^ e → c ∈ ({41} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨_, _, F3, _, _, _, _, _⟩ := facts hP hK E
  have hUnique (h3301 : 3301 ∈ P) (h8527 : 8527 ∈ P) : False :=
    (by decide : (3301 : ℕ) ≠ 8527)
      (F3 13 (by norm_num) (by decide) (by decide) 3301 h3301 8527 h8527 (by decide) (by decide))
  rcases requires_3301_or_8527_of_3361 hP hzP E hm4 hm he h127 h163 hn103 hn2131 h3361 with h3301 | h8527
  · exact Or.inl ⟨h3301, hUnique h3301⟩
  · exact Or.inr ⟨h8527, fun hp => hUnique hp h8527,
      requires_17053_of_8527 hP hzP E hm4 hm he h127 h163 hn103 hn2131 h3361 h8527⟩

/-- In the large H2 case, 3361 and 8527 force 17053 when 2131 is absent. -/
theorem divisor_17053_of_8527 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 41)
    (he : n.factorization 41 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) (hn2131 : ¬ 2131 ∣ n) (hd3361 : 3361 ∣ n) (hd8527 : 8527 ∣ n) :
    17053 ∣ n := by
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
  have he32 : 32 ≤ n.factorization 41 :=
    Nat.le_of_dvd (Nat.lt_of_lt_of_le (by decide : 0 < 2) he2) (Nat.dvd_of_mod_eq_zero he)
  have h17053 := requires_17053_of_8527 hP hzP E h4 (Nat.succ_le_of_lt ha) he32
    (mem_of_dvd 127 (by norm_num) (by decide) (by decide) hd127)
    (mem_of_dvd 163 (by norm_num) (by decide) (by decide) hd163)
    (fun hp => hd103 (dvd_of_mem 103 hp)) (fun hp => hn2131 (dvd_of_mem 2131 hp))
    (mem_of_dvd 3361 (by norm_num) (by decide) (by decide) hd3361)
    (mem_of_dvd 8527 (by norm_num) (by decide) (by decide) hd8527)
  exact dvd_of_mem 17053 h17053


/-- The branch with 3361, 8527 and 17053 forces all four listed primes. -/
theorem additional_divisors_of_17053 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 41 ∉ P)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h163 : 163 ∈ P) (hn103 : 103 ∉ P) (hn2131 : 2131 ∉ P)
    (h3361 : 3361 ∈ P) (h8527 : 8527 ∈ P) (h17053 : 17053 ∈ P) :
    ({16381, 41983, 53791, 131071} : Finset ℕ) ⊆ P := by
  have h1303 := OMA.Erdos1052Z41Requires1303.requires_1303 hP hzP E hm4 hm he h127 h163 hn103
  intro q hq
  by_contra hqP
  by_cases h3301 : 3301 ∈ P
  · exact excludes_configuration hP hzP E hm4 hm he h127 h163 hn103 h1303 hn2131 (.completion q) true
      ⟨h3361, h8527, h17053, Finset.mem_insert_of_mem hq, hqP⟩ h3301
  · exact excludes_configuration hP hzP E hm4 hm he h127 h163 hn103 h1303 hn2131 (.completion q) false
      ⟨h3361, h8527, h17053, Finset.mem_insert_of_mem hq, hqP⟩ h3301

#print axioms additional_divisors_of_17053

set_option maxHeartbeats 1500000 in
/-- The large H2 branch with 3361 and 8527 present and 2131 absent has four more divisors. -/
theorem four_divisors_of_8527_of_large_h2 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 41)
    (he : n.factorization 41 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) (hn2131 : ¬ 2131 ∣ n) (hd3361 : 3361 ∣ n) (hd8527 : 8527 ∣ n) :
    16381 ∣ n ∧ 41983 ∣ n ∧ 53791 ∣ n ∧ 131071 ∣ n := by
  have hd17053 := divisor_17053_of_8527 h hS he h4 ha hn2131 hd3361 hd8527
  have hd163 := OMA.Erdos1052Z41Further.divisor_163_of_large_h2 h hS he h4 ha
  obtain ⟨hd127, hd103⟩ := OMA.Erdos1052Z41.divisor_127_of_large_h2 h hS he h4 ha
  have hz : Nat.Prime 41 := by norm_num
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  have hzpf := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({41} : Finset ℕ))
  have hzP : 41 ∉ P := fun hp => (Finset.mem_filter.mp hp).2 (Finset.mem_singleton_self 41)
  have dvd_of_mem (p : ℕ) (hp : p ∈ P) : p ∣ n :=
    (Nat.mem_primeFactors.mp (Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1)).2.1
  have mem_of_dvd (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hp41 : p ≠ 41) (hd : p ∣ n) : p ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hp2, Nat.mem_primeFactors.mpr ⟨hp, hd, h.2.ne'⟩⟩,
      fun hpz => hp41 (Finset.mem_singleton.mp hpz)⟩
  have he2 : 2 ≤ n.factorization 41 :=
    (hz.pow_dvd_iff_le_factorization h.2.ne').mp ((hS 41).mpr rfl).2.2
  have he32 : 32 ≤ n.factorization 41 :=
    Nat.le_of_dvd (Nat.lt_of_lt_of_le (by decide : 0 < 2) he2) (Nat.dvd_of_mod_eq_zero he)
  have hAll := additional_divisors_of_17053 hP hzP E h4 (Nat.succ_le_of_lt ha) he32
    (mem_of_dvd 127 (by norm_num) (by decide) (by decide) hd127)
    (mem_of_dvd 163 (by norm_num) (by decide) (by decide) hd163)
    (fun hp => hd103 (dvd_of_mem 103 hp)) (fun hp => hn2131 (dvd_of_mem 2131 hp))
    (mem_of_dvd 3361 (by norm_num) (by decide) (by decide) hd3361)
    (mem_of_dvd 8527 (by norm_num) (by decide) (by decide) hd8527)
    (mem_of_dvd 17053 (by norm_num) (by decide) (by decide) hd17053)
  exact ⟨dvd_of_mem 16381 (hAll (by decide)), dvd_of_mem 41983 (hAll (by decide)),
    dvd_of_mem 53791 (hAll (by decide)), dvd_of_mem 131071 (hAll (by decide))⟩

#print axioms four_divisors_of_8527_of_large_h2

/-- The large balance with 3361 present and 2131 absent excludes 8527. -/
theorem no_8527_of_3361 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 41 ∉ P)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h163 : 163 ∈ P) (hn103 : 103 ∉ P) (hn2131 : 2131 ∉ P)
    (h3361 : 3361 ∈ P) : 8527 ∉ P := by
  intro h8527
  have h17053 := requires_17053_of_8527 hP hzP E hm4 hm he h127 h163 hn103 hn2131 h3361 h8527
  have h1303 := OMA.Erdos1052Z41Requires1303.requires_1303 hP hzP E hm4 hm he h127 h163 hn103
  have h0 : 0 ∉ P := fun h0 => (by decide : ¬ Nat.Prime 0) (hP 0 h0).1
  by_cases h3301 : 3301 ∈ P
  · exact excludes_configuration hP hzP E hm4 hm he h127 h163 hn103 h1303 hn2131 (.completion 0) true
      ⟨h3361, h8527, h17053, by decide, h0⟩ h3301
  · exact excludes_configuration hP hzP E hm4 hm he h127 h163 hn103 h1303 hn2131 (.completion 0) false
      ⟨h3361, h8527, h17053, by decide, h0⟩ h3301

set_option maxHeartbeats 1500000 in
/-- If 2131 is absent and 3361 divides n, the 8527 branch is impossible. -/
theorem no_8527_of_3361_of_large_h2 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 41)
    (he : n.factorization 41 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) (hn2131 : ¬ 2131 ∣ n) (hd3361 : 3361 ∣ n) :
    ¬ 8527 ∣ n := by
  intro hd8527
  have hd163 := OMA.Erdos1052Z41Further.divisor_163_of_large_h2 h hS he h4 ha
  obtain ⟨hd127, hd103⟩ := OMA.Erdos1052Z41.divisor_127_of_large_h2 h hS he h4 ha
  have hz : Nat.Prime 41 := by norm_num
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  have hzpf := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({41} : Finset ℕ))
  have hzP : 41 ∉ P := fun hp => (Finset.mem_filter.mp hp).2 (Finset.mem_singleton_self 41)
  have dvd_of_mem (p : ℕ) (hp : p ∈ P) : p ∣ n :=
    (Nat.mem_primeFactors.mp (Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1)).2.1
  have mem_of_dvd (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hp41 : p ≠ 41) (hd : p ∣ n) : p ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hp2, Nat.mem_primeFactors.mpr ⟨hp, hd, h.2.ne'⟩⟩,
      fun hpz => hp41 (Finset.mem_singleton.mp hpz)⟩
  have he2 : 2 ≤ n.factorization 41 :=
    (hz.pow_dvd_iff_le_factorization h.2.ne').mp ((hS 41).mpr rfl).2.2
  have he32 : 32 ≤ n.factorization 41 :=
    Nat.le_of_dvd (Nat.lt_of_lt_of_le (by decide : 0 < 2) he2) (Nat.dvd_of_mod_eq_zero he)
  exact no_8527_of_3361 hP hzP E h4 (Nat.succ_le_of_lt ha) he32
    (mem_of_dvd 127 (by norm_num) (by decide) (by decide) hd127)
    (mem_of_dvd 163 (by norm_num) (by decide) (by decide) hd163)
    (fun hp => hd103 (dvd_of_mem 103 hp)) (fun hp => hn2131 (dvd_of_mem 2131 hp))
    (mem_of_dvd 3361 (by norm_num) (by decide) (by decide) hd3361)
    (mem_of_dvd 8527 (by norm_num) (by decide) (by decide) hd8527)

/-- If 2131 is absent and 3361 divides n, then 3301 also divides n. -/
theorem divisor_3301_of_3361_of_large_h2 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 41)
    (he : n.factorization 41 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) (hn2131 : ¬ 2131 ∣ n) (hd3361 : 3361 ∣ n) :
    3301 ∣ n :=
  (divisors_3301_or_8527_of_3361 h hS he h4 ha hn2131 hd3361).resolve_right
    (no_8527_of_3361_of_large_h2 h hS he h4 ha hn2131 hd3361)

#print axioms no_8527_of_3361
#print axioms no_8527_of_3361_of_large_h2
#print axioms divisor_3301_of_3361_of_large_h2

end OMA.Erdos1052Z41TwoAlternatives


/-!
# The source of 13 in the large H2 case z = 41

If 13 came from 2^m+1, its contribution to the forest is small enough
that the total product is strictly less than 2.
-/

namespace OMA.Erdos1052Z41Source13

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts master_gen two_pow_of_no_odd_prime one_add_le_B kernel_balance_one
    two_pow_mul_pow_of_odd_primes_eq zleaf_bound fiber_bound B_nonneg mersenne_small tail_bound)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1
  (setup5 kill_7_13_31 nx7 far_step kept_parent_form table_close kk_le)

private def b13 : ℚ := 14 / 13
private def b7 : ℚ := (8 / 7) * b13
private def b127 : ℚ := (128 / 127) * (83312 / 83310)
private def b1303 : ℚ := (1304 / 1303) * (166784 / 166782)
private def b163 : ℚ := (164 / 163) * b1303
private def b3361 : ℚ := (3362 / 3361) * (853694 / 853692)
private def leafTail : ℚ :=
  ((2825761 / 2825758) * (2205472 / 2205470)) * ((1721344 / 1721342) * (335872 / 335870))
private def leafCap : ℚ :=
  (b163 * b3361 * (41984 / 41982) * (53792 / 53790)) * leafTail

private def weight (p : ℕ) : ℚ :=
  if p = 3 then 8 / 5 else if p = 5 then 6 / 5 else if p = 7 then b7 else
  if p = 13 then b13 else if p = 31 then 1 else if p = 127 then b127 else
  if p = 163 then b163 else if p = 1303 then b1303 else
  if p = 3361 then b3361 else
  ((p : ℚ) + 1) / ((p : ℚ) - 1)

private theorem weight_bounds {p : ℕ} (hp : 2 ≤ p) (h31 : p ≠ 31) :
    1 + 1 / (p : ℚ) ≤ weight p ∧
      weight p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  rcases eq_or_ne p 3 with rfl | h3
  · norm_num [weight]
  rcases eq_or_ne p 5 with rfl | h5
  · norm_num [weight]
  rcases eq_or_ne p 7 with rfl | h7
  · norm_num [weight, b7, b13]
  rcases eq_or_ne p 13 with rfl | h13
  · norm_num [weight, b13]
  rcases eq_or_ne p 127 with rfl | h127
  · norm_num [weight, b127]
  rcases eq_or_ne p 163 with rfl | h163
  · norm_num [weight, b163, b1303]
  rcases eq_or_ne p 1303 with rfl | h1303
  · norm_num [weight, b1303]
  rcases eq_or_ne p 3361 with rfl | h3361
  · norm_num [weight, b3361]
  simp only [weight, if_neg h3, if_neg h5, if_neg h7, if_neg h13, if_neg h31, if_neg h127,
    if_neg h163, if_neg h1303, if_neg h3361]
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

private theorem forms3361 : ∀ i j : ℕ, (3361 * (2 ^ i * 41 ^ j) - 1).Prime →
    3361 * (2 ^ i * 41 ^ j) - 1 ∈ (∅ : Finset ℕ) ∨
      853693 ≤ 3361 * (2 ^ i * 41 ^ j) - 1 := by
  apply parent_forms (i0 := 8) (i1 := 3) (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro i hi hp
    interval_cases i <;> norm_num at hp
  · intro i hi hp
    interval_cases i <;> norm_num at hp

private theorem leaves41 {L : Finset ℕ}
    (hL : ∀ x ∈ L, x.Prime ∧ x ≠ 2)
    (hf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 41)
    (hβ : ∀ x ∈ L, 1 ≤ weight x ∧ weight x ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1)) :
    ∏ x ∈ L.filter (fun x => 41 ∣ x + 1), weight x ≤ leafCap := by
  classical
  let Q := L.filter (fun x => 41 ∣ x + 1)
  let T : Finset ℕ := {163, 3361, 41983, 53791}
  let R := Q.filter (fun x => x ∉ T)
  have hfirst : ∀ k : ℕ, 1 ≤ k → k ≤ 13 → (2 ^ k * 41 - 1).Prime → 2 ^ k * 41 - 1 ∈ T := by
    intro k hk hk12 hp
    interval_cases k <;> first | decide | norm_num at hp
  have hsecond : ∀ k : ℕ, 1 ≤ k → k ≤ 10 → (2 ^ k * 41 ^ 2 - 1).Prime → 2 ^ k * 41 ^ 2 - 1 ∈ T := by
    intro k hk hk10 hp
    interval_cases k <;> first | decide | norm_num at hp
  have hthird : ∀ k : ℕ, 1 ≤ k → k ≤ 5 → ¬ (2 ^ k * 41 ^ 3 - 1).Prime := by
    intro k hk hk5 hp
    interval_cases k <;> norm_num at hp
  have htail : ∏ x ∈ R, (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ leafTail := by
    have h := zleaves_except_set (z := 41) (s := 13) (s2 := 10) (s3 := 5) (excluded := T) (by norm_num)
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
  have hT : ∀ x ∈ T, 1 ≤ weight x := by
    intro x hx
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> norm_num [weight, b163, b1303, b3361]
  have hQheight : ∏ x ∈ Q, weight x ≤ (∏ x ∈ T, weight x) * ∏ x ∈ R, weight x := by
    have hD : Disjoint T R := Finset.disjoint_left.mpr (fun x hx hr => (Finset.mem_filter.mp hr).2 hx)
    rw [← Finset.prod_union hD]
    exact Finset.prod_le_prod_of_subset_of_one_le hQ
      (fun x hx => zero_le_one.trans (hβ x (Finset.mem_filter.mp hx).1).1)
      (fun x hx _ => (Finset.mem_union.mp hx).elim (hT x) (fun hr => (hβ x (hR hr)).1))
  have htW : ∏ x ∈ T, weight x = b163 * b3361 * (41984 / 41982) * (53792 / 53790) := by
    dsimp only [T]
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_singleton]
    norm_num [weight, b163, b1303, b3361]
  rw [htW] at hQheight
  unfold leafCap
  refine hQheight.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num [b163, b1303, b3361]))
  exact (Finset.prod_le_prod (fun x hx => zero_le_one.trans (hβ x (hR hx)).1)
    (fun x hx => (hβ x (hR hx)).2)).trans htail

private theorem mersenne_bound {U : Finset ℕ}
    (hp : ∀ p ∈ U, p.Prime) (hf : ∀ p ∈ U, ∃ k, p + 1 = 2 ^ k)
    (hb : ∀ p ∈ U, 1 ≤ weight p ∧ weight p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1)) :
    ∏ p ∈ U, weight p ≤ (weight 3 * weight 7 * weight 31 * weight 127 * weight 8191) *
      ((131072 / 131070) * (131072 / 131071)) := by
  classical
  let T : Finset ℕ := {3, 7, 31, 127, 8191, 131071}
  let R := U.filter (fun p => p ∉ T)
  have hR {p : ℕ} (hpR : p ∈ R) : p ∈ U := (Finset.mem_filter.mp hpR).1
  have hl : ∀ p ∈ R, 524287 ≤ p := by
    intro p hpR
    obtain ⟨hpU, hpT⟩ := Finset.mem_filter.mp hpR
    obtain ⟨k, hk⟩ := hf p hpU
    have hpP := hp p hpU
    have hplo : 8191 ≤ p := by
      by_contra! hlt
      apply hpT
      rcases mersenne_small hpP hk hlt with rfl | rfl | rfl | rfl <;> decide
    by_contra! hlt
    have hk13 : 13 ≤ k := by
      by_contra! hs
      have h2 : (2 : ℕ) ^ k ≤ 2 ^ 12 := Nat.pow_le_pow_right (by decide) (by omega)
      norm_num at h2
      omega
    have hk19 : k < 19 := by
      by_contra! hs
      have h2 : (2 : ℕ) ^ 19 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hs
      norm_num at h2
      omega
    have hpeq : p = 2 ^ k - 1 := by rw [← hk, Nat.add_sub_cancel]
    interval_cases k <;> rw [hpeq] at hpT hpP <;> first | exact hpT (by decide) | norm_num at hpP
  have hgap : ∀ p ∈ R, ∀ q ∈ R, p < q → 2 * p + 1 ≤ q := by
    intro p hpR q hqR hpq
    obtain ⟨i, hi⟩ := hf p (hR hpR)
    obtain ⟨j, hj⟩ := hf q (hR hqR)
    have hij : i < j := by
      by_contra! h
      have := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) h
      omega
    have hpow : (2 : ℕ) ^ (i + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_succ] at hpow
    omega
  have htail : ∏ p ∈ R, weight p ≤ (131072 / 131071 : ℚ) := by
    refine (Finset.prod_le_prod (fun p hpR => zero_le_one.trans (hb p (hR hpR)).1)
      (fun p hpR => (hb p (hR hpR)).2)).trans ?_
    have ht := tail_bound R.card R 524287 rfl (by decide) hl hgap
    norm_num at ht ⊢
    exact ht
  have hsub : U ⊆ T ∪ R := by
    intro p hpU
    by_cases hin : p ∈ T
    · exact Finset.mem_union_left _ hin
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hpU, hin⟩)
  have hT : ∀ p ∈ T, 1 ≤ weight p := by
    intro p hpT
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hpT
    rcases hpT with rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [weight, b7, b13, b127]
  have hprod : ∏ p ∈ U, weight p ≤ (∏ p ∈ T, weight p) * ∏ p ∈ R, weight p := by
    have hd : Disjoint T R := Finset.disjoint_left.mpr (fun p hpT hpR => (Finset.mem_filter.mp hpR).2 hpT)
    rw [← Finset.prod_union hd]
    exact Finset.prod_le_prod_of_subset_of_one_le hsub
      (fun p hpU => zero_le_one.trans (hb p hpU).1)
      (fun p hpTR _ => (Finset.mem_union.mp hpTR).elim (hT p) (fun hpR => (hb p (hR hpR)).1))
  have htprod : ∏ p ∈ T, weight p = (weight 3 * weight 7 * weight 31 * weight 127 * weight 8191) *
      (131072 / 131070) := by
    dsimp only [T]
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton,
      show weight 131071 = (131072 / 131070 : ℚ) by norm_num [weight]]
    ring
  have h0 : 0 ≤ ∏ p ∈ T, weight p := Finset.prod_nonneg (fun p hpT => zero_le_one.trans (hT p hpT))
  exact hprod.trans ((mul_le_mul_of_nonneg_left htail h0).trans (le_of_eq (by rw [htprod, mul_assoc])))

private theorem excludes_root_13 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 41 ∉ P)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h163 : 163 ∈ P) (hn103 : 103 ∉ P)
    (h1303 : 1303 ∈ P)
    (hroot : 13 ∣ 2 ^ m + 1) : False := by
  classical
  have hz : Nat.Prime 41 := by norm_num
  obtain ⟨h3, h5, h5no, h3src⟩ := setup5 hP hz (by decide) E hm4
  have hK : ∀ c : ℕ, c.Prime → c ∣ 41 ^ e → c ∈ ({41} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨F1, _, F3, F4, _, F6, _, _⟩ := facts hP hK E
  have h13 := OMA.Erdos1052H2Frontier.thirteen_mem_of_large_balance
    (Or.inr (Or.inl rfl)) hP hzP E hm4 hm (by omega)
  have h7 := F1 7 (by decide) (by decide) (by decide) 13 h13 (by decide)
  have hn31 : 31 ∉ P := fun h31 => kill_7_13_31 hP hz E h3 h5 h7 h13 h31
  let S : Finset ℕ := {3, 5, 7, 13, 127, 163, 1303}
  have hS : S ⊆ P := by
    intro p hp
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hcap : (2 : ℚ) ≤ (1 + 1 / (1285 : ℚ)) * ∏ q ∈ S, (1 + 1 / (q : ℚ)) := by
    norm_num [S, Finset.prod_insert, Finset.prod_singleton]
  have hcut := OMA.Erdos1052Z83.lower_prod_cutoff hP hz E hS hcap
  obtain ⟨s, hs, hds, hsmin⟩ := OMA.Erdos1052Z41Branch1303.source_at_least_166783
    hP hzP E hm4 hm he h127 h163 hn103
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ weight p ∧
      weight p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) :=
    fun p hp => weight_bounds (hP p hp).1.two_le (fun eq => hn31 (eq ▸ hp))
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({41} : Finset ℕ) → q ∣ p + 1 → c ≤ q) →
      weight c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) →
      (1 + 1 / (c : ℚ)) * weight p ≤ weight c := by
    intro p hp c hc hd hl hne
    have hpp := (hP p hp).1
    have hodd := hpp.eq_two_or_odd.resolve_left (hP p hp).2
    have hwp := (hBd p hp).2
    have hsq {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hq41 : q ≠ 41) :=
      F6 q hq hq2 (Finset.notMem_singleton.mpr hq41) p hp
    by_cases h3' : c = 3
    · subst c
      rw [h3src p hp hd]
      norm_num [weight]
    by_cases h5' : c = 5
    · subst c
      exact (h5no p hp hd).elim
    by_cases h7' : c = 7
    · subst c
      rcases nx7 (z := 41) (by decide) hpp hd
        (hsq (by norm_num) (by decide) (by decide)) hl with rfl | hfar
      · norm_num [weight, b7]
      · exact far_step (c := 7) (N := 181) (by decide) hfar hwp
          (by norm_num [weight, b7, b13])
    by_cases h13' : c = 13
    · subst c
      exact (F4 13 (by norm_num) (by decide) (by decide) hroot p hp hd).elim
    by_cases h127' : c = 127
    · subst c
      have hfar := supplier127_bound hpp hodd hd
        (hsq (by norm_num) (by decide) (by decide)) hl (by
          intro r hpr hlow hhigh hr163 hrd
          have hrP := F1 r hpr (by omega) (Finset.notMem_singleton.mpr (by omega)) p hp hrd
          have hrBound := hcut r hrP (by simp [S]; omega)
          have hs : r ≤ 1285 := by clear * - hhigh; omega
          exact (not_lt_of_ge hs) hrBound)
      exact far_step (c := 127) (N := 83311) (by decide) hfar hwp (by norm_num [weight, b127])
    by_cases h163' : c = 163
    · subst c
      rw [F3 163 (by norm_num) (by decide) (by decide) p hp 1303 h1303 hd (by decide)]
      norm_num [weight, b163]
    by_cases h1303' : c = 1303
    · subst c
      have heq := F3 1303 (by norm_num) (by decide) (by decide) p hp s hs hd hds
      have hfar : 166783 ≤ p := heq ▸ hsmin
      exact far_step (c := 1303) (N := 166783) (by decide) hfar hwp (by norm_num [weight, b1303])
    by_cases h3361' : c = 3361
    · subst c
      rcases kept_parent_cases hpp hodd (by norm_num) (by decide) hd
          (hsq (by norm_num) (by decide) (by decide)) hl (by decide) forms3361 with hnear | hfar
      · simp at hnear
      · exact far_step (c := 3361) (N := 853693) (by decide) hfar hwp (by norm_num [weight, b3361])
    have h31 : c ≠ 31 := fun eq => hn31 (eq ▸ hc)
    exact (hne (by simp [weight, h3', h5', h7', h13', h31, h127', h163', h1303', h3361'])).elim
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen hP hK (by positivity) E weight hBd h4
  have hL := fun x hx => hP x (hLP hx)
  have hf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 41 :=
    fun x hx c hc h2 hd => Finset.mem_singleton.mp (hLleaf x hx c hc h2 hd)
  have hβ : ∀ x ∈ L, 1 ≤ weight x ∧
      weight x ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := by
    intro x hx
    obtain ⟨h1, h2⟩ := hBd x (hLP hx)
    have hp : (0 : ℚ) ≤ 1 / (x : ℚ) := by positivity
    exact ⟨by linarith, h2⟩
  let C := (weight 3 * weight 7 * weight 31 *
    weight 127 * weight 8191) * ((131072 / 131070) * (131072 / 131071))
  let U := L.filter (fun x => ¬ 41 ∣ x + 1)
  have hM : ∏ x ∈ U, weight x ≤ C := by
    apply mersenne_bound
    · intro x hx
      exact (hL x (Finset.mem_filter.mp hx).1).1
    · intro x hx
      obtain ⟨hLx, hnx⟩ := Finset.mem_filter.mp hx
      exact two_pow_of_no_odd_prime (fun c hc h2 hd => hnx (hf x hLx c hc h2 hd ▸ hd))
    · exact fun x hx => hβ x (Finset.mem_filter.mp hx).1
  have hZ : ∏ x ∈ L.filter (fun x => 41 ∣ x + 1), weight x ≤ leafCap :=
    leaves41 hL hf hβ
  have hC0 : 0 ≤ C := by
    norm_num [C, weight, b7, b13, b127]
  have hX : ∏ x ∈ L, weight x ≤ C * leafCap := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 41 ∣ x + 1), mul_comm]
    exact mul_le_mul hM hZ (Finset.prod_nonneg fun x hx =>
      zero_le_one.trans (hβ x (Finset.mem_filter.mp hx).1).1) hC0
  have hnum : (1 + 1 / (2 : ℚ) ^ 22) * (((1 + 41 ^ 32 : ℕ) : ℚ) / ((41 ^ 32 : ℕ) : ℚ)) *
      (C * leafCap) < 2 := by
    norm_num [C, weight, b7, b13, b127, leafCap,
      leafTail, b163, b1303, b3361]
  apply table_close hm ?_ (by positivity) (kk_le (by decide : 1 ≤ (41 : ℕ)) (le_refl 41) he) hC0
    (by norm_num [leafCap, leafTail, b163, b1303, b3361])
    (le_refl (leafCap)) hnum
  exact hmain.trans (mul_le_mul_of_nonneg_left hX (by positivity))

/-- The factor 2^m+1 cannot supply 13 in the large H2 case. -/
theorem no_root_13 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 41 ∉ P)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h163 : 163 ∈ P) (hn103 : 103 ∉ P) : ¬ 13 ∣ 2 ^ m + 1 := by
  intro hroot
  have h1303 := OMA.Erdos1052Z41Requires1303.requires_1303 hP hzP E hm4 hm he h127 h163 hn103
  exact excludes_root_13 hP hzP E hm4 hm he h127 h163 hn103 h1303 hroot

private theorem no_repeated_13 {e : ℕ} (he : 4 ∣ e) : ¬ 13 ∣ 1 + 41 ^ e := by
  obtain ⟨j, rfl⟩ := he
  intro hd
  have hz := (ZMod.natCast_eq_zero_iff (1 + 41 ^ (4 * j)) 13).mpr hd
  push_cast at hz
  rw [pow_mul, add_comm] at hz
  have hn : ((41 : ZMod 13) ^ 4) ^ j = -1 := eq_neg_of_add_eq_zero_left hz
  have hPeriod : ((41 : ZMod 13) ^ 4) ^ 3 = 1 := by decide
  have hpow : (((41 : ZMod 13) ^ 4) ^ j) ^ 3 = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, hPeriod, one_pow]
  rw [hn, (by decide : Odd 3).neg_pow, one_pow] at hpow
  exact (by decide : (-1 : ZMod 13) ≠ 1) hpow

/-- A simple prime supplies 13 when 4 divides the repeated-prime exponent. -/
theorem has_simple_source_13 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 41 ∉ P)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e) (he4 : 4 ∣ e)
    (h127 : 127 ∈ P) (h163 : 163 ∈ P) (hn103 : 103 ∉ P) : ∃ p ∈ P, 13 ∣ p + 1 := by
  have h13 := OMA.Erdos1052H2Frontier.thirteen_mem_of_large_balance
    (Or.inr (Or.inl rfl)) hP hzP E hm4 hm (by omega)
  have hq := (hP 13 h13).1
  have hProd := (Finset.dvd_prod_of_mem (fun p : ℕ => p) h13).mul_left (2 ^ (m + 1) * 41 ^ e)
  rw [← E] at hProd
  have hTwo := no_root_13 hP hzP E hm4 hm he h127 h163 hn103
  have hRepeated := no_repeated_13 he4
  have h := (hq.dvd_mul.mp hProd).resolve_left (fun d =>
    (hq.dvd_mul.mp d).elim (fun d => hTwo d) (fun d => hRepeated d))
  exact (Prime.dvd_finsetProd_iff hq.prime _).mp h

private theorem root_of_mod_twelve {m : ℕ} (h : m % 12 = 6) : 13 ∣ 2 ^ m + 1 := by
  have hm : m = 12 * (m / 12) + 6 := by omega
  have hp : (2 : ZMod 13) ^ m = -1 := by
    rw [hm, pow_add, pow_mul, show (2 : ZMod 13) ^ 12 = 1 by decide, one_pow, one_mul]
    decide
  apply (ZMod.natCast_eq_zero_iff (2 ^ m + 1) 13).mp
  push_cast
  rw [hp]
  norm_num

/-- The large H2 balance excludes m congruent to 6 modulo 12. -/
theorem exponent_mod_twelve {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 41 ∉ P)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h163 : 163 ∈ P) (hn103 : 103 ∉ P) : m % 12 ≠ 6 := by
  intro hr
  exact (no_root_13 hP hzP E hm4 hm he h127 h163 hn103) (root_of_mod_twelve hr)

end OMA.Erdos1052Z41Source13


/-!
# The neighbors of 2131 in the large H2 case z = 41

When 2131 occurs, it forces one of 3361, 4261 and 8191.
The product of the compulsory primes rules out their pairwise coexistence.
-/

namespace OMA.Erdos1052Z41With2131

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts master_gen two_pow_of_no_odd_prime one_add_le_B kernel_balance_one
    two_pow_mul_pow_of_odd_primes_eq zleaf_bound fiber_bound B_nonneg mersenne_small tail_bound)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1
  (setup5 kill_7_13_31 nx7 far_step kept_parent_form table_close kk_le)

private def b2131 : ℚ := (2132 / 2131) * (17048 / 17046)
private def b13 : ℚ := (14 / 13) * b2131
private def b7 : ℚ := (8 / 7) * b13
private def b127 : ℚ := (128 / 127) * (83312 / 83310)
private def b1303 : ℚ := (1304 / 1303) * (166784 / 166782)
private def b163 : ℚ := (164 / 163) * b1303
private def leafTail : ℚ :=
  ((2825761 / 2825758) * (2205472 / 2205470)) * ((1721344 / 1721342) * (335872 / 335870))
private def leafCap : ℚ :=
  (b163 * (41984 / 41982) * (53792 / 53790)) * leafTail

private def weight (p : ℕ) : ℚ :=
  if p = 3 then 8 / 5 else if p = 5 then 6 / 5 else if p = 7 then b7 else
  if p = 13 then b13 else if p = 31 then 1 else if p = 127 then b127 else
  if p = 163 then b163 else if p = 1303 then b1303 else
  if p = 2131 then b2131 else if p = 3361 then 1 else if p = 8191 then 1 else
  ((p : ℚ) + 1) / ((p : ℚ) - 1)

private theorem weight_bounds {p : ℕ} (hp : 2 ≤ p) (h31 : p ≠ 31) (h3361 : p ≠ 3361) (h8191 : p ≠ 8191) :
    1 + 1 / (p : ℚ) ≤ weight p ∧
      weight p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  rcases eq_or_ne p 3 with rfl | h3
  · norm_num [weight]
  rcases eq_or_ne p 5 with rfl | h5
  · norm_num [weight]
  rcases eq_or_ne p 7 with rfl | h7
  · norm_num [weight, b7, b13, b2131]
  rcases eq_or_ne p 13 with rfl | h13
  · norm_num [weight, b13, b2131]
  rcases eq_or_ne p 127 with rfl | h127
  · norm_num [weight, b127]
  rcases eq_or_ne p 163 with rfl | h163
  · norm_num [weight, b163, b1303]
  rcases eq_or_ne p 1303 with rfl | h1303
  · norm_num [weight, b1303]
  rcases eq_or_ne p 2131 with rfl | h2131
  · norm_num [weight, b2131]
  simp only [weight, if_neg h3, if_neg h5, if_neg h7, if_neg h13, if_neg h31, if_neg h127,
    if_neg h163, if_neg h1303, if_neg h2131, if_neg h3361, if_neg h8191]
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

private theorem forms2131 : ∀ i j : ℕ, (2131 * (2 ^ i * 41 ^ j) - 1).Prime →
    2131 * (2 ^ i * 41 ^ j) - 1 ∈ ({4261} : Finset ℕ) ∨
      17047 ≤ 2131 * (2 ^ i * 41 ^ j) - 1 := by
  apply parent_forms (i0 := 3) (i1 := 0) (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro i hi hp
    interval_cases i <;> first | decide | norm_num at hp
  · intro i hi hp
    omega

private theorem leaves41 {L : Finset ℕ}
    (hL : ∀ x ∈ L, x.Prime ∧ x ≠ 2)
    (hf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 41)
    (hβ : ∀ x ∈ L, 1 ≤ weight x ∧ weight x ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1)) :
    ∏ x ∈ L.filter (fun x => 41 ∣ x + 1), weight x ≤ leafCap := by
  classical
  let Q := L.filter (fun x => 41 ∣ x + 1)
  let T : Finset ℕ := {163, 3361, 41983, 53791}
  let R := Q.filter (fun x => x ∉ T)
  have hfirst : ∀ k : ℕ, 1 ≤ k → k ≤ 13 → (2 ^ k * 41 - 1).Prime → 2 ^ k * 41 - 1 ∈ T := by
    intro k hk hk12 hp
    interval_cases k <;> first | decide | norm_num at hp
  have hsecond : ∀ k : ℕ, 1 ≤ k → k ≤ 10 → (2 ^ k * 41 ^ 2 - 1).Prime → 2 ^ k * 41 ^ 2 - 1 ∈ T := by
    intro k hk hk10 hp
    interval_cases k <;> first | decide | norm_num at hp
  have hthird : ∀ k : ℕ, 1 ≤ k → k ≤ 5 → ¬ (2 ^ k * 41 ^ 3 - 1).Prime := by
    intro k hk hk5 hp
    interval_cases k <;> norm_num at hp
  have htail : ∏ x ∈ R, (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ leafTail := by
    have h := zleaves_except_set (z := 41) (s := 13) (s2 := 10) (s3 := 5) (excluded := T) (by norm_num)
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
  have hT : ∀ x ∈ T, 1 ≤ weight x := by
    intro x hx
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> norm_num [weight, b163, b1303]
  have hQheight : ∏ x ∈ Q, weight x ≤ (∏ x ∈ T, weight x) * ∏ x ∈ R, weight x := by
    have hD : Disjoint T R := Finset.disjoint_left.mpr (fun x hx hr => (Finset.mem_filter.mp hr).2 hx)
    rw [← Finset.prod_union hD]
    exact Finset.prod_le_prod_of_subset_of_one_le hQ
      (fun x hx => zero_le_one.trans (hβ x (Finset.mem_filter.mp hx).1).1)
      (fun x hx _ => (Finset.mem_union.mp hx).elim (hT x) (fun hr => (hβ x (hR hr)).1))
  have htW : ∏ x ∈ T, weight x = b163 * (41984 / 41982) * (53792 / 53790) := by
    dsimp only [T]
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_singleton]
    norm_num [weight, b163, b1303]
  rw [htW] at hQheight
  unfold leafCap
  refine hQheight.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num [b163, b1303]))
  exact (Finset.prod_le_prod (fun x hx => zero_le_one.trans (hβ x (hR hx)).1)
    (fun x hx => (hβ x (hR hx)).2)).trans htail

private theorem mersenne_bound {U : Finset ℕ}
    (hp : ∀ p ∈ U, p.Prime) (hf : ∀ p ∈ U, ∃ k, p + 1 = 2 ^ k)
    (hb : ∀ p ∈ U, 1 ≤ weight p ∧ weight p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1)) :
    ∏ p ∈ U, weight p ≤ (weight 3 * weight 7 * weight 31 * weight 127 * weight 8191) *
      ((131072 / 131070) * (131072 / 131071)) := by
  classical
  let T : Finset ℕ := {3, 7, 31, 127, 8191, 131071}
  let R := U.filter (fun p => p ∉ T)
  have hR {p : ℕ} (hpR : p ∈ R) : p ∈ U := (Finset.mem_filter.mp hpR).1
  have hl : ∀ p ∈ R, 524287 ≤ p := by
    intro p hpR
    obtain ⟨hpU, hpT⟩ := Finset.mem_filter.mp hpR
    obtain ⟨k, hk⟩ := hf p hpU
    have hpP := hp p hpU
    have hplo : 8191 ≤ p := by
      by_contra! hlt
      apply hpT
      rcases mersenne_small hpP hk hlt with rfl | rfl | rfl | rfl <;> decide
    by_contra! hlt
    have hk13 : 13 ≤ k := by
      by_contra! hs
      have h2 : (2 : ℕ) ^ k ≤ 2 ^ 12 := Nat.pow_le_pow_right (by decide) (by omega)
      norm_num at h2
      omega
    have hk19 : k < 19 := by
      by_contra! hs
      have h2 : (2 : ℕ) ^ 19 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hs
      norm_num at h2
      omega
    have hpeq : p = 2 ^ k - 1 := by rw [← hk, Nat.add_sub_cancel]
    interval_cases k <;> rw [hpeq] at hpT hpP <;> first | exact hpT (by decide) | norm_num at hpP
  have hgap : ∀ p ∈ R, ∀ q ∈ R, p < q → 2 * p + 1 ≤ q := by
    intro p hpR q hqR hpq
    obtain ⟨i, hi⟩ := hf p (hR hpR)
    obtain ⟨j, hj⟩ := hf q (hR hqR)
    have hij : i < j := by
      by_contra! h
      have := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) h
      omega
    have hpow : (2 : ℕ) ^ (i + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_succ] at hpow
    omega
  have htail : ∏ p ∈ R, weight p ≤ (131072 / 131071 : ℚ) := by
    refine (Finset.prod_le_prod (fun p hpR => zero_le_one.trans (hb p (hR hpR)).1)
      (fun p hpR => (hb p (hR hpR)).2)).trans ?_
    have ht := tail_bound R.card R 524287 rfl (by decide) hl hgap
    norm_num at ht ⊢
    exact ht
  have hsub : U ⊆ T ∪ R := by
    intro p hpU
    by_cases hin : p ∈ T
    · exact Finset.mem_union_left _ hin
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hpU, hin⟩)
  have hT : ∀ p ∈ T, 1 ≤ weight p := by
    intro p hpT
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hpT
    rcases hpT with rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [weight, b7, b13, b2131, b127]
  have hprod : ∏ p ∈ U, weight p ≤ (∏ p ∈ T, weight p) * ∏ p ∈ R, weight p := by
    have hd : Disjoint T R := Finset.disjoint_left.mpr (fun p hpT hpR => (Finset.mem_filter.mp hpR).2 hpT)
    rw [← Finset.prod_union hd]
    exact Finset.prod_le_prod_of_subset_of_one_le hsub
      (fun p hpU => zero_le_one.trans (hb p hpU).1)
      (fun p hpTR _ => (Finset.mem_union.mp hpTR).elim (hT p) (fun hpR => (hb p (hR hpR)).1))
  have htprod : ∏ p ∈ T, weight p = (weight 3 * weight 7 * weight 31 * weight 127 * weight 8191) *
      (131072 / 131070) := by
    dsimp only [T]
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton,
      show weight 131071 = (131072 / 131070 : ℚ) by norm_num [weight]]
    ring
  have h0 : 0 ≤ ∏ p ∈ T, weight p := Finset.prod_nonneg (fun p hpT => zero_le_one.trans (hT p hpT))
  exact hprod.trans ((mul_le_mul_of_nonneg_left htail h0).trans (le_of_eq (by rw [htprod, mul_assoc])))

private theorem excludes_without_neighbors {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 41 ∉ P)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h163 : 163 ∈ P) (hn103 : 103 ∉ P)
    (h1303 : 1303 ∈ P)
    (h2131 : 2131 ∈ P) (hn3361 : 3361 ∉ P) (hn4261 : 4261 ∉ P) (hn8191 : 8191 ∉ P) : False := by
  classical
  have hz : Nat.Prime 41 := by norm_num
  obtain ⟨h3, h5, h5no, h3src⟩ := setup5 hP hz (by decide) E hm4
  have hK : ∀ c : ℕ, c.Prime → c ∣ 41 ^ e → c ∈ ({41} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨F1, _, F3, _, _, F6, _, _⟩ := facts hP hK E
  have h13 := OMA.Erdos1052H2Frontier.thirteen_mem_of_large_balance
    (Or.inr (Or.inl rfl)) hP hzP E hm4 hm (by omega)
  have h7 := F1 7 (by decide) (by decide) (by decide) 13 h13 (by decide)
  have hn31 : 31 ∉ P := fun h31 => kill_7_13_31 hP hz E h3 h5 h7 h13 h31
  let S : Finset ℕ := {3, 5, 7, 13, 127, 163, 1303}
  have hS : S ⊆ P := by
    intro p hp
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hcap : (2 : ℚ) ≤ (1 + 1 / (1285 : ℚ)) * ∏ q ∈ S, (1 + 1 / (q : ℚ)) := by
    norm_num [S, Finset.prod_insert, Finset.prod_singleton]
  have hcut := OMA.Erdos1052Z83.lower_prod_cutoff hP hz E hS hcap
  obtain ⟨s, hs, hds, hsmin⟩ := OMA.Erdos1052Z41Branch1303.source_at_least_166783
    hP hzP E hm4 hm he h127 h163 hn103
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ weight p ∧
      weight p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) :=
    fun p hp => weight_bounds (hP p hp).1.two_le (fun eq => hn31 (eq ▸ hp))
      (fun eq => hn3361 (eq ▸ hp)) (fun eq => hn8191 (eq ▸ hp))
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({41} : Finset ℕ) → q ∣ p + 1 → c ≤ q) →
      weight c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) →
      (1 + 1 / (c : ℚ)) * weight p ≤ weight c := by
    intro p hp c hc hd hl hne
    have hpp := (hP p hp).1
    have hodd := hpp.eq_two_or_odd.resolve_left (hP p hp).2
    have hwp := (hBd p hp).2
    have hsq {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hq41 : q ≠ 41) :=
      F6 q hq hq2 (Finset.notMem_singleton.mpr hq41) p hp
    by_cases h3' : c = 3
    · subst c
      rw [h3src p hp hd]
      norm_num [weight]
    by_cases h5' : c = 5
    · subst c
      exact (h5no p hp hd).elim
    by_cases h7' : c = 7
    · subst c
      rcases nx7 (z := 41) (by decide) hpp hd
        (hsq (by norm_num) (by decide) (by decide)) hl with rfl | hfar
      · norm_num [weight, b7]
      · exact far_step (c := 7) (N := 181) (by decide) hfar hwp
          (by norm_num [weight, b7, b13, b2131])
    by_cases h13' : c = 13
    · subst c
      rw [F3 13 (by norm_num) (by decide) (by decide) p hp 2131 h2131 hd (by decide)]
      norm_num [weight, b13]
    by_cases h127' : c = 127
    · subst c
      have hfar := supplier127_bound hpp hodd hd
        (hsq (by norm_num) (by decide) (by decide)) hl (by
          intro r hpr hlow hhigh hr163 hrd
          have hrP := F1 r hpr (by omega) (Finset.notMem_singleton.mpr (by omega)) p hp hrd
          have hrBound := hcut r hrP (by simp [S]; omega)
          have hs : r ≤ 1285 := by clear * - hhigh; omega
          exact (not_lt_of_ge hs) hrBound)
      exact far_step (c := 127) (N := 83311) (by decide) hfar hwp (by norm_num [weight, b127])
    by_cases h163' : c = 163
    · subst c
      rw [F3 163 (by norm_num) (by decide) (by decide) p hp 1303 h1303 hd (by decide)]
      norm_num [weight, b163]
    by_cases h1303' : c = 1303
    · subst c
      have heq := F3 1303 (by norm_num) (by decide) (by decide) p hp s hs hd hds
      have hfar : 166783 ≤ p := heq ▸ hsmin
      exact far_step (c := 1303) (N := 166783) (by decide) hfar hwp (by norm_num [weight, b1303])
    by_cases h2131' : c = 2131
    · subst c
      rcases kept_parent_cases hpp hodd (by norm_num) (by decide) hd
          (hsq (by norm_num) (by decide) (by decide)) hl (by decide) forms2131 with hnear | hfar
      · rw [Finset.mem_singleton.mp hnear] at hp
        exact (hn4261 hp).elim
      · exact far_step (c := 2131) (N := 17047) (by decide) hfar hwp (by norm_num [weight, b2131])
    have h31 : c ≠ 31 := fun eq => hn31 (eq ▸ hc)
    have h3361 : c ≠ 3361 := fun eq => hn3361 (eq ▸ hc)
    have h8191 : c ≠ 8191 := fun eq => hn8191 (eq ▸ hc)
    exact (hne (by simp [weight, h3', h5', h7', h13', h31, h127', h163', h1303', h2131', h3361, h8191])).elim
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen hP hK (by positivity) E weight hBd h4
  have hL := fun x hx => hP x (hLP hx)
  have hf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 41 :=
    fun x hx c hc h2 hd => Finset.mem_singleton.mp (hLleaf x hx c hc h2 hd)
  have hβ : ∀ x ∈ L, 1 ≤ weight x ∧
      weight x ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := by
    intro x hx
    obtain ⟨h1, h2⟩ := hBd x (hLP hx)
    have hp : (0 : ℚ) ≤ 1 / (x : ℚ) := by positivity
    exact ⟨by linarith, h2⟩
  let C := (weight 3 * weight 7 * weight 31 *
    weight 127 * weight 8191) * ((131072 / 131070) * (131072 / 131071))
  let U := L.filter (fun x => ¬ 41 ∣ x + 1)
  have hM : ∏ x ∈ U, weight x ≤ C := by
    apply mersenne_bound
    · intro x hx
      exact (hL x (Finset.mem_filter.mp hx).1).1
    · intro x hx
      obtain ⟨hLx, hnx⟩ := Finset.mem_filter.mp hx
      exact two_pow_of_no_odd_prime (fun c hc h2 hd => hnx (hf x hLx c hc h2 hd ▸ hd))
    · exact fun x hx => hβ x (Finset.mem_filter.mp hx).1
  have hZ : ∏ x ∈ L.filter (fun x => 41 ∣ x + 1), weight x ≤ leafCap :=
    leaves41 hL hf hβ
  have hC0 : 0 ≤ C := by
    norm_num [C, weight, b7, b13, b2131, b127]
  have hX : ∏ x ∈ L, weight x ≤ C * leafCap := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 41 ∣ x + 1), mul_comm]
    exact mul_le_mul hM hZ (Finset.prod_nonneg fun x hx =>
      zero_le_one.trans (hβ x (Finset.mem_filter.mp hx).1).1) hC0
  have hnum : (1 + 1 / (2 : ℚ) ^ 22) * (((1 + 41 ^ 32 : ℕ) : ℚ) / ((41 ^ 32 : ℕ) : ℚ)) *
      (C * leafCap) < 2 := by
    norm_num [C, weight, b7, b13, b2131, b127, leafCap,
      leafTail, b163, b1303]
  apply table_close hm ?_ (by positivity) (kk_le (by decide : 1 ≤ (41 : ℕ)) (le_refl 41) he) hC0
    (by norm_num [leafCap, leafTail, b163, b1303])
    (le_refl (leafCap)) hnum
  exact hmain.trans (mul_le_mul_of_nonneg_left hX (by positivity))

/-- When 2131 occurs, one of these three additional primes must occur. -/
theorem neighbor_exists {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 41 ∉ P)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h163 : 163 ∈ P) (hn103 : 103 ∉ P) (h2131 : 2131 ∈ P) :
    3361 ∈ P ∨ 4261 ∈ P ∨ 8191 ∈ P := by
  by_contra! hnone
  obtain ⟨hn3361, hn4261, hn8191⟩ := hnone
  have h1303 := OMA.Erdos1052Z41Requires1303.requires_1303 hP hzP E hm4 hm he h127 h163 hn103
  exact excludes_without_neighbors hP hzP E hm4 hm he h127 h163 hn103 h1303 h2131 hn3361 hn4261 hn8191

/-- The three alternatives in the 2131 branch are mutually exclusive. -/
theorem neighbors_of_2131 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 41 ∉ P)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h163 : 163 ∈ P) (hn103 : 103 ∉ P) (h2131 : 2131 ∈ P) :
    (3361 ∈ P ∧ 4261 ∉ P ∧ 8191 ∉ P) ∨ (4261 ∈ P ∧ 3361 ∉ P ∧ 8191 ∉ P) ∨
      (8191 ∈ P ∧ 3361 ∉ P ∧ 4261 ∉ P) := by
  have hz : Nat.Prime 41 := by norm_num
  obtain ⟨h3, h5, _, _⟩ := setup5 hP hz (by decide) E hm4
  have hK : ∀ c : ℕ, c.Prime → c ∣ 41 ^ e → c ∈ ({41} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨F1, _, _, _, _, _, _, _⟩ := facts hP hK E
  have h13 := OMA.Erdos1052H2Frontier.thirteen_mem_of_large_balance
    (Or.inr (Or.inl rfl)) hP hzP E hm4 hm (by omega)
  have h7 := F1 7 (by decide) (by decide) (by decide) 13 h13 (by decide)
  have h1303 := OMA.Erdos1052Z41Requires1303.requires_1303 hP hzP E hm4 hm he h127 h163 hn103
  let S : Finset ℕ := {3, 5, 7, 13, 127, 163, 1303, 2131}
  have hS : S ⊆ P := by
    intro p hp
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  rcases neighbor_exists hP hzP E hm4 hm he h127 h163 hn103 h2131 with h3361 | h4261 | h8191
  · have hcap : (2 : ℚ) ≤ (1 + 1 / (91096 : ℚ)) * ∏ p ∈ insert 3361 S, (1 + 1 / (p : ℚ)) := by
      norm_num [S, Finset.prod_insert, Finset.prod_singleton]
    have hcut := OMA.Erdos1052Z83.lower_prod_cutoff hP hz E (Finset.insert_subset h3361 hS) hcap
    exact Or.inl ⟨h3361, fun hp => (by decide : ¬ 91096 < 4261) (hcut _ hp (by decide)),
      fun hp => (by decide : ¬ 91096 < 8191) (hcut _ hp (by decide))⟩
  · have hcap : (2 : ℚ) ≤ (1 + 1 / (13548 : ℚ)) * ∏ p ∈ insert 4261 S, (1 + 1 / (p : ℚ)) := by
      norm_num [S, Finset.prod_insert, Finset.prod_singleton]
    have hcut := OMA.Erdos1052Z83.lower_prod_cutoff hP hz E (Finset.insert_subset h4261 hS) hcap
    exact Or.inr (Or.inl ⟨h4261, fun hp => (by decide : ¬ 13548 < 3361) (hcut _ hp (by decide)),
      fun hp => (by decide : ¬ 13548 < 8191) (hcut _ hp (by decide))⟩)
  · have hcap : (2 : ℚ) ≤ (1 + 1 / (5364 : ℚ)) * ∏ p ∈ insert 8191 S, (1 + 1 / (p : ℚ)) := by
      norm_num [S, Finset.prod_insert, Finset.prod_singleton]
    have hcut := OMA.Erdos1052Z83.lower_prod_cutoff hP hz E (Finset.insert_subset h8191 hS) hcap
    exact Or.inr (Or.inr ⟨h8191, fun hp => (by decide : ¬ 5364 < 3361) (hcut _ hp (by decide)),
      fun hp => (by decide : ¬ 5364 < 4261) (hcut _ hp (by decide))⟩)

end OMA.Erdos1052Z41With2131

