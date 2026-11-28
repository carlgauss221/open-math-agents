import Erdos1052H2RemainingCases

/-!
# Additional H2 constraints for Erdős 1052

For z = 23 the balance forces at least one of 8191 and 8461 in the
large-exponent case. The known simple primes give lower bounds for
further simple primes.

For z = 53 the balance and modular constraints bound the simple
prime suppliers of 127 and 421. They cannot both take their smallest
possible values.
-/

namespace OMA.Erdos1052H2Bounds

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (mersenne_small tail_bound)

private theorem next_mersenne {q k : ℕ} (hp : q.Prime) (hexp : q + 1 = 2 ^ k)
    (hlo : 8191 ≤ q) (hne : q ≠ 8191) : 131071 ≤ q := by
  have hk13 : 13 ≤ k := by
    by_contra hc
    have hl : 2 ^ k ≤ 2 ^ (12 : ℕ) :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    norm_num at hl
    omega
  have hk17 : 17 ≤ k := by
    by_contra hc
    have hcases : k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · norm_num at hexp
      exact hne (by omega)
    · norm_num at hexp
      have hq : q = 16383 := by omega
      subst q
      norm_num at hp
    · norm_num at hexp
      have hq : q = 32767 := by omega
      subst q
      norm_num at hp
    · norm_num at hexp
      have hq : q = 65535 := by omega
      subst q
      norm_num at hp
  have hl : 2 ^ (17 : ℕ) ≤ 2 ^ k :=
    Nat.pow_le_pow_right (by decide : 0 < 2) hk17
  norm_num at hl
  omega

/-- Separate the first large Mersenne prime, 8191. The remaining tail
starts at 131071, which tightens the previous Mersenne product estimate. -/
theorem mersenne_bound_without_8191 (β : ℕ → ℚ) (L : Finset ℕ) (hLp : ∀ q ∈ L, q.Prime)
    (hLm : ∀ q ∈ L, ∃ k, q + 1 = 2 ^ k)
    (hLβ : ∀ q ∈ L, 0 < β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1))
    (hno : 8191 ∉ L)
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127) :
    ∏ q ∈ L, β q ≤ (β 3 * β 7 * β 31 * β 127) * (32768 / 32767) := by
  classical
  have hsmall : ∏ q ∈ L.filter (fun q => q < 8191), β q ≤ β 3 * β 7 * β 31 * β 127 := by
    have hsub : L.filter (fun q => q < 8191) ⊆ ({3, 7, 31, 127} : Finset ℕ) := by
      intro q hq
      obtain ⟨hqL, hlt⟩ := Finset.mem_filter.mp hq
      obtain ⟨k, hk⟩ := hLm q hqL
      have hh := mersenne_small (hLp q hqL) hk hlt
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hh
    have h := Finset.prod_le_prod_of_subset_of_one_le (f := β) hsub
      (fun i hi => (hLβ i (Finset.mem_filter.mp hi).1).1.le) (fun i hi _ => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl
      · exact h1.1
      · exact h1.2.1
      · exact h1.2.2.1
      · exact h1.2.2.2)
    have he : ∏ q ∈ ({3, 7, 31, 127} : Finset ℕ), β q = β 3 * β 7 * β 31 * β 127 := by
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_singleton]
      ring
    rwa [he] at h
  let T := L.filter (fun q => ¬ q < 8191)
  have hinT : ∀ q ∈ T, q ∈ L ∧ 8191 ≤ q := by
    intro q hq
    have h := Finset.mem_filter.mp hq
    exact ⟨h.1, by omega⟩
  let U := T
  have hU : ∀ q ∈ U, q ∈ L ∧ 131071 ≤ q := by
    intro q hq
    obtain ⟨hql, hqlo⟩ := hinT q hq
    obtain ⟨k,hk⟩ := hLm q hql
    exact ⟨hql, next_mersenne (hLp q hql) hk hqlo (fun h => hno (h ▸ hql))⟩
  have htail : ∏ q ∈ U, β q ≤ (32768 / 32767 : ℚ) := by
    have hle : ∏ q ∈ U, β q ≤ ∏ q ∈ U, (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
      Finset.prod_le_prod (fun q hq => (hLβ q (hU q hq).1).1.le)
        (fun q hq => (hLβ q (hU q hq).1).2)
    have htb := tail_bound _ _ 131071 rfl (by norm_num) (fun q hq => (hU q hq).2)
      (fun q hq q' hq' hlt => by
        obtain ⟨k, hk⟩ := hLm q (hU q hq).1
        obtain ⟨k', hk'⟩ := hLm q' (hU q' hq').1
        have hkk : k < k' := by
          by_contra hc
          have : 2 ^ k' ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        have hpow : 2 ^ (k + 1) ≤ 2 ^ k' :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [pow_succ] at hpow
        omega)
    exact hle.trans (htb.trans (by norm_num))
  have hT : ∏ q ∈ T, β q ≤ (32768 / 32767 : ℚ) := htail
  rw [← Finset.prod_filter_mul_prod_filter_not L (fun q => q < 8191) β]
  apply mul_le_mul hsmall hT
  · exact Finset.prod_nonneg fun q hq => (hLβ q (hinT q hq).1).1.le
  · have h3 : (0 : ℚ) ≤ β 3 := zero_le_one.trans h1.1
    have h7 : (0 : ℚ) ≤ β 7 := zero_le_one.trans h1.2.1
    have h31 : (0 : ℚ) ≤ β 31 := zero_le_one.trans h1.2.2.1
    have h127 : (0 : ℚ) ≤ β 127 := zero_le_one.trans h1.2.2.2
    positivity

end OMA.Erdos1052H2Bounds

namespace OMA.Erdos1052Z23Next

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts master_gen two_pow_of_no_odd_prime one_add_le_B kernel_balance_one
    two_pow_mul_pow_of_odd_primes_eq zleaf_bound fiber_bound B_nonneg)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1
  (setup5 lower_kill kill_7_13_31 kill_7_13_103_127 nx7 nx13 far_step
    kept_parent_form table_close kk_le)
open OMA.Erdos1052H2Bounds (mersenne_bound_without_8191)

private def b733 : ℚ := (734 / 733) * (775514 / 775512)
private def b16927 : ℚ := (16928 / 16927) * (135416 / 135414)
private def b4231 : ℚ := (4232 / 4231) * (135392 / 135390)
private def b823 : ℚ := (824 / 823) * (105344 / 105342)
private def b103 : ℚ := (104 / 103) * b823
private def b13 : ℚ := (14 / 13) * b103
private def b7 : ℚ := (8 / 7) * b13
private def b367 : ℚ := (368 / 367) * b733
private def b1471 : ℚ := 1

private def weight (p : ℕ) : ℚ :=
  if p = 3 then 8 / 5 else if p = 5 then 6 / 5 else if p = 7 then b7 else
    if p = 13 then b13 else if p = 103 then b103 else if p = 31 ∨ p = 127 then 1 else
    if p = 367 then b367 else if p = 733 then b733 else if p = 1471 then b1471 else
    if p = 4231 then b4231 else if p = 823 then b823 else
    if p = 16927 then b16927 else
    ((p : ℚ) + 1) / ((p : ℚ) - 1)

private theorem weight_bounds {p : ℕ} (hp : 2 ≤ p) (h31 : p ≠ 31) (h127 : p ≠ 127)
    (h1471 : p ≠ 1471) :
    1 + 1 / (p : ℚ) ≤ weight p ∧ weight p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  by_cases h3 : p = 3
  · subst p; norm_num [weight]
  by_cases h5 : p = 5
  · subst p; norm_num [weight]
  by_cases h7 : p = 7
  · subst p; norm_num [weight, b7, b13, b103, b823]
  by_cases h13 : p = 13
  · subst p; norm_num [weight, b13, b103, b823]
  by_cases h103 : p = 103
  · subst p; norm_num [weight, b103, b823]
  by_cases h367 : p = 367
  · subst p; norm_num [weight, b367, b733]
  by_cases h733 : p = 733
  · subst p; norm_num [weight, b733]
  by_cases h4231 : p = 4231
  · subst p; norm_num [weight, b4231]
  by_cases h823 : p = 823
  · subst p; norm_num [weight, b823]
  by_cases h16927 : p = 16927
  · subst p; norm_num [weight, b16927]
  simp only [weight, if_neg h3, if_neg h5, if_neg h7, if_neg h13, if_neg h103,
    h31, h127, or_self, if_false, if_neg h367, if_neg h733, if_neg h1471, if_neg h4231, if_neg h823, if_neg h16927]
  exact ⟨one_add_le_B hp, le_rfl⟩

private theorem kept_parent_cases {p c N : ℕ} {near : Finset ℕ}
    (hp : p.Prime) (hodd : p % 2 = 1) (hc : c.Prime) (hc2 : c ≠ 2)
    (hd : c ∣ p + 1) (hsq : ¬ c * c ∣ p + 1)
    (hl : ∀ t : ℕ, t.Prime → t ≠ 2 → t ∉ ({23} : Finset ℕ) → t ∣ p + 1 → c ≤ t)
    (hN : N + 1 ≤ 2 * c * (c + 1))
    (hforms : ∀ i j : ℕ, (c * (2 ^ i * 23 ^ j) - 1).Prime →
      c * (2 ^ i * 23 ^ j) - 1 ∈ near ∨ N ≤ c * (2 ^ i * 23 ^ j) - 1) :
    p ∈ near ∨ N ≤ p := by
  rcases kept_parent_form (z := 23) hc hc2 hd hsq hodd hl with ⟨i, j, hij⟩ | hbig
  · have he : p = c * (2 ^ i * 23 ^ j) - 1 := by omega
    rw [he]
    exact hforms i j (he ▸ hp)
  · exact Or.inr (by omega)

private theorem parent_forms {c N i0 i1 : ℕ} {near : Finset ℕ}
    (hc : 3 ≤ c) (hcodd : c % 2 = 1)
    (hN0 : N + 1 ≤ c * 2 ^ i0) (hN1 : N + 1 ≤ c * (2 ^ i1 * 23))
    (hN2 : N + 1 ≤ c * (2 * 23 ^ 2))
    (hs0 : ∀ i : ℕ, i < i0 → (c * 2 ^ i - 1).Prime → c * 2 ^ i - 1 ∈ near)
    (hs1 : ∀ i : ℕ, i < i1 → (c * (2 ^ i * 23) - 1).Prime → c * (2 ^ i * 23) - 1 ∈ near) :
    ∀ i j : ℕ, (c * (2 ^ i * 23 ^ j) - 1).Prime →
      c * (2 ^ i * 23 ^ j) - 1 ∈ near ∨ N ≤ c * (2 ^ i * 23 ^ j) - 1 := by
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
      have h := hN1.trans (Nat.mul_le_mul_left c (Nat.mul_le_mul_right 23 hpow))
      omega
  by_cases hi : i = 0
  · subst i
    rw [pow_zero, one_mul] at hp ⊢
    exfalso
    have hodd : (c * 23 ^ j) % 2 = 1 := by
      rw [Nat.mul_mod, Nat.pow_mod, hcodd]
      norm_num
    have hzj : 23 ≤ (23 : ℕ) ^ j := Nat.le_self_pow hj0 23
    have hbig : 3 * 3 ≤ c * 23 ^ j := Nat.mul_le_mul hc (le_trans (by decide) hzj)
    rcases hp.eq_two_or_odd with h2 | h2 <;> omega
  right
  have h2i : 2 ≤ (2 : ℕ) ^ i :=
    (by decide : 2 ≤ 2 ^ 1).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hzj : (23 : ℕ) ^ 2 ≤ 23 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
  have h := hN2.trans (Nat.mul_le_mul_left c (Nat.mul_le_mul h2i hzj))
  omega

private theorem forms367 :
    ∀ i j : ℕ, (367 * (2 ^ i * 23 ^ j) - 1).Prime →
      367 * (2 ^ i * 23 ^ j) - 1 ∈ ({733} : Finset ℕ) ∨ 11743 ≤ 367 * (2 ^ i * 23 ^ j) - 1 := by
  apply parent_forms (i0 := 5) (i1 := 1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro i hi hp
    interval_cases i <;> first | decide | norm_num at hp
  · intro i hi hp
    have hi0 : i = 0 := by omega
    subst i
    norm_num at hp

private def tail : ℚ :=
  (376832 / 376830) * ((541696 / 541694) * ((1557376 / 1557374) * (23 ^ 4 / (23 ^ 4 - 3))))

private def exceptions : Finset ℕ := {367, 1471, 94207, 4231, 16927, 194671}

/-- In the first three powers of 23, the listed primes account for the small leaves. -/
private theorem tail_bound {R : Finset ℕ}
    (hRp : ∀ x ∈ R, x.Prime) (hRex : ∀ x ∈ R, x ∉ exceptions)
    (hform : ∀ x ∈ R, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ x + 1 = 2 ^ k * 23 ^ j) :
    ∏ x ∈ R, (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ tail := by
  classical
  choose! K J hKJ using hform
  let g := fun x => min (J x) 4
  let D := fun j => R.filter (fun x => g x = j)
  let B := fun x : ℕ => (((x : ℚ) + 1) / ((x : ℚ) - 1))
  have hmap : ∀ x ∈ R, g x ∈ ({1, 2, 3, 4} : Finset ℕ) := by
    intro x hx
    have h := (hKJ x hx).2.1
    simp only [Finset.mem_insert, Finset.mem_singleton, g]
    omega
  have hsplit : ∏ x ∈ R, B x = ∏ j ∈ ({1, 2, 3, 4} : Finset ℕ), ∏ x ∈ D j, B x :=
    (Finset.prod_fiberwise_of_maps_to hmap B).symm
  have hL {j s : ℕ} (hj : j < 4)
      (hsmall : ∀ k : ℕ, 1 ≤ k → k ≤ s → (2 ^ k * 23 ^ j - 1).Prime → 2 ^ k * 23 ^ j - 1 ∈ exceptions)
      (hpos : 3 ≤ 2 ^ s * 23 ^ j) :
      ∏ x ∈ D j, B x ≤ ((2 ^ s * 23 ^ j : ℕ) : ℚ) / (((2 ^ s * 23 ^ j : ℕ) : ℚ) - 2) := by
    apply fiber_bound hpos
    intro x hx
    obtain ⟨hxR, hgj⟩ := Finset.mem_filter.mp hx
    have hjx : J x = j := by
      change min (J x) 4 = j at hgj
      omega
    obtain ⟨hk, -, he⟩ := hKJ x hxR
    rw [hjx] at he
    have hs : s < K x := by
      by_contra! hk'
      have hx' : x = 2 ^ K x * 23 ^ j - 1 := by omega
      apply hRex x hxR
      rw [hx']
      exact hsmall (K x) hk hk' (hx' ▸ hRp x hxR)
    refine ⟨K x - s, by omega, ?_⟩
    rw [he, ← mul_assoc, ← pow_add]
    congr 2
    omega
  have h1 := hL (j := 1) (s := 14) (by decide) (by
    intro k hk hks hp
    interval_cases k <;> first | decide | norm_num at hp) (by decide)
  have h2 := hL (j := 2) (s := 10) (by decide) (by
    intro k hk hks hp
    interval_cases k <;> first | decide | norm_num at hp) (by decide)
  have h3 := hL (j := 3) (s := 7) (by decide) (by
    intro k hk hks hp
    interval_cases k <;> first | decide | norm_num at hp) (by decide)
  have h4 : ∏ x ∈ D 4, B x ≤ (23 : ℚ) ^ 4 / ((23 : ℚ) ^ 4 - 3) := by
    apply zleaf_bound (z := 23) (by decide) 4 (by decide)
    intro x hx
    obtain ⟨hxR, hgj⟩ := Finset.mem_filter.mp hx
    change min (J x) 4 = 4 at hgj
    obtain ⟨hk, -, he⟩ := hKJ x hxR
    exact ⟨K x, J x, hk, by omega, he⟩
  have hn (j : ℕ) : 0 ≤ ∏ x ∈ D j, B x :=
    Finset.prod_nonneg fun x hx => B_nonneg (hRp x (Finset.mem_filter.mp hx).1).one_lt.le
  change (∏ x ∈ R, B x) ≤ tail
  rw [hsplit, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_singleton]
  norm_num at h1 h2 h3 h4
  have h := mul_le_mul h1 (mul_le_mul h2 (mul_le_mul h3 h4 (hn 4) (by norm_num))
    (mul_nonneg (hn 3) (hn 4)) (by norm_num)) (mul_nonneg (hn 2) (mul_nonneg (hn 3) (hn 4))) (by norm_num)
  norm_num [tail] at h ⊢
  exact h

private def initialLeafWeight : ℚ :=
  b367 * (b1471 * ((94208 / 94206) * (b4231 * (b16927 * (194672 / 194670)))))

private def leafBound : ℚ := initialLeafWeight * tail

private theorem leaves23 {L : Finset ℕ}
    (hLp : ∀ x ∈ L, x.Prime ∧ x ≠ 2)
    (hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 23)
    (hβ : ∀ x ∈ L, 1 ≤ weight x ∧ weight x ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1)) :
    ∏ x ∈ L.filter (fun x => 23 ∣ x + 1), weight x ≤ leafBound := by
  classical
  let Q := L.filter (fun x => 23 ∣ x + 1)
  let R := Q.filter (fun x => x ∉ exceptions)
  have hRsub : R ⊆ L := fun x hx => (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
  have htail := tail_bound (fun x hx => (hLp x (hRsub hx)).1)
    (fun x hx => (Finset.mem_filter.mp hx).2)
    (fun x hx => by
      have hxL := hRsub hx
      have hz := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
      obtain ⟨k, j, he⟩ := two_pow_mul_pow_of_odd_primes_eq (M := x + 1) (z := 23)
        (by omega) (hleaf x hxL)
      refine ⟨k, j, ?_, ?_, he⟩
      · by_contra! hk
        have hk0 : k = 0 := by omega
        rw [hk0, pow_zero, one_mul] at he
        have ho := (hLp x hxL).1.eq_two_or_odd.resolve_left (hLp x hxL).2
        have hzo : (23 ^ j : ℕ) % 2 = 1 := by rw [Nat.pow_mod]; norm_num
        omega
      · by_contra! hj
        have hj0 : j = 0 := by omega
        rw [hj0, pow_zero, mul_one] at he
        rw [he] at hz
        have hprim : Nat.Prime 23 := by norm_num
        have hh := (Nat.prime_dvd_prime_iff_eq hprim Nat.prime_two).mp (hprim.dvd_of_dvd_pow hz)
        omega)
  have hsub : Q ⊆ exceptions ∪ R := by
    intro x hx
    by_cases hm : x ∈ exceptions
    · exact Finset.mem_union_left _ hm
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, hm⟩)
  have hdis : Disjoint exceptions R := Finset.disjoint_left.mpr (fun x hx hxR =>
    (Finset.mem_filter.mp hxR).2 hx)
  have hK : ∏ x ∈ exceptions, weight x = initialLeafWeight := by
    unfold exceptions
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    norm_num [initialLeafWeight, weight]
  have hleft : ∏ x ∈ Q, weight x ≤ initialLeafWeight * ∏ x ∈ R, weight x := by
    have h := Finset.prod_le_prod_of_subset_of_one_le (f := weight) hsub
      (fun x hx => zero_le_one.trans (hβ x (Finset.mem_filter.mp hx).1).1)
      (fun x hx _ => by
        rcases Finset.mem_union.mp hx with hxE | hxR
        · simp only [exceptions, Finset.mem_insert, Finset.mem_singleton] at hxE
          rcases hxE with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [weight, b367, b1471, b733, b4231, b16927]
        · exact (hβ x (hRsub hxR)).1)
    rwa [Finset.prod_union hdis, hK] at h
  have hright : ∏ x ∈ R, weight x ≤ ∏ x ∈ R, (((x : ℚ) + 1) / ((x : ℚ) - 1)) :=
    Finset.prod_le_prod (fun x hx => zero_le_one.trans (hβ x (hRsub hx)).1)
      (fun x hx => (hβ x (hRsub hx)).2)
  exact hleft.trans (mul_le_mul_of_nonneg_left (hright.trans htail) (by norm_num [initialLeafWeight, b367, b1471, b733, b4231, b16927]))

private theorem forms103 : ∀ i j : ℕ, (103 * (2 ^ i * 23 ^ j) - 1).Prime →
    103 * (2 ^ i * 23 ^ j) - 1 ∈ ({823} : Finset ℕ) ∨
      13183 ≤ 103 * (2 ^ i * 23 ^ j) - 1 := by
  apply parent_forms (i0 := 7) (i1 := 3) (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro i hi hp
    interval_cases i <;> first | decide | norm_num at hp
  · intro i hi hp
    interval_cases i <;> norm_num at hp

private theorem forms733 : ∀ i j : ℕ, (733 * (2 ^ i * 23 ^ j) - 1).Prime →
    733 * (2 ^ i * 23 ^ j) - 1 ∈ (∅ : Finset ℕ) ∨
      775513 ≤ 733 * (2 ^ i * 23 ^ j) - 1 := by
  apply parent_forms (i0 := 11) (i1 := 6) (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro i hi hp
    interval_cases i <;> norm_num at hp
  · intro i hi hp
    interval_cases i <;> norm_num at hp

private theorem forms823 : ∀ i j : ℕ, (823 * (2 ^ i * 23 ^ j) - 1).Prime →
    823 * (2 ^ i * 23 ^ j) - 1 ∈ (∅ : Finset ℕ) ∨ 105343 ≤ 823 * (2 ^ i * 23 ^ j) - 1 := by
  apply parent_forms (i0 := 7) (i1 := 3) (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro i hi hp
    interval_cases i <;> norm_num at hp
  · intro i hi hp
    interval_cases i <;> norm_num at hp

private theorem forms16927 : ∀ i j : ℕ, (16927 * (2 ^ i * 23 ^ j) - 1).Prime →
    16927 * (2 ^ i * 23 ^ j) - 1 ∈ (∅ : Finset ℕ) ∨
      135415 ≤ 16927 * (2 ^ i * 23 ^ j) - 1 := by
  apply parent_forms (i0 := 3) (i1 := 0) (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro i hi hp
    interval_cases i <;> norm_num at hp
  · intro i hi hp
    omega

private theorem forms4231 : ∀ i j : ℕ, (4231 * (2 ^ i * 23 ^ j) - 1).Prime →
    4231 * (2 ^ i * 23 ^ j) - 1 ∈ ({8461} : Finset ℕ) ∨
      135391 ≤ 4231 * (2 ^ i * 23 ^ j) - 1 := by
  apply parent_forms (i0 := 5) (i1 := 1) (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro i hi hp
    interval_cases i <;> first | decide | norm_num at hp
  · intro i hi hp
    interval_cases i <;> norm_num at hp

/-- In the large z = 23 case with no factor 1471, the balance requires 8191 or 8461. -/
theorem excludes_large_balance_without_8191_and_8461 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 23 ∉ P)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 3 ≤ e) (h103P : 103 ∈ P) (hn1471 : 1471 ∉ P) (hn8191 : 8191 ∉ P) (hn8461 : 8461 ∉ P) : False := by
  classical
  have hz : Nat.Prime 23 := by norm_num
  obtain ⟨h3P, h5P, h5no, h3src⟩ := setup5 hP hz (by decide) E hm4
  have hK : ∀ c : ℕ, c.Prime → c ∣ 23 ^ e → c ∈ ({23} : Finset ℕ) := fun c hc hd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨F1, -, -, -, -, F6, -, -⟩ := facts hP hK E
  have hcz : ∀ c ∈ P, c ∉ ({23} : Finset ℕ) := fun c hc hcz =>
    hzP (Finset.mem_singleton.mp hcz ▸ hc)
  have h13P : 13 ∈ P := F1 13 (by decide) (by decide) (by decide) 103 h103P (by decide)
  have h7P : 7 ∈ P := F1 7 (by decide) (by decide) (by decide) 13 h13P (by decide)
  have hn31 : 31 ∉ P := fun h31 => kill_7_13_31 hP hz E h3P h5P h7P h13P h31
  have hn127 : 127 ∉ P := fun h127 => kill_7_13_103_127 hP hz E h3P h5P h7P h13P h103P h127
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ weight p ∧
      weight p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) :=
    fun p hp => weight_bounds (hP p hp).1.two_le
      (fun heq => hn31 (heq ▸ hp)) (fun heq => hn127 (heq ▸ hp))
      (fun heq => hn1471 (heq ▸ hp))
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({23} : Finset ℕ) → q ∣ p + 1 → c ≤ q) →
      weight c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) →
      (1 + 1 / (c : ℚ)) * weight p ≤ weight c := by
    intro p hp c hc hd hl hne
    have hpp := (hP p hp).1
    have hodd := hpp.eq_two_or_odd.resolve_left (hP p hp).2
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
      rcases nx7 (z := 23) (by decide) hpp hd
        (F6 7 (by decide) (by decide) (hcz 7 hc) p hp) hl with rfl | hfar
      · norm_num [weight, b7]
      · exact far_step (c := 7) (N := 181) (by decide) hfar hwp
          (by norm_num [weight, b7, b13, b103, b823])
    by_cases h13 : c = 13
    · subst c
      rcases nx13 (z := 23) (by decide) hpp hd
        (F6 13 (by decide) (by decide) (hcz 13 hc) p hp) hl with rfl | hfar
      · norm_num [weight, b13]
      · exact far_step (c := 13) (N := 883) (by decide) hfar hwp
          (by norm_num [weight, b13, b103, b823])
    by_cases h103 : c = 103
    · subst c
      rcases kept_parent_cases hpp hodd (by norm_num) (by decide) hd
          (F6 103 (by norm_num) (by decide) (hcz 103 hc) p hp) hl (by decide)
          forms103 with hnear | hfar
      · have h : p = 823 := Finset.mem_singleton.mp hnear
        subst p
        norm_num [weight, b103]
      · exact far_step (c := 103) (N := 13183) (by decide) hfar hwp
          (by norm_num [weight, b103, b823])
    by_cases h367 : c = 367
    · subst c
      rcases kept_parent_cases hpp hodd (by norm_num) (by decide) hd
          (F6 367 (by norm_num) (by decide) (hcz 367 hc) p hp) hl (by decide)
          forms367 with hnear | hfar
      · have h : p = 733 := Finset.mem_singleton.mp hnear
        subst p
        norm_num [weight, b367]
      · exact far_step (c := 367) (N := 11743) (by decide) hfar hwp (by norm_num [weight, b367, b733])
    by_cases h733 : c = 733
    · subst c
      rcases kept_parent_cases hpp hodd (by norm_num) (by decide) hd
          (F6 733 (by norm_num) (by decide) (hcz 733 hc) p hp) hl (by decide)
          forms733 with hnear | hfar
      · simp at hnear
      · exact far_step (c := 733) (N := 775513) (by decide) hfar hwp (by norm_num [weight, b733])
    by_cases h823 : c = 823
    · subst c
      rcases kept_parent_cases hpp hodd (by norm_num) (by decide) hd
          (F6 823 (by norm_num) (by decide) (hcz 823 hc) p hp) hl (by decide)
          forms823 with hnear | hfar
      · simp at hnear
      · exact far_step (c := 823) (N := 105343) (by decide) hfar hwp (by norm_num [weight, b823])
    by_cases h16927 : c = 16927
    · subst c
      rcases kept_parent_cases hpp hodd (by norm_num) (by decide) hd
          (F6 16927 (by norm_num) (by decide) (hcz 16927 hc) p hp) hl (by decide)
          forms16927 with hnear | hfar
      · simp at hnear
      · exact far_step (c := 16927) (N := 135415) (by decide) hfar hwp (by norm_num [weight, b16927])
    by_cases h4231 : c = 4231
    · subst c
      rcases kept_parent_cases hpp hodd (by norm_num) (by decide) hd
          (F6 4231 (by norm_num) (by decide) (hcz 4231 hc) p hp) hl (by decide)
          forms4231 with hnear | hfar
      · have hp_eq : p = 8461 := Finset.mem_singleton.mp hnear
        subst p
        exact (hn8461 hp).elim
      · exact far_step (c := 4231) (N := 135391) (by decide) hfar hwp
          (by norm_num [weight, b4231])
    have h1471 : c ≠ 1471 := fun heq => hn1471 (heq ▸ hc)
    have h31 : c ≠ 31 := fun heq => hn31 (heq ▸ hc)
    have h127 : c ≠ 127 := fun heq => hn127 (heq ▸ hc)
    exact (hne (by simp [weight, h3, h5, h7, h13, h103, h31, h127, h367, h733, h1471, h4231, h823, h16927])).elim
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen hP hK (by positivity) E weight hBd h4
  have hL := fun x hx => hP x (hLP hx)
  have hf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 23 :=
    fun x hx c hc h2 hd => Finset.mem_singleton.mp (hLleaf x hx c hc h2 hd)
  have hβ : ∀ x ∈ L, 1 ≤ weight x ∧
      weight x ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := by
    intro x hx
    obtain ⟨h1,h2⟩ := hBd x (hLP hx)
    refine ⟨?_, h2⟩
    have hp : (0 : ℚ) ≤ 1 / (x : ℚ) := by positivity
    linarith
  let C := (weight 3 * weight 7 * weight 31 * weight 127) * (32768 / 32767)
  have hM : ∏ x ∈ L.filter (fun x => ¬ 23 ∣ x + 1), weight x ≤ C := by
    apply mersenne_bound_without_8191
    · intro x hx
      exact (hL x (Finset.mem_filter.mp hx).1).1
    · intro x hx
      obtain ⟨hLx, hnx⟩ := Finset.mem_filter.mp hx
      exact two_pow_of_no_odd_prime (fun c hc h2 hd => hnx (hf x hLx c hc h2 hd ▸ hd))
    · intro x hx
      obtain ⟨h1,h2⟩ := hβ x (Finset.mem_filter.mp hx).1
      exact ⟨zero_lt_one.trans_le h1, h2⟩
    · intro h
      exact hn8191 (hLP (Finset.mem_filter.mp h).1)
    · norm_num [weight, b7, b13, b103, b823]
  have hZ : ∏ x ∈ L.filter (fun x => 23 ∣ x + 1), weight x ≤ leafBound := leaves23 hL hf hβ
  have hC0 : 0 ≤ C := by norm_num [C, weight, b7, b13, b103, b823]
  have hX : ∏ x ∈ L, weight x ≤ C * leafBound := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 23 ∣ x + 1), mul_comm]
    exact mul_le_mul hM hZ (Finset.prod_nonneg fun x hx =>
      zero_le_one.trans (hβ x (Finset.mem_filter.mp hx).1).1) hC0
  have hnum : (1 + 1 / (2 : ℚ) ^ 22) * (((1 + 23 ^ 3 : ℕ) : ℚ) / ((23 ^ 3 : ℕ) : ℚ)) *
      (C * leafBound) < 2 := by norm_num [C, weight, b7, b13, b103, b823, leafBound,
        initialLeafWeight, tail, b367, b1471, b733, b4231, b16927]
  apply table_close hm ?_ (by positivity) (kk_le (by decide : 1 ≤ (23 : ℕ)) (le_refl 23) he)
    hC0 (by norm_num [leafBound, initialLeafWeight, tail, b367, b1471, b733, b4231, b16927]) (le_refl leafBound) hnum
  exact hmain.trans (mul_le_mul_of_nonneg_left hX (by positivity))

/-- If the repeated odd prime is 23 and H2 has 2-exponent greater than 21,
then either 8191 or 8461 divides the number. -/
theorem alternatives_of_large_h2 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 23)
    (he : n.factorization 23 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) : 8191 ∣ n ∨ 8461 ∣ n := by
  have hz : Nat.Prime 23 := by norm_num
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  have hzpf := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({23} : Finset ℕ))
  have hzP : 23 ∉ P := fun hm => (Finset.mem_filter.mp hm).2 (Finset.mem_singleton_self 23)
  have memP (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (hp23 : p ≠ 23) (hd : p ∣ n) : p ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h2, Nat.mem_primeFactors.mpr ⟨hp, hd, h.2.ne'⟩⟩,
      fun ht => hp23 (Finset.mem_singleton.mp ht)⟩
  have h103 := (OMA.Erdos1052Z23.h2_z23_large_requires_103 h hS he h4 ha).1
  have h103P := memP 103 (by norm_num) (by decide) (by decide) h103
  have he2 : 2 ≤ n.factorization 23 :=
    (hz.pow_dvd_iff_le_factorization h.2.ne').mp ((hS 23).mpr rfl).2.2
  have d823 := OMA.Erdos1052Z23Requires823.divisor_823_of_large_h2 h hS he h4 ha
  have d733 := (OMA.Erdos1052Z23No733.divisors_of_large_h2 h hS he h4 ha).1
  have h823P := memP 823 (by norm_num) (by decide) (by decide) d823
  have h733P := memP 733 (by norm_num) (by decide) (by decide) d733
  have bound := (OMA.Erdos1052Z23No733.additional_simple_prime_bounds hP E h4 h103P h733P).2.1 h823P
  have hn1471 : 1471 ∉ P := by
    intro h1471
    have hn : 1471 ∉ insert 823 OMA.Erdos1052Z23No733.requiredSimplePrimes := by decide
    exact (by decide : ¬ 1840 ≤ 1471) (bound 1471 h1471 hn)
  by_contra! hd
  exact excludes_large_balance_without_8191_and_8461 hP hzP E h4 (by omega) (by omega) h103P hn1471
    (fun hmem => hd.1 ((Nat.mem_primeFactors.mp (Finset.mem_of_mem_erase (Finset.mem_filter.mp hmem).1)).2.1))
    (fun hmem => hd.2 ((Nat.mem_primeFactors.mp (Finset.mem_of_mem_erase (Finset.mem_filter.mp hmem).1)).2.1))

end OMA.Erdos1052Z23Next

namespace OMA.Erdos1052Z23Requires4231

open scoped BigOperators
open OMA.Erdos1052Z83 (lower_prod_cutoff)

def largeCasePrimes : Finset ℕ := {3, 5, 7, 13, 103, 367, 733, 823, 4231}

/-- Lower bounds for simple primes outside the compulsory core, including
when one or both of its next possible extensions are present. -/
theorem additional_prime_bounds {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hS : largeCasePrimes ⊆ P) :
    (∀ p ∈ P, p ∉ largeCasePrimes → 3255 ≤ p) ∧
    (8191 ∈ P → ∀ p ∈ P, p ∉ insert 8191 largeCasePrimes → 5402 ≤ p) ∧
    (8461 ∈ P → ∀ p ∈ P, p ∉ insert 8461 largeCasePrimes → 5290 ≤ p) ∧
    (8191 ∈ P → 8461 ∈ P → ∀ p ∈ P, p ∉ insert 8191 (insert 8461 largeCasePrimes) →
      14937 ≤ p) := by
  have hz : Nat.Prime 23 := by norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hc : (2 : ℚ) ≤ (1 + 1 / (3254 : ℚ)) *
        ∏ p ∈ largeCasePrimes, (1 + 1 / (p : ℚ)) := by
      norm_num [largeCasePrimes, Finset.prod_insert, Finset.prod_singleton]
    exact fun p hp hn => Nat.succ_le_of_lt (lower_prod_cutoff hP hz E hS hc p hp hn)
  · intro h8191
    have hc : (2 : ℚ) ≤ (1 + 1 / (5401 : ℚ)) *
        ∏ p ∈ insert 8191 largeCasePrimes, (1 + 1 / (p : ℚ)) := by
      norm_num [largeCasePrimes, Finset.prod_insert, Finset.prod_singleton]
    exact fun p hp hn => Nat.succ_le_of_lt
      (lower_prod_cutoff hP hz E (Finset.insert_subset h8191 hS) hc p hp hn)
  · intro h8461
    have hc : (2 : ℚ) ≤ (1 + 1 / (5289 : ℚ)) *
        ∏ p ∈ insert 8461 largeCasePrimes, (1 + 1 / (p : ℚ)) := by
      norm_num [largeCasePrimes, Finset.prod_insert, Finset.prod_singleton]
    exact fun p hp hn => Nat.succ_le_of_lt
      (lower_prod_cutoff hP hz E (Finset.insert_subset h8461 hS) hc p hp hn)
  · intro h8191 h8461
    have hc : (2 : ℚ) ≤ (1 + 1 / (14936 : ℚ)) *
        ∏ p ∈ insert 8191 (insert 8461 largeCasePrimes), (1 + 1 / (p : ℚ)) := by
      norm_num [largeCasePrimes, Finset.prod_insert, Finset.prod_singleton]
    exact fun p hp hn => Nat.succ_le_of_lt (lower_prod_cutoff hP hz E
      (Finset.insert_subset h8191 (Finset.insert_subset h8461 hS)) hc p hp hn)

end OMA.Erdos1052Z23Requires4231

namespace OMA.Erdos1052Z53With421

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)

private def excludedMultipliers : List ℕ := [3, 5, 7, 11, 17, 37, 61]
private def witnessDivisors : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79,
   83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173,
   179, 181, 191, 193, 197, 199, 211, 223, 227, 229]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem multiplier_certificates :
    (List.range' 1 127).all (fun k =>
      witnessDivisors.any (fun d => decide (1 < d ∧ d < 421 * k - 1 ∧ d ∣ 421 * k - 1)) ||
      decide (k = 104) || excludedMultipliers.any (fun r => decide (r ∣ k))) = true := by
  decide

/-- Below 53887 the only possible simple supplier for 421 is 43783. -/
theorem supplier_421_eq_or_large {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ r ∈ P, r)
    (hm : m % 4 = 2) (ha : 22 ≤ m) (he : 3 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (hp : p ∈ P) (hdiv : 421 ∣ p + 1) :
    p = 43783 ∨ 53887 ≤ p := by
  by_cases hbig : 53887 ≤ p
  · exact Or.inr hbig
  left
  obtain ⟨k, hk⟩ := hdiv
  have hklo : 1 ≤ k := by omega
  have hkhi : k < 128 := by omega
  have hpEq : p = 421 * k - 1 := by omega
  have hmem : k ∈ List.range' 1 127 := List.mem_range'_1.mpr ⟨hklo, hkhi⟩
  have ht := List.all_eq_true.mp multiplier_certificates k hmem
  simp only [Bool.or_eq_true, decide_eq_true_eq] at ht
  rcases ht with (hcomp | hnear) | hbad
  · obtain ⟨d, _, htest⟩ := List.any_eq_true.mp hcomp
    obtain ⟨hd1, hdlt, hdvd⟩ := of_decide_eq_true htest
    have hdvd' : d ∣ p := hpEq ▸ hdvd
    rcases (Nat.dvd_prime (hP p hp).1).mp hdvd' with h | h <;> omega
  · omega
  · exfalso
    obtain ⟨r, hr, htest⟩ := List.any_eq_true.mp hbad
    have hd : r ∣ p + 1 := hk.symm ▸ (of_decide_eq_true htest).mul_left 421
    have hz : Nat.Prime 53 := by norm_num
    obtain ⟨_, _, h5no, h3src⟩ := setup5 hP hz (by decide) E hm
    have hK : ∀ c : ℕ, c.Prime → c ∣ 53 ^ e → c ∈ ({53} : Finset ℕ) :=
      fun c hc hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
    obtain ⟨F1, _, F3, _, _, _, _, _⟩ := facts hP hK E
    have h13 := OMA.Erdos1052H2Frontier.thirteen_mem_of_large_balance
      (Or.inr (Or.inr rfl)) hP hzP E hm ha he
    have hcut := (additional_simple_prime_bounds hP hzP E hm ha he h127 h421).1
    have hout (t : ℕ) (ht : t.Prime) (ht2 : t ≠ 2) (htz : t ∉ ({53} : Finset ℕ))
        (htS : t ∉ requiredSimplePrimes) (htsmall : t < 1784) (htd : t ∣ p + 1) : False :=
      (not_le_of_gt htsmall) (hcut t (F1 t ht ht2 htz p hp htd) htS)
    simp only [excludedMultipliers, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have h := h3src p hp hd
      omega
    · exact h5no p hp hd
    · have h := F3 7 (by decide) (by decide) (by decide) p hp 13 h13 hd (by decide)
      omega
    · exact hout 11 (by decide) (by decide) (by decide) (by decide) (by decide) hd
    · exact hout 17 (by decide) (by decide) (by decide) (by decide) (by decide) hd
    · exact hout 37 (by decide) (by decide) (by decide) (by decide) (by decide) hd
    · exact hout 61 (by decide) (by decide) (by decide) (by decide) (by decide) hd

end OMA.Erdos1052Z53With421

namespace OMA.Erdos1052Z53With421

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)

private def supplier127CompositeDivisors : List ℕ :=
  [
    2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53,
    59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 131, 137,
    139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 227, 229,
    233, 239, 241, 251, 257, 269, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337,
    347, 353, 359, 367, 373, 379, 383, 389, 397, 409, 431, 433, 463, 479, 487, 491,
    509, 521, 619]
private def supplier127ForbiddenDivisors : List ℕ :=
  [
    3, 5, 7, 11, 17, 19, 23, 29, 31, 37, 41, 61, 67, 71, 73, 79,
    89, 97, 101, 103, 127, 139, 149, 157, 179, 191, 193, 199, 211, 229, 251, 269,
    277, 283, 307, 313, 337, 367, 373, 409, 419, 431, 461, 491, 503, 541, 547, 593,
    641, 643, 659, 683, 719, 751, 761, 811, 839, 853, 937, 1051, 1063, 1213, 1231, 1423,
    1543]

private def supplier127Sieve (k : ℕ) : Bool :=
  supplier127CompositeDivisors.any (fun d => decide (1 < d ∧ d < 127 * k - 1 ∧ d ∣ 127 * k - 1)) ||
    decide (k = 26) || supplier127ForbiddenDivisors.any (fun q => decide (q ∣ k))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 30000000 in
private theorem supplier127_sieve_certificate :
    (List.range' 1 3391).all supplier127Sieve = true := by
  decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
private theorem supplier127_forbidden_data :
    supplier127ForbiddenDivisors.all
      (fun r => decide (r.Prime ∧ r ≠ 2 ∧ r ≠ 53 ∧ r < 1784 ∧ r ≠ 13 ∧ r ≠ 421)) = true := by
  decide

/-- Below 430783 the only possible simple supplier for 127 is 3301. -/
theorem supplier_127_eq_or_large {m e p : ℕ} {P : Finset ℕ}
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
  have hklo : 1 ≤ k := by omega
  have hkhi : k < 3392 := by omega
  have hpEq : p = 127 * k - 1 := by omega
  have hmem : k ∈ List.range' 1 3391 := List.mem_range'_1.mpr ⟨hklo, hkhi⟩
  have ht := List.all_eq_true.mp supplier127_sieve_certificate k hmem
  simp only [supplier127Sieve, Bool.or_eq_true, decide_eq_true_eq] at ht
  rcases ht with (hcomp | hnear) | hbad
  · obtain ⟨d, _, htest⟩ := List.any_eq_true.mp hcomp
    obtain ⟨hd1, hdlt, hdvd⟩ := of_decide_eq_true htest
    have hdvd' : d ∣ p := hpEq ▸ hdvd
    rcases (Nat.dvd_prime (hP p hp).1).mp hdvd' with h | h <;> omega
  · omega
  · exfalso
    obtain ⟨r, hr, htest⟩ := List.any_eq_true.mp hbad
    have hrk : r ∣ k := of_decide_eq_true htest
    have hd : r ∣ p + 1 := hk.symm ▸ hrk.mul_left 127
    obtain ⟨hrPr, hr2, hr53, hrsmall, hr13, hr421⟩ :=
      of_decide_eq_true (List.all_eq_true.mp supplier127_forbidden_data r hr)
    have hz : Nat.Prime 53 := by norm_num
    obtain ⟨_, _, h5no, h3src⟩ := setup5 hP hz (by decide) E hm
    have hK : ∀ c : ℕ, c.Prime → c ∣ 53 ^ e → c ∈ ({53} : Finset ℕ) :=
      fun c hc hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
    obtain ⟨F1, _, F3, _, _, F7, _, _⟩ := facts hP hK E
    have h13 := OMA.Erdos1052H2Frontier.thirteen_mem_of_large_balance
      (Or.inr (Or.inr rfl)) hP hzP E hm ha he
    by_cases hr3 : r = 3
    · have h := h3src p hp (by simpa only [hr3] using hd)
      omega
    by_cases hr5 : r = 5
    · exact h5no p hp (by simpa only [hr5] using hd)
    by_cases hr7 : r = 7
    · have h := F3 7 (by decide) (by decide) (by decide) p hp 13 h13
        (by simpa only [hr7] using hd) (by decide)
      omega
    by_cases hr127 : r = 127
    · have h127k : 127 ∣ k := by simpa only [hr127] using hrk
      exact F7 127 (by decide) (by decide) (by decide) p hp
        (hk.symm ▸ Nat.mul_dvd_mul_left 127 h127k)
    by_cases hr211 : r = 211
    · have h := F3 211 (by norm_num) (by decide) (by decide) p hp 421 h421
        (by simpa only [hr211] using hd) (by decide)
      omega
    have hS : r ∉ requiredSimplePrimes := by
      simp [requiredSimplePrimes, hr3, hr5, hr7, hr13, hr127, hr211, hr421]
    have hP' : r ∈ P := F1 r hrPr hr2 (Finset.notMem_singleton.mpr hr53) p hp hd
    exact (not_le_of_gt hrsmall) ((additional_simple_prime_bounds hP hzP E hm ha he h127 h421).1 r hP' hS)

end OMA.Erdos1052Z53With421

namespace OMA.Erdos1052Z53With421

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)

/-- Bounds for the simple primes supplying 127 and 421. Their least possible
values cannot occur together because both would supply 13. -/
theorem simple_supplier_bounds {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ r ∈ P, r)
    (hm4 : m % 4 = 2) (hm20 : m % 20 ≠ 10) (ha : 22 ≤ m) (he : 3 ≤ e)
    (he32 : 32 ∣ e) (h127 : 127 ∈ P) (h421 : 421 ∈ P) :
    ∃ p ∈ P, ∃ q ∈ P, 127 ∣ p + 1 ∧ 421 ∣ q + 1 ∧
      ((p = 3301 ∧ 53887 ≤ q) ∨ (430783 ≤ p ∧ 43783 ≤ q)) := by
  obtain ⟨⟨p, hp, hp127⟩, ⟨q, hq, hq421⟩⟩ := required_simple_suppliers E hm4 hm20 he32 h127 h421
  refine ⟨p, hp, q, hq, hp127, hq421, ?_⟩
  have hpB := supplier_127_eq_or_large hP hzP E hm4 ha he h127 h421 hp hp127
  have hqB := supplier_421_eq_or_large hP hzP E hm4 ha he h127 h421 hq hq421
  rcases hpB with hpB | hpB
  · rcases hqB with hqB | hqB
    · subst p
      subst q
      exfalso
      have hz : Nat.Prime 53 := by norm_num
      have hK : ∀ c : ℕ, c.Prime → c ∣ 53 ^ e → c ∈ ({53} : Finset ℕ) :=
        fun c hc hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
      obtain ⟨_, _, F3, _, _, _, _, _⟩ := facts hP hK E
      have heq := F3 13 (by decide) (by decide) (by decide) 3301 hp 43783 hq (by decide) (by decide)
      omega
    · exact Or.inl ⟨hpB, hqB⟩
  · exact Or.inr ⟨hpB, by omega⟩

end OMA.Erdos1052Z53With421

namespace OMA.Erdos1052Z23Requires4231

open scoped BigOperators
open OMA.Erdos1052Z83 (lower_prod_cutoff)

private def extendedCore : Finset ℕ := insert 8191 (insert 8461 largeCasePrimes)

/-- Adding either 16921 or 16927 to the case containing 8191 and 8461
forces a six-digit lower bound on the next simple prime. -/
theorem extension_prime_bounds {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hS : largeCasePrimes ⊆ P) (h8191 : 8191 ∈ P) (h8461 : 8461 ∈ P) :
    (16921 ∈ P → ∀ p ∈ P, p ∉ insert 16921 extendedCore → 127385 ≤ p) ∧
    (16927 ∈ P → ∀ p ∈ P, p ∉ insert 16927 extendedCore → 127046 ≤ p) := by
  have hz : Nat.Prime 23 := by norm_num
  have hT : extendedCore ⊆ P := Finset.insert_subset h8191 (Finset.insert_subset h8461 hS)
  constructor
  · intro h16921
    have hc : (2 : ℚ) ≤ (1 + 1 / (127384 : ℚ)) *
        ∏ p ∈ insert 16921 extendedCore, (1 + 1 / (p : ℚ)) := by
      norm_num [largeCasePrimes, extendedCore, Finset.prod_insert, Finset.prod_singleton]
    exact fun p hp hn => Nat.succ_le_of_lt
      (lower_prod_cutoff hP hz E (Finset.insert_subset h16921 hT) hc p hp hn)
  · intro h16927
    have hc : (2 : ℚ) ≤ (1 + 1 / (127045 : ℚ)) *
        ∏ p ∈ insert 16927 extendedCore, (1 + 1 / (p : ℚ)) := by
      norm_num [largeCasePrimes, extendedCore, Finset.prod_insert, Finset.prod_singleton]
    exact fun p hp hn => Nat.succ_le_of_lt
      (lower_prod_cutoff hP hz E (Finset.insert_subset h16927 hT) hc p hp hn)

/-- The two smallest extensions of the case containing 8191 and 8461
cannot both be present. -/
theorem competing_extensions_incompatible {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hS : largeCasePrimes ⊆ P) (h8191 : 8191 ∈ P) (h8461 : 8461 ∈ P)
    (h16921 : 16921 ∈ P) (h16927 : 16927 ∈ P) : False := by
  have ht := (extension_prime_bounds hP E hS h8191 h8461).1 h16921 16927 h16927 (by decide)
  exact (by decide : ¬ 127385 ≤ 16927) ht

end OMA.Erdos1052Z23Requires4231
