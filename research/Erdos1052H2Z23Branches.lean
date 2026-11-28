import Erdos1052H2Z23Suppliers

/-!
# The next forced primes in the H2 case z = 23

Each branch with exactly one of 8191 and 8461 requires the smallest
simple supplier of that prime.
-/

namespace OMA.Erdos1052Z23Branches

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts master_gen two_pow_of_no_odd_prime one_add_le_B kernel_balance_one
    two_pow_mul_pow_of_odd_primes_eq zleaf_bound fiber_bound B_nonneg)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1
  (setup5 far_step table_close kk_le)
open OMA.Erdos1052H2Bounds (mersenne_bound_without_8191)
open OMA.Erdos1052Z23Suppliers (lower_bounds_for_simple_suppliers)
open OMA.Erdos1052Z23Requires4231 (largeCasePrimes additional_prime_bounds)

private def b733 : ℚ := (734 / 733) * (775514 / 775512)
private def b16927 : ℚ := (16928 / 16927) * (135416 / 135414)
private def b823 : ℚ := (824 / 823) * (1685504 / 1685502)
private def b103 : ℚ := (104 / 103) * b823
private def b13 : ℚ := (14 / 13) * b103
private def b7 : ℚ := (8 / 7) * b13
private def b367 : ℚ := (368 / 367) * b733
private def b1471 : ℚ := 1
private def b8191 (b : Bool) : ℚ := if b then (8192 / 8191) * (262112 / 262110) else 1
private def b8461 (b : Bool) : ℚ := if b then 1 else (8462 / 8461) * (1083008 / 1083006)
private def b4231 (b : Bool) : ℚ := (4232 / 4231) * (if b then 135392 / 135390 else b8461 b)

private def weight (b : Bool) (p : ℕ) : ℚ :=
  if p = 3 then 8 / 5 else if p = 5 then 6 / 5 else if p = 7 then b7 else
    if p = 13 then b13 else if p = 103 then b103 else if p = 31 ∨ p = 127 then 1 else
    if p = 367 then b367 else if p = 733 then b733 else if p = 1471 then b1471 else
    if p = 4231 then b4231 b else if p = 823 then b823 else
    if p = 16927 then b16927 else if p = 8191 then b8191 b else if p = 8461 then b8461 b else
    ((p : ℚ) + 1) / ((p : ℚ) - 1)

private theorem weight_bounds (b : Bool) {p : ℕ} (hp : 2 ≤ p) (h31 : p ≠ 31)
    (h127 : p ≠ 127) (h1471 : p ≠ 1471)
    (h8191 : b = false → p ≠ 8191) (h8461 : b = true → p ≠ 8461) :
    1 + 1 / (p : ℚ) ≤ weight b p ∧ weight b p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  by_cases h3 : p = 3
  · subst p
    norm_num [weight]
  by_cases h5 : p = 5
  · subst p
    norm_num [weight]
  by_cases h7 : p = 7
  · subst p
    norm_num [weight, b7, b13, b103, b823]
  by_cases h13 : p = 13
  · subst p
    norm_num [weight, b13, b103, b823]
  by_cases h103 : p = 103
  · subst p
    norm_num [weight, b103, b823]
  by_cases h367 : p = 367
  · subst p
    norm_num [weight, b367, b733]
  by_cases h733 : p = 733
  · subst p
    norm_num [weight, b733]
  by_cases h4231 : p = 4231
  · subst p
    cases b <;> norm_num [weight, b4231, b8461]
  by_cases h823 : p = 823
  · subst p
    norm_num [weight, b823]
  by_cases h16927 : p = 16927
  · subst p
    norm_num [weight, b16927]
  by_cases heq8191 : p = 8191
  · subst p
    cases b
    · exact (h8191 rfl rfl).elim
    · norm_num [weight, b8191]
  by_cases heq8461 : p = 8461
  · subst p
    cases b
    · norm_num [weight, b8461]
    · exact (h8461 rfl rfl).elim
  simp only [weight, if_neg h3, if_neg h5, if_neg h7, if_neg h13, if_neg h103,
    h31, h127, or_self, if_false, if_neg h367, if_neg h733, if_neg h1471,
    if_neg h4231, if_neg h823, if_neg h16927, if_neg heq8191, if_neg heq8461]
  exact ⟨one_add_le_B hp, le_rfl⟩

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

private def initialLeafWeight (b : Bool) : ℚ :=
  b367 * (b1471 * ((94208 / 94206) * (b4231 b * (b16927 * (194672 / 194670)))))

private def leafBound (b : Bool) : ℚ := initialLeafWeight b * tail

private theorem leaves23 (b : Bool) {L : Finset ℕ}
    (hLp : ∀ x ∈ L, x.Prime ∧ x ≠ 2)
    (hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 23)
    (hβ : ∀ x ∈ L, 1 ≤ weight b x ∧ weight b x ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1)) :
    ∏ x ∈ L.filter (fun x => 23 ∣ x + 1), weight b x ≤ leafBound b := by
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
  have hK : ∏ x ∈ exceptions, weight b x = initialLeafWeight b := by
    unfold exceptions
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    cases b <;> norm_num [initialLeafWeight, weight, b4231, b8461, b8191]
  have hleft : ∏ x ∈ Q, weight b x ≤ initialLeafWeight b * ∏ x ∈ R, weight b x := by
    have h := Finset.prod_le_prod_of_subset_of_one_le (f := weight b) hsub
      (fun x hx => zero_le_one.trans (hβ x (Finset.mem_filter.mp hx).1).1)
      (fun x hx _ => by
        rcases Finset.mem_union.mp hx with hxE | hxR
        · simp only [exceptions, Finset.mem_insert, Finset.mem_singleton] at hxE
          rcases hxE with rfl | rfl | rfl | rfl | rfl | rfl <;> cases b <;> norm_num [weight, b367, b1471, b733, b4231, b8461, b8191, b16927]
        · exact (hβ x (hRsub hxR)).1)
    rwa [Finset.prod_union hdis, hK] at h
  have hright : ∏ x ∈ R, weight b x ≤ ∏ x ∈ R, (((x : ℚ) + 1) / ((x : ℚ) - 1)) :=
    Finset.prod_le_prod (fun x hx => zero_le_one.trans (hβ x (hRsub hx)).1)
      (fun x hx => (hβ x (hRsub hx)).2)
  exact hleft.trans (mul_le_mul_of_nonneg_left (hright.trans htail) (by cases b <;> norm_num [initialLeafWeight, b367, b1471, b733, b4231, b8461, b8191, b16927]))

private theorem supplier_16927_bound {p : ℕ}
    (hpp : p.Prime) (hp2 : p ≠ 2) (h3src : 3 ∣ p + 1 → p = 5) (hd : 16927 ∣ p + 1) :
    135415 ≤ p := by
  by_contra! h
  obtain ⟨k, hk⟩ := hd
  have hodd := hpp.eq_two_or_odd.resolve_left hp2
  have htwo : 2 ∣ p + 1 := by
    clear * - hodd
    omega
  have hkEven := (Nat.prime_two.dvd_mul.mp (hk ▸ htwo)).resolve_left (by decide)
  have hkpos : 0 < k := by
    by_contra! hk0
    have hkzero : k = 0 := Nat.eq_zero_of_le_zero hk0
    simp [hkzero] at hk
  have hmul : 16927 * k < 16927 * 8 := by
    rw [← hk]
    exact Nat.succ_lt_succ h
  have hklt : k < 8 := Nat.lt_of_mul_lt_mul_left hmul
  have hkcases : k = 2 ∨ k = 4 ∨ k = 6 := by
    clear * - hkEven hkpos hklt
    omega
  rcases hkcases with rfl | rfl | rfl
  · have hp : p = 33853 := Nat.succ.inj hk
    exact (by decide : ¬ (97 = 1 ∨ 97 = 33853)) ((Nat.dvd_prime (hp ▸ hpp)).mp (by decide))
  · have hp : p = 67707 := Nat.succ.inj hk
    exact (by decide : ¬ (3 = 1 ∨ 3 = 67707)) ((Nat.dvd_prime (hp ▸ hpp)).mp (by decide))
  · have hp := h3src (hk.symm ▸ (by decide : 3 ∣ 16927 * 6))
    exact (by decide : ¬ 5 + 1 = 16927 * 6) (hp ▸ hk)

private def mersenneCap (b : Bool) : ℚ :=
  (weight b 3 * weight b 7 * weight b 31 * weight b 127) *
    (32768 / 32767) * weight b 8191

private theorem mersenne_product (b : Bool) {T : Finset ℕ} (hTp : ∀ p ∈ T, p.Prime)
    (hM : ∀ p ∈ T, ∃ k, p + 1 = 2 ^ k)
    (hβ : ∀ p ∈ T, 1 ≤ weight b p ∧ weight b p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1)) :
    ∏ p ∈ T, weight b p ≤ mersenneCap b := by
  let C := (weight b 3 * weight b 7 * weight b 31 * weight b 127) * (32768 / 32767)
  have hC : 0 ≤ C := by cases b <;> norm_num [C, weight, b7, b13, b103, b823]
  have h8191 : 1 ≤ weight b 8191 := by cases b <;> norm_num [weight, b8191]
  have hn : 8191 ∉ T.erase 8191 := Finset.notMem_erase _ _
  have hc : ∏ p ∈ T.erase 8191, weight b p ≤ C := by
    refine mersenne_bound_without_8191 _ _ (fun p h => hTp p (Finset.mem_of_mem_erase h))
      (fun p h => hM p (Finset.mem_of_mem_erase h)) ?_ hn ?_
    · intro p hp
      obtain ⟨h1, h2⟩ := hβ p (Finset.mem_of_mem_erase hp)
      exact ⟨zero_lt_one.trans_le h1, h2⟩
    · cases b <;> norm_num [weight, b7, b13, b103, b823]
  change (∏ p ∈ T, weight b p) ≤ C * weight b 8191
  by_cases he : 8191 ∈ T
  · rw [← Finset.mul_prod_erase T _ he, mul_comm]
    exact mul_le_mul_of_nonneg_right hc (zero_le_one.trans h8191)
  rw [Finset.erase_eq_of_notMem he] at hc
  exact hc.trans (le_mul_of_one_le_right hC h8191)

private theorem cap_certificate (b : Bool) : (1 + 1 / (2 : ℚ) ^ 22) * (((1 + 23 ^ 5 : ℕ) : ℚ) / ((23 ^ 5 : ℕ) : ℚ)) *
    (mersenneCap b * leafBound b) < 2 := by
  cases b <;> norm_num [mersenneCap, weight, b8191, b8461, b7, b13, b103, b823, leafBound,
    initialLeafWeight, tail, b367, b1471, b733, b4231, b16927]

set_option maxHeartbeats 800000 in
private theorem excludes_missing_small_supplier (b : Bool) {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 5 ≤ e)
    (hS : largeCasePrimes ⊆ P)
    (hno : if b then 8461 ∉ P ∧ 16381 ∉ P else 8191 ∉ P ∧ 16921 ∉ P) : False := by
  classical
  have hz : Nat.Prime 23 := by norm_num
  obtain ⟨_, _, h5no, h3src⟩ := setup5 hP hz (by decide) E hm4
  have hK : ∀ c : ℕ, c.Prime → c ∣ 23 ^ e → c ∈ ({23} : Finset ℕ) := fun c hc hd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨_, _, F3, _, _, _, _, _⟩ := facts hP hK E
  have hcut := (additional_prime_bounds hP E hS).1
  have hsmall {p : ℕ} (hpS : p ∉ largeCasePrimes) (hpLT : p < 3255) :
      p ∉ P := fun hp => (not_lt_of_ge (hcut p hp hpS)) hpLT
  have hn31 : 31 ∉ P := hsmall (by decide) (by decide)
  have hn127 : 127 ∉ P := hsmall (by decide) (by decide)
  have hn1471 : 1471 ∉ P := hsmall (by decide) (by decide)
  have hn8191 (hf : b = false) : 8191 ∉ P :=
    (show 8191 ∉ P ∧ 16921 ∉ P by simpa [hf] using hno).1
  have hn8461 (ht : b = true) : 8461 ∉ P :=
    (show 8461 ∉ P ∧ 16381 ∉ P by simpa [ht] using hno).1
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ weight b p ∧
      weight b p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) :=
    fun p hp => weight_bounds b (hP p hp).1.two_le
      (fun heq => hn31 (heq ▸ hp)) (fun heq => hn127 (heq ▸ hp))
      (fun heq => hn1471 (heq ▸ hp)) (fun hf heq => hn8191 hf (heq ▸ hp))
      (fun ht heq => hn8461 ht (heq ▸ hp))
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({23} : Finset ℕ) → q ∣ p + 1 → c ≤ q) →
      weight b c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) →
      (1 + 1 / (c : ℚ)) * weight b p ≤ weight b c := by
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
      rw [F3 7 (by decide) (by decide) (by decide) p hp 13 (hS (by decide)) hd (by decide)]
      norm_num [weight, b7]
    by_cases h13 : c = 13
    · subst c
      rw [F3 13 (by decide) (by decide) (by decide) p hp 103 (hS (by decide)) hd (by decide)]
      norm_num [weight, b13]
    by_cases h103 : c = 103
    · subst c
      rw [F3 103 (by norm_num) (by decide) (by decide) p hp 823 (hS (by decide)) hd (by decide)]
      norm_num [weight, b103]
    by_cases h367 : c = 367
    · subst c
      rw [F3 367 (by norm_num) (by decide) (by decide) p hp 733 (hS (by decide)) hd (by decide)]
      norm_num [weight, b367]
    by_cases h733 : c = 733
    · subst c
      have hfar := (lower_bounds_for_simple_suppliers hP E hm4 hS hp (by decide) hd).1 rfl
      exact far_step (c := 733) (N := 775513) (by decide) hfar hwp (by norm_num [weight, b733])
    by_cases h823 : c = 823
    · subst c
      have hfar := (lower_bounds_for_simple_suppliers hP E hm4 hS hp (by decide) hd).2.1 rfl
      exact far_step (c := 823) (N := 1685503) (by decide) hfar hwp (by norm_num [weight, b823])
    by_cases h16927 : c = 16927
    · subst c
      have hfar := supplier_16927_bound (hP p hp).1 (hP p hp).2 (h3src p hp) hd
      exact far_step (c := 16927) (N := 135415) (by decide) hfar hwp (by norm_num [weight, b16927])
    by_cases h4231 : c = 4231
    · subst c
      rcases (lower_bounds_for_simple_suppliers hP E hm4 hS hp (by decide) hd).2.2.1 rfl with rfl | hfar
      · cases b
        · norm_num [weight, b4231]
        · exact (hn8461 rfl hp).elim
      · exact far_step (c := 4231) (N := 135391) (by decide) hfar hwp
          (by cases b <;> norm_num [weight, b4231, b8461])
    by_cases h8191 : c = 8191
    · subst c
      cases b
      · exact (hn8191 rfl hc).elim
      · have hne : 16381 ∉ P := (show 8461 ∉ P ∧ 16381 ∉ P by simpa using hno).2
        have hfar := ((lower_bounds_for_simple_suppliers hP E hm4 hS hp (by decide) hd).2.2.2.1 rfl).resolve_left
          (fun heq => hne (heq ▸ hp))
        exact far_step (c := 8191) (N := 262111) (by decide) hfar hwp (by norm_num [weight, b8191])
    by_cases h8461 : c = 8461
    · subst c
      cases b
      · have hne : 16921 ∉ P := (show 8191 ∉ P ∧ 16921 ∉ P by simpa using hno).2
        have hfar := ((lower_bounds_for_simple_suppliers hP E hm4 hS hp (by decide) hd).2.2.2.2 rfl).resolve_left
          (fun heq => hne (heq ▸ hp))
        exact far_step (c := 8461) (N := 1083007) (by decide) hfar hwp (by norm_num [weight, b8461])
      · exact (hn8461 rfl hc).elim
    have h1471 : c ≠ 1471 := fun h => hn1471 (h ▸ hc)
    have h31 : c ≠ 31 := fun h => hn31 (h ▸ hc)
    have h127 : c ≠ 127 := fun h => hn127 (h ▸ hc)
    exact (hne (by simp [weight, h3, h5, h7, h13, h103, h31, h127, h367, h733, h1471, h4231,
      h823, h16927, h8191, h8461])).elim
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen hP hK (by positivity) E (weight b) hBd h4
  have hL := fun x hx => hP x (hLP hx)
  have hf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 23 :=
    fun x hx c hc h2 hd => Finset.mem_singleton.mp (hLleaf x hx c hc h2 hd)
  have hβ : ∀ x ∈ L, 1 ≤ weight b x ∧ weight b x ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := by
    intro x hx
    obtain ⟨h1,h2⟩ := hBd x (hLP hx)
    have hpos : (0 : ℚ) ≤ 1 / (x : ℚ) := by positivity
    exact ⟨(le_add_of_nonneg_right hpos).trans h1, h2⟩
  have hM : ∏ x ∈ L.filter (fun x => ¬ 23 ∣ x + 1), weight b x ≤ mersenneCap b := by
    apply mersenne_product
    · intro x hx
      exact (hL x (Finset.mem_filter.mp hx).1).1
    · intro x hx
      obtain ⟨hLx, hnx⟩ := Finset.mem_filter.mp hx
      exact two_pow_of_no_odd_prime (fun c hc h2 hd => hnx (hf x hLx c hc h2 hd ▸ hd))
    · intro x hx
      exact hβ x (Finset.mem_filter.mp hx).1
  have hZ : ∏ x ∈ L.filter (fun x => 23 ∣ x + 1), weight b x ≤ leafBound b :=
    leaves23 b hL hf hβ
  have hM0 : 0 ≤ mersenneCap b := by cases b <;> norm_num [mersenneCap, weight, b8191, b7, b13, b103, b823]
  have hZ0 : 0 ≤ leafBound b := by
    cases b <;> norm_num [leafBound, initialLeafWeight, tail, b367, b1471, b733, b4231, b16927, b8461]
  have hX : ∏ x ∈ L, weight b x ≤ mersenneCap b * leafBound b := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 23 ∣ x + 1), mul_comm]
    exact mul_le_mul hM hZ (Finset.prod_nonneg fun x hx =>
      zero_le_one.trans (hβ x (Finset.mem_filter.mp hx).1).1) hM0
  have hnum := cap_certificate b
  exact table_close (C := mersenneCap b) (Z := leafBound b) hm
    (hmain.trans (mul_le_mul_of_nonneg_left hX (by positivity))) (by positivity)
    (kk_le (by decide : 1 ≤ (23 : ℕ)) (le_refl 23) he) hM0 hZ0 (le_refl _) hnum

/-- In the branch without 8461, the least simple supplier of 8191 is forced. -/
theorem needs_16381_without_8461 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 5 ≤ e)
    (hS : largeCasePrimes ⊆ P) (hn : 8461 ∉ P) : 16381 ∈ P := by
  by_contra hn16381
  exact excludes_missing_small_supplier true hP E hm4 hm he hS ⟨hn, hn16381⟩

/-- In the branch without 8191, the least simple supplier of 8461 is forced. -/
theorem needs_16921_without_8191 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 5 ≤ e)
    (hS : largeCasePrimes ⊆ P) (hn : 8191 ∉ P) : 16921 ∈ P := by
  by_contra hn16921
  exact excludes_missing_small_supplier false hP E hm4 hm he hS ⟨hn, hn16921⟩


/-- The large H2 case for 23 has three possible patterns of simple divisors. -/
theorem three_divisor_branches {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 23)
    (he : n.factorization 23 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) :
    (8191 ∣ n ∧ 8461 ∣ n) ∨
      (8191 ∣ n ∧ ¬ 8461 ∣ n ∧ 16381 ∣ n) ∨
      (8461 ∣ n ∧ ¬ 8191 ∣ n ∧ 16921 ∣ n) := by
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
  have dvd_of_mem (p : ℕ) (hp : p ∈ P) : p ∣ n :=
    Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1)
  have he2 : 2 ≤ n.factorization 23 :=
    (hz.pow_dvd_iff_le_factorization h.2.ne').mp ((hS 23).mpr rfl).2.2
  have he5 : 5 ≤ n.factorization 23 := by
    clear * - he he2
    omega
  have hm22 : 22 ≤ padicValNat 2 n := Nat.succ_le_of_lt ha
  by_cases h8191 : 8191 ∣ n
  · by_cases h8461 : 8461 ∣ n
    · exact Or.inl ⟨h8191, h8461⟩
    have hp := needs_16381_without_8461 hP E h4 hm22 he5 hCore (fun hp => h8461 (dvd_of_mem 8461 hp))
    exact Or.inr (Or.inl ⟨h8191, h8461, dvd_of_mem 16381 hp⟩)
  have h8461 := (OMA.Erdos1052Z23Next.alternatives_of_large_h2 h hS he h4 ha).resolve_left h8191
  have hp := needs_16921_without_8191 hP E h4 hm22 he5 hCore (fun hp => h8191 (dvd_of_mem 8191 hp))
  exact Or.inr (Or.inr ⟨h8461, h8191, dvd_of_mem 16921 hp⟩)

end OMA.Erdos1052Z23Branches
