import Erdos1052H2Z41With26407
import Erdos1052H2Z23BothExtensions

/-!
# Two necessary alternatives in the large 26407 branch for z = 41

If both 131071 and 166783 are missing, the weighted
product has a rational upper bound strictly below 2.
-/

namespace OMA.Erdos1052Z41With26407

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts master_gen one_add_le_B two_pow_of_no_odd_prime two_pow_mul_pow_of_odd_primes_eq
    B_nonneg fiber_bound zleaf_bound kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1
  (setup5 kill_7_13_31 far_step table_close kk_le)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.Erdos1052Z23BothExtensions (mersenne_product_sharp mersenneExceptions)

private def ratio (p : ℕ) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 1)
private def b26407 : ℚ := (26408 / 26407) * ratio 13520383
private def b3301 : ℚ := (3302 / 3301) * b26407
private def b13 : ℚ := (14 / 13) * b3301
private def b7 : ℚ := (8 / 7) * b13
private def b1303 : ℚ := (1304 / 1303) * ratio 13676287
private def b163 : ℚ := (164 / 163) * b1303
private def b3361 : ℚ := (3362 / 3361) * ratio 141108223
private def b8191 : ℚ := (8192 / 8191) * ratio 262111
private def excluded : Finset ℕ := {31, 41983, 53791, 131071}
private def weight (p : ℕ) : ℚ :=
  if p = 3 then 8 / 5 else if p = 5 then 6 / 5 else if p = 7 then b7 else
  if p = 13 then b13 else if p = 127 then 128 / 127 else if p = 163 then b163 else
  if p = 1303 then b1303 else if p = 3301 then b3301 else if p = 3361 then b3361 else
  if p = 8191 then b8191 else if p = 26407 then b26407 else if p ∈ excluded then 1 else ratio p

private theorem weight_bounds {p : ℕ} (hp : 2 ≤ p) (hn : p ∉ excluded) :
    1 + 1 / (p : ℚ) ≤ weight p ∧ weight p ≤ ratio p := by
  rcases eq_or_ne p 3 with rfl | h3
  · norm_num [weight, ratio, b7, b13, b3301, b26407, b163, b1303, b3361, b8191]
  rcases eq_or_ne p 5 with rfl | h5
  · norm_num [weight, ratio, b7, b13, b3301, b26407, b163, b1303, b3361, b8191]
  rcases eq_or_ne p 7 with rfl | h7
  · norm_num [weight, ratio, b7, b13, b3301, b26407, b163, b1303, b3361, b8191]
  rcases eq_or_ne p 13 with rfl | h13
  · norm_num [weight, ratio, b7, b13, b3301, b26407, b163, b1303, b3361, b8191]
  rcases eq_or_ne p 127 with rfl | h127
  · norm_num [weight, ratio, b7, b13, b3301, b26407, b163, b1303, b3361, b8191]
  rcases eq_or_ne p 163 with rfl | h163
  · norm_num [weight, ratio, b7, b13, b3301, b26407, b163, b1303, b3361, b8191]
  rcases eq_or_ne p 1303 with rfl | h1303
  · norm_num [weight, ratio, b7, b13, b3301, b26407, b163, b1303, b3361, b8191]
  rcases eq_or_ne p 3301 with rfl | h3301
  · norm_num [weight, ratio, b7, b13, b3301, b26407, b163, b1303, b3361, b8191]
  rcases eq_or_ne p 3361 with rfl | h3361
  · norm_num [weight, ratio, b7, b13, b3301, b26407, b163, b1303, b3361, b8191]
  rcases eq_or_ne p 8191 with rfl | h8191
  · norm_num [weight, ratio, b7, b13, b3301, b26407, b163, b1303, b3361, b8191]
  rcases eq_or_ne p 26407 with rfl | h26407
  · norm_num [weight, ratio, b7, b13, b3301, b26407, b163, b1303, b3361, b8191]
  simp only [weight, if_neg h3, if_neg h5, if_neg h7, if_neg h13, if_neg h127, if_neg h163, if_neg h1303, if_neg h3301, if_neg h3361, if_neg h8191, if_neg h26407, if_neg hn]
  exact ⟨one_add_le_B hp, le_rfl⟩

private theorem shifted_fiber_bound {u s : ℕ} {R : Finset ℕ} (hu : 3 ≤ 2 ^ s * u)
    (hR : ∀ x ∈ R, ∃ k, s < k ∧ x + 1 = 2 ^ k * u) :
    ∏ x ∈ R, ratio x ≤ (((2 ^ s * u : ℕ) : ℚ) / (((2 ^ s * u : ℕ) : ℚ) - 2)) := by
  refine fiber_bound hu R ?_
  intro x hx
  obtain ⟨k, hsk, he⟩ := hR x hx
  refine ⟨k - s, by omega, ?_⟩
  rw [he, ← mul_assoc, ← pow_add]
  congr 2
  omega

private theorem split_product (β : ℕ → ℚ) {T D : Finset ℕ}
    (hT : ∀ p ∈ T, 1 ≤ β p ∧ β p ≤ ratio p)
    (hD : ∀ p ∈ D, 1 ≤ β p) :
    ∏ p ∈ T, β p ≤ (∏ p ∈ D, β p) * ∏ p ∈ T.filter (fun p => p ∉ D), ratio p := by
  classical
  let R := T.filter (fun p => p ∉ D)
  have hsub : T ⊆ D ∪ R := by
    intro p hp
    by_cases hd : p ∈ D
    · exact Finset.mem_union_left _ hd
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, hd⟩)
  have hr (p : ℕ) (hp : p ∈ R) : p ∈ T := (Finset.mem_filter.mp hp).1
  have hd : Disjoint D R := Finset.disjoint_left.mpr (fun _ hp hR => (Finset.mem_filter.mp hR).2 hp)
  have h := Finset.prod_le_prod_of_subset_of_one_le (f := β) hsub
    (fun p hp => zero_le_one.trans (hT p hp).1) (fun p hp _ => by
      rcases Finset.mem_union.mp hp with hp | hp
      · exact hD p hp
      · exact (hT p (hr p hp)).1)
  rw [Finset.prod_union hd] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (Finset.prod_le_prod (fun p hp => zero_le_one.trans (hT p (hr p hp)).1)
      (fun p hp => (hT p (hr p hp)).2))
    (Finset.prod_nonneg (fun p hp => zero_le_one.trans (hD p hp))))

private def leafExceptions : Finset ℕ := {163, 3361, 41983, 53791, 671743}
private def leafTail : ℚ :=
  (5373952 / 5373950) * ((6885376 / 6885374) * ((8821888 / 8821886) * (2825761 / 2825758)))
private def leafCap : ℚ := (∏ p ∈ leafExceptions, weight p) * leafTail
private def mersenneCap : ℚ :=
  (∏ p ∈ mersenneExceptions, weight p) * (536870912 / 536870911)

private theorem leaf_tail_bound {R : Finset ℕ}
    (hRp : ∀ x ∈ R, x.Prime) (hRex : ∀ x ∈ R, x ∉ leafExceptions)
    (hform : ∀ x ∈ R, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ x + 1 = 2 ^ k * 41 ^ j) :
    ∏ x ∈ R, ratio x ≤ leafTail := by
  classical
  choose! K J hKJ using hform
  let g := fun x => min (J x) 4
  let D := fun j => R.filter (fun x => g x = j)
  have hmap : ∀ x ∈ R, g x ∈ ({1, 2, 3, 4} : Finset ℕ) := by
    intro x hx
    have h := (hKJ x hx).2.1
    simp only [Finset.mem_insert, Finset.mem_singleton, g]
    omega
  have hsplit : ∏ x ∈ R, ratio x = ∏ j ∈ ({1, 2, 3, 4} : Finset ℕ), ∏ x ∈ D j, ratio x :=
    (Finset.prod_fiberwise_of_maps_to hmap ratio).symm
  have hL {j s : ℕ} (hj : j < 4)
      (hsmall : ∀ k : ℕ, 1 ≤ k → k ≤ s → (2 ^ k * 41 ^ j - 1).Prime →
        2 ^ k * 41 ^ j - 1 ∈ leafExceptions) (hpos : 3 ≤ 2 ^ s * 41 ^ j) :
      ∏ x ∈ D j, ratio x ≤ (((2 ^ s * 41 ^ j : ℕ) : ℚ) / (((2 ^ s * 41 ^ j : ℕ) : ℚ) - 2)) := by
    refine shifted_fiber_bound hpos ?_
    intro x hx
    obtain ⟨hxR, hgj⟩ := Finset.mem_filter.mp hx
    have hjx : J x = j := by
      change min (J x) 4 = j at hgj
      omega
    obtain ⟨hk, _, he⟩ := hKJ x hxR
    rw [hjx] at he
    refine ⟨K x, ?_, he⟩
    by_contra! hk'
    have hx' : x = 2 ^ K x * 41 ^ j - 1 := by omega
    apply hRex x hxR
    rw [hx']
    exact hsmall (K x) hk hk' (hx' ▸ hRp x hxR)
  have h1 := hL (j := 1) (s := 17) (by decide) (by
    intro k hk hk' hp
    interval_cases k <;> first | decide | norm_num at hp) (by decide)
  have h2 := hL (j := 2) (s := 12) (by decide) (by
    intro k hk hk' hp
    interval_cases k <;> first | decide | norm_num at hp) (by decide)
  have h3 := hL (j := 3) (s := 7) (by decide) (by
    intro k hk hk' hp
    interval_cases k <;> norm_num at hp) (by decide)
  have h4 : ∏ x ∈ D 4, ratio x ≤ (41 : ℚ) ^ 4 / ((41 : ℚ) ^ 4 - 3) := by
    apply zleaf_bound (z := 41) (by decide) 4 (by decide)
    intro x hx
    obtain ⟨hxR, hgj⟩ := Finset.mem_filter.mp hx
    change min (J x) 4 = 4 at hgj
    obtain ⟨hk, _, he⟩ := hKJ x hxR
    exact ⟨K x, J x, hk, by omega, he⟩
  have hn (j : ℕ) : 0 ≤ ∏ x ∈ D j, ratio x :=
    Finset.prod_nonneg fun x hx => B_nonneg (hRp x (Finset.mem_filter.mp hx).1).one_lt.le
  rw [hsplit, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_singleton]
  norm_num at h1 h2 h3 h4
  have h34 := mul_le_mul h3 h4 (hn 4) (by norm_num)
  have h234 := mul_le_mul h2 h34 (mul_nonneg (hn 3) (hn 4)) (by norm_num)
  have h := mul_le_mul h1 h234 (mul_nonneg (hn 2) (mul_nonneg (hn 3) (hn 4))) (by norm_num)
  norm_num [leafTail] at h ⊢
  exact h

private theorem leaf_bound {T : Finset ℕ} (hTp : ∀ p ∈ T, p.Prime)
    (hL : ∀ x ∈ T, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ x + 1 = 2 ^ k * 41 ^ j)
    (hβ : ∀ p ∈ T, 1 ≤ weight p ∧ weight p ≤ ratio p) :
    ∏ p ∈ T, weight p ≤ leafCap := by
  classical
  have hd : ∀ p ∈ leafExceptions, 1 ≤ weight p := by
    intro p hp
    simp only [leafExceptions, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;>
      norm_num [weight, excluded, ratio, b163, b1303, b3361]
  have hsplit := split_product weight hβ hd
  have htail := leaf_tail_bound (R := T.filter (fun p => p ∉ leafExceptions))
    (fun p hp => hTp p (Finset.mem_filter.mp hp).1)
    (fun _ hp => (Finset.mem_filter.mp hp).2) (fun p hp => hL p (Finset.mem_filter.mp hp).1)
  exact hsplit.trans (mul_le_mul_of_nonneg_left htail
    (Finset.prod_nonneg fun p hp => zero_le_one.trans (hd p hp)))

private theorem cap_certificate :
    (1 + 1 / (2 : ℚ) ^ 22) * (((1 + 41 ^ 32 : ℕ) : ℚ) / ((41 ^ 32 : ℕ) : ℚ)) *
      (mersenneCap * leafCap) < 2 := by
  norm_num [mersenneCap, leafCap, leafTail, mersenneExceptions, leafExceptions, weight, excluded,
    Finset.prod_insert, Finset.prod_singleton, ratio, b7, b13, b3301, b26407, b163, b1303, b3361, b8191]

set_option maxHeartbeats 1500000 in
/-- At least one of these two primes is present when 26407 occurs. -/
theorem one_of_two {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 41 ∉ P)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e) (hedvd : 32 ∣ e)
    (h127 : 127 ∈ P) (h163 : 163 ∈ P) (hn103 : 103 ∉ P) (hn2131 : 2131 ∉ P)
    (h3361 : 3361 ∈ P) (h3301 : 3301 ∈ P) (h26407 : 26407 ∈ P) :
    131071 ∈ P ∨ 166783 ∈ P := by
  classical
  by_contra! hn
  obtain ⟨hn131071, hn166783⟩ := hn
  have hz : Nat.Prime 41 := by norm_num
  have h1303 := OMA.Erdos1052Z41Requires1303.requires_1303 hP hzP E hm4 hm he h127 h163 hn103
  obtain ⟨h3, h5, h5no, h3src⟩ := setup5 hP hz (by decide) E hm4
  have hK : ∀ c : ℕ, c.Prime → c ∣ 41 ^ e → c ∈ ({41} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨F1, _, F3, _, _, _, _, _⟩ := facts hP hK E
  have h13 := F1 13 (by decide) (by decide) (by decide) 3301 h3301 (by decide)
  have h7 := F1 7 (by decide) (by decide) (by decide) 13 h13 (by decide)
  have hn31 := fun hp => kill_7_13_31 hP hz E h3 h5 h7 h13 hp
  have hcut := OMA.Erdos1052Z41Source3301.cutoff_of_26407
    hP hzP E hm4 hm he h127 h163 hn103 hn2131 h3361 h3301 h26407
  have hn41983 : 41983 ∉ P := fun hp => (by decide : ¬ 57830 ≤ (41983 : ℕ)) (hcut _ hp (by decide))
  have hn53791 : 53791 ∉ P := fun hp => (by decide : ¬ 57830 ≤ (53791 : ℕ)) (hcut _ hp (by decide))
  have hBd (p : ℕ) (hp : p ∈ P) := weight_bounds (hP p hp).1.two_le (by
    simp only [excluded, Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl | rfl | rfl | rfl)
    · exact hn31 hp
    · exact hn41983 hp
    · exact hn53791 hp
    · exact hn131071 hp)
  have hstep : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({41} : Finset ℕ) → q ∣ p + 1 → c ≤ q) →
      weight c ≠ ratio c → (1 + 1 / (c : ℚ)) * weight p ≤ weight c := by
    intro p hp c hc hd hl hn
    have hwp := (hBd p hp).2
    by_cases hc3 : c = 3
    · subst c
      rw [h3src p hp hd]
      norm_num [weight]
    by_cases hc5 : c = 5
    · subst c
      exact (h5no p hp hd).elim
    by_cases hc7 : c = 7
    · subst c
      rw [F3 7 (by decide) (by decide) (by decide) p hp 13 h13 hd (by decide)]
      norm_num [weight, b7, b13, b3301, b26407, ratio]
    by_cases hc13 : c = 13
    · subst c
      rw [F3 13 (by decide) (by decide) (by decide) p hp 3301 h3301 hd (by decide)]
      norm_num [weight, b13, b3301, b26407, ratio]
    by_cases hc127 : c = 127
    · subst c
      have hEq := F3 127 (by decide) (by decide) (by decide) p hp 3301 h3301 hd (by decide)
      exact ((by decide : ¬ 127 ≤ (13 : ℕ)) (hl 13 (by decide) (by decide) (by decide) (hEq.symm ▸ (by decide : 13 ∣ 3301 + 1)))).elim
    by_cases hc163 : c = 163
    · subst c
      rw [F3 163 (by decide) (by decide) (by decide) p hp 1303 h1303 hd (by decide)]
      norm_num [weight, b163, b1303, ratio]
    by_cases hc1303 : c = 1303
    · subst c
      have hf := (other_supplier_bounds hP hzP E hm4 hm he h127 h163 hn103 hn2131 h3361 h3301 h26407 hp).1 hd
      exact far_step (c := 1303) (N := 13676287) (by decide) (hf.resolve_left (fun eq => hn166783 (eq ▸ hp))) hwp
        (by norm_num [weight, b1303, ratio])
    by_cases hc3301 : c = 3301
    · subst c
      rw [F3 3301 (by decide) (by decide) (by decide) p hp 26407 h26407 hd (by decide)]
      norm_num [weight, b3301, b26407, ratio]
    by_cases hc3361 : c = 3361
    · subst c
      exact far_step (c := 3361) (N := 141108223) (by decide)
        (supplier_bound hP hzP E hm4 hm he h127 h163 hn103 hn2131 h3361 h3301 h26407 hp hd) hwp
        (by norm_num [weight, b3361, ratio])
    by_cases hc8191 : c = 8191
    · subst c
      have hf := (other_supplier_bounds hP hzP E hm4 hm he h127 h163 hn103 hn2131 h3361 h3301 h26407 hp).2 hd
      have hmin : 262111 ≤ p := hf.elim (fun h => h ▸ le_rfl) (fun h => (by decide : 262111 ≤ 1048447).trans h)
      exact far_step (c := 8191) (N := 262111) (by decide) hmin hwp
        (by norm_num [weight, b8191, ratio])
    by_cases hc26407 : c = 26407
    · subst c
      obtain ⟨q, ⟨hq, hqd, hqmin⟩, _⟩ := OMA.Erdos1052Z41Source3301.source_of_26407
        hP hzP E hm4 hm he ((by decide : 2 ∣ 32).trans hedvd) h127 h163 hn103 hn2131 h3361 h3301 h26407
      have heq := F3 26407 (hP 26407 h26407).1 (by decide) (by decide) p hp q hq hd hqd
      exact far_step (c := 26407) (N := 13520383) (by decide) (heq.symm ▸ hqmin) hwp
        (by norm_num [weight, b26407, ratio])
    have hex : c ∉ excluded := by
      simp only [excluded, Finset.mem_insert, Finset.mem_singleton]
      rintro (rfl | rfl | rfl | rfl)
      · exact hn31 hc
      · exact hn41983 hc
      · exact hn53791 hc
      · exact hn131071 hc
    exact (hn (by simp only [weight, if_neg hc3, if_neg hc5, if_neg hc7, if_neg hc13, if_neg hc127,
      if_neg hc163, if_neg hc1303, if_neg hc3301, if_neg hc3361, if_neg hc8191, if_neg hc26407, if_neg hex])).elim
  obtain ⟨L, hLP, hLf, hmain⟩ := master_gen hP hK (by positivity) E weight hBd hstep
  have hform : ∀ x ∈ L.filter (fun x => 41 ∣ x + 1),
      ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ x + 1 = 2 ^ k * 41 ^ j := by
    intro x hx
    obtain ⟨hxL, hxd⟩ := Finset.mem_filter.mp hx
    obtain ⟨k, j, hEq⟩ := two_pow_mul_pow_of_odd_primes_eq (M := x + 1) (z := 41) (by omega)
      (fun c hc hc2 hd => Finset.mem_singleton.mp (hLf x hxL c hc hc2 hd))
    refine ⟨k, j, ?_, ?_, hEq⟩
    · by_contra! h
      have hk0 : k = 0 := by omega
      subst k
      have ho : Odd x := (hP x (hLP hxL)).1.odd_of_ne_two (hP x (hLP hxL)).2
      have ho' : Odd ((41 : ℕ) ^ j) := Odd.pow (by decide)
      rw [pow_zero, one_mul] at hEq
      rw [← hEq] at ho'
      have hmod := Nat.odd_iff.mp ho
      have hmod' := Nat.odd_iff.mp ho'
      omega
    · by_contra! h
      have hj0 : j = 0 := by omega
      subst j
      rw [hEq, pow_zero, mul_one] at hxd
      exact (by decide : (41 : ℕ) ≠ 2) ((Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp (hz.dvd_of_dvd_pow hxd))
  have hβ (x : ℕ) (hx : x ∈ L) : 1 ≤ weight x ∧ weight x ≤ ratio x := by
    obtain ⟨hl, hu⟩ := hBd x (hLP hx)
    exact ⟨by linarith [show (0 : ℚ) ≤ 1 / (x : ℚ) by positivity], hu⟩
  have hZ := leaf_bound (T := L.filter fun x => 41 ∣ x + 1)
    (fun x hx => (hP x (hLP (Finset.mem_filter.mp hx).1)).1) hform
    (fun x hx => hβ x (Finset.mem_filter.mp hx).1)
  have hM : ∏ x ∈ L.filter (fun x => ¬ 41 ∣ x + 1), weight x ≤ mersenneCap := by
    refine mersenne_product_sharp weight (fun x hx => (hP x (hLP (Finset.mem_filter.mp hx).1)).1) ?_
      (fun x hx => hβ x (Finset.mem_filter.mp hx).1) ?_
    · intro x hx
      obtain ⟨hxl, hxn⟩ := Finset.mem_filter.mp hx
      exact two_pow_of_no_odd_prime (fun c hc hc2 hd => hxn ((Finset.mem_singleton.mp (hLf x hxl c hc hc2 hd)) ▸ hd))
    · intro x hx
      simp only [mersenneExceptions, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        norm_num [weight, excluded, ratio, b7, b13, b3301, b26407, b8191]
  have hM0 : 0 ≤ mersenneCap := by
    norm_num [mersenneCap, mersenneExceptions, weight, excluded, ratio, b7, b13, b3301, b26407, b8191,
      Finset.prod_insert, Finset.prod_singleton]
  have hZ0 : 0 ≤ leafCap := by
    norm_num [leafCap, leafTail, leafExceptions, weight, excluded, ratio, b163, b1303, b3361,
      Finset.prod_insert, Finset.prod_singleton]
  have hX : ∏ x ∈ L, weight x ≤ mersenneCap * leafCap := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 41 ∣ x + 1), mul_comm]
    exact mul_le_mul hM hZ (Finset.prod_nonneg fun x hx => zero_le_one.trans (hβ x (Finset.mem_filter.mp hx).1).1) hM0
  apply table_close hm ?_ (by positivity) (kk_le (by decide : 1 ≤ (41 : ℕ)) (le_refl 41) he)
    hM0 hZ0 (le_refl leafCap) cap_certificate
  exact hmain.trans (mul_le_mul_of_nonneg_left hX (by positivity))

/-- In the 26407 subcase at least one of 131071 and 166783 divides n. -/
theorem one_of_two_divides_of_large_h2 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 41)
    (he : n.factorization 41 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) (hn2131 : ¬ 2131 ∣ n) (hd3361 : 3361 ∣ n) (hd26407 : 26407 ∣ n) :
    131071 ∣ n ∨ 166783 ∣ n := by
  have hd3301 := OMA.Erdos1052Z41TwoAlternatives.divisor_3301_of_3361_of_large_h2 h hS he h4 ha hn2131 hd3361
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
      fun heq => hp41 (Finset.mem_singleton.mp heq)⟩
  have he2 : 2 ≤ n.factorization 41 :=
    (hz.pow_dvd_iff_le_factorization h.2.ne').mp ((hS 41).mpr rfl).2.2
  have hedvd : 32 ∣ n.factorization 41 := Nat.dvd_of_mod_eq_zero he
  have he32 := Nat.le_of_dvd (Nat.lt_of_lt_of_le (by decide : 0 < 2) he2) hedvd
  have h127 := mem_of_dvd 127 (by norm_num) (by decide) (by decide) hd127
  have h163 := mem_of_dvd 163 (by norm_num) (by decide) (by decide) hd163
  have hn103 : 103 ∉ P := fun h => hd103 (dvd_of_mem 103 h)
  have hn' : 2131 ∉ P := fun h => hn2131 (dvd_of_mem 2131 h)
  have h3361 := mem_of_dvd 3361 (by norm_num) (by decide) (by decide) hd3361
  have h3301 := mem_of_dvd 3301 (by norm_num) (by decide) (by decide) hd3301
  have h26407 := mem_of_dvd 26407 (by norm_num) (by decide) (by decide) hd26407
  rcases one_of_two hP hzP E h4 (Nat.succ_le_of_lt ha) he32 hedvd h127 h163 hn103 hn'
    h3361 h3301 h26407 with h131071 | h166783
  · exact Or.inl (dvd_of_mem _ h131071)
  · exact Or.inr (dvd_of_mem _ h166783)

#print axioms one_of_two
#print axioms one_of_two_divides_of_large_h2

end OMA.Erdos1052Z41With26407
