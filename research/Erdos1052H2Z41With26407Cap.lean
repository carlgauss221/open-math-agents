import Mathlib.FieldTheory.Finite.Basic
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

private def leafExceptions : Finset ℕ := {163, 3361, 41983, 53791, 671743, 10747903, 13770751, 90424351}
private def leafTail : ℚ :=
(85983232 / 85983230) *
  (55083008 / 55083006) *
  (70575104 / 70575102) *
  (180848704 / 180848702) *
  (115856201 / 115856198)
private def leafCap : ℚ := (∏ p ∈ leafExceptions, weight p) * leafTail
private def mersenneCap : ℚ :=
  (∏ p ∈ mersenneExceptions, weight p) * (536870912 / 536870911)

private theorem leaf_tail_bound {R : Finset ℕ}
    (hRp : ∀ x ∈ R, x.Prime) (hRex : ∀ x ∈ R, x ∉ leafExceptions)
    (hform : ∀ x ∈ R, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ x + 1 = 2 ^ k * 41 ^ j) :
    ∏ x ∈ R, ratio x ≤ leafTail := by
  classical
  choose! K J hKJ using hform
  let g := fun x => min (J x) 5
  let D := fun j => R.filter (fun x => g x = j)
  have hmap : ∀ x ∈ R, g x ∈ ({1, 2, 3, 4, 5} : Finset ℕ) := by
    intro x hx
    have h := (hKJ x hx).2.1
    simp only [Finset.mem_insert, Finset.mem_singleton, g]
    omega
  have hsplit : ∏ x ∈ R, ratio x = ∏ j ∈ ({1, 2, 3, 4, 5} : Finset ℕ), ∏ x ∈ D j, ratio x :=
    (Finset.prod_fiberwise_of_maps_to hmap ratio).symm
  have hL {j s : ℕ} (hj : j < 5)
      (hsmall : ∀ k : ℕ, 1 ≤ k → k ≤ s → (2 ^ k * 41 ^ j - 1).Prime →
        2 ^ k * 41 ^ j - 1 ∈ leafExceptions) (hpos : 3 ≤ 2 ^ s * 41 ^ j) :
      ∏ x ∈ D j, ratio x ≤ (((2 ^ s * 41 ^ j : ℕ) : ℚ) / (((2 ^ s * 41 ^ j : ℕ) : ℚ) - 2)) := by
    refine shifted_fiber_bound hpos ?_
    intro x hx
    obtain ⟨hxR, hgj⟩ := Finset.mem_filter.mp hx
    have hjx : J x = j := by
      change min (J x) 5 = j at hgj
      omega
    obtain ⟨hk, _, he⟩ := hKJ x hxR
    rw [hjx] at he
    refine ⟨K x, ?_, he⟩
    by_contra! hk'
    have hx' : x = 2 ^ K x * 41 ^ j - 1 := by omega
    apply hRex x hxR
    rw [hx']
    exact hsmall (K x) hk hk' (hx' ▸ hRp x hxR)
  have h1 := hL (j := 1) (s := 21) (by decide) (by
    intro k hk hk' hp
    interval_cases k
    · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 3 ∣ 81) (by norm_num) (by norm_num) hp).elim
    · decide
    · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 3 ∣ 327) (by norm_num) (by norm_num) hp).elim
    · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 5 ∣ 655) (by norm_num) (by norm_num) hp).elim
    · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 3 ∣ 1311) (by norm_num) (by norm_num) hp).elim
    · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 43 ∣ 2623) (by norm_num) (by norm_num) hp).elim
    · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 3 ∣ 5247) (by norm_num) (by norm_num) hp).elim
    · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 5 ∣ 10495) (by norm_num) (by norm_num) hp).elim
    · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 3 ∣ 20991) (by norm_num) (by norm_num) hp).elim
    · decide
    · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 3 ∣ 83967) (by norm_num) (by norm_num) hp).elim
    · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 5 ∣ 167935) (by norm_num) (by norm_num) hp).elim
    · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 3 ∣ 335871) (by norm_num) (by norm_num) hp).elim
    · decide
    · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 3 ∣ 1343487) (by norm_num) (by norm_num) hp).elim
    · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 5 ∣ 2686975) (by norm_num) (by norm_num) hp).elim
    · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 3 ∣ 5373951) (by norm_num) (by norm_num) hp).elim
    · decide
    · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 3 ∣ 21495807) (by norm_num) (by norm_num) hp).elim
    · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 5 ∣ 42991615) (by norm_num) (by norm_num) hp).elim
    · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 3 ∣ 85983231) (by norm_num) (by norm_num) hp).elim) (by decide)
  have h2 := hL (j := 2) (s := 15) (by decide) (by
    intro k hk hk' hp
    interval_cases k
    · decide
    · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 3 ∣ 6723) (by norm_num) (by norm_num) hp).elim
    · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 7 ∣ 13447) (by norm_num) (by norm_num) hp).elim
    · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 3 ∣ 26895) (by norm_num) (by norm_num) hp).elim
    · decide
    · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 3 ∣ 107583) (by norm_num) (by norm_num) hp).elim
    · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 103 ∣ 215167) (by norm_num) (by norm_num) hp).elim
    · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 3 ∣ 430335) (by norm_num) (by norm_num) hp).elim
    · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 7 ∣ 860671) (by norm_num) (by norm_num) hp).elim
    · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 3 ∣ 1721343) (by norm_num) (by norm_num) hp).elim
    · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 17 ∣ 3442687) (by norm_num) (by norm_num) hp).elim
    · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 3 ∣ 6885375) (by norm_num) (by norm_num) hp).elim
    · decide
    · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 3 ∣ 27541503) (by norm_num) (by norm_num) hp).elim
    · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 7 ∣ 55083007) (by norm_num) (by norm_num) hp).elim) (by decide)
  have h3 := hL (j := 3) (s := 10) (by decide) (by
    intro k hk hk' hp
    interval_cases k
    · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 3 ∣ 137841) (by norm_num) (by norm_num) hp).elim
    · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 31 ∣ 275683) (by norm_num) (by norm_num) hp).elim
    · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 3 ∣ 551367) (by norm_num) (by norm_num) hp).elim
    · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 5 ∣ 1102735) (by norm_num) (by norm_num) hp).elim
    · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 3 ∣ 2205471) (by norm_num) (by norm_num) hp).elim
    · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 163 ∣ 4410943) (by norm_num) (by norm_num) hp).elim
    · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 3 ∣ 8821887) (by norm_num) (by norm_num) hp).elim
    · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 5 ∣ 17643775) (by norm_num) (by norm_num) hp).elim
    · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 3 ∣ 35287551) (by norm_num) (by norm_num) hp).elim
    · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 389 ∣ 70575103) (by norm_num) (by norm_num) hp).elim) (by decide)
  have h4 := hL (j := 4) (s := 6) (by decide) (by
    intro k hk hk' hp
    interval_cases k
    · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 1231 ∣ 5651521) (by norm_num) (by norm_num) hp).elim
    · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 3 ∣ 11303043) (by norm_num) (by norm_num) hp).elim
    · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 7 ∣ 22606087) (by norm_num) (by norm_num) hp).elim
    · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 3 ∣ 45212175) (by norm_num) (by norm_num) hp).elim
    · decide
    · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 3 ∣ 180848703) (by norm_num) (by norm_num) hp).elim) (by decide)
  have h5 : ∏ x ∈ D 5, ratio x ≤ (41 : ℚ) ^ 5 / ((41 : ℚ) ^ 5 - 3) := by
    apply zleaf_bound (z := 41) (by decide) 5 (by decide)
    intro x hx
    obtain ⟨hxR, hgj⟩ := Finset.mem_filter.mp hx
    change min (J x) 5 = 5 at hgj
    obtain ⟨hk, _, he⟩ := hKJ x hxR
    exact ⟨K x, J x, hk, by omega, he⟩
  have hn (j : ℕ) : 0 ≤ ∏ x ∈ D j, ratio x :=
    Finset.prod_nonneg fun x hx => B_nonneg (hRp x (Finset.mem_filter.mp hx).1).one_lt.le
  rw [hsplit, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
  norm_num at h1 h2 h3 h4 h5
  have h45 := mul_le_mul h4 h5 (hn 5) (by norm_num)
  have h345 := mul_le_mul h3 h45 (mul_nonneg (hn 4) (hn 5)) (by norm_num)
  have h2345 := mul_le_mul h2 h345 (mul_nonneg (hn 3) (mul_nonneg (hn 4) (hn 5))) (by norm_num)
  have h := mul_le_mul h1 h2345 (mul_nonneg (hn 2) (mul_nonneg (hn 3) (mul_nonneg (hn 4) (hn 5)))) (by norm_num)
  norm_num [leafTail] at h ⊢
  simpa [mul_assoc] using h

private theorem leaf_bound {T : Finset ℕ} (hTp : ∀ p ∈ T, p.Prime)
    (hL : ∀ x ∈ T, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ x + 1 = 2 ^ k * 41 ^ j)
    (hβ : ∀ p ∈ T, 1 ≤ weight p ∧ weight p ≤ ratio p) :
    ∏ p ∈ T, weight p ≤ leafCap := by
  classical
  have hd : ∀ p ∈ leafExceptions, 1 ≤ weight p := by
    intro p hp
    simp only [leafExceptions, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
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


private theorem no_even_root166783 {q a t : ℕ}
    (hq : q.Prime) (hmod : q % 4 = 3) (hEven : 2 ∣ t) :
    ¬ q ∣ a ^ t + 1 := by
  obtain ⟨k, rfl⟩ := hEven
  intro hd
  let _ : Fact q.Prime := ⟨hq⟩
  have hz := (ZMod.natCast_eq_zero_iff (a ^ (2 * k) + 1) q).mpr hd
  push_cast at hz
  have hsq : ((a : ZMod q) ^ k) ^ 2 = -1 := by
    rw [← pow_mul, Nat.mul_comm k 2]
    exact eq_neg_of_add_eq_zero_left hz
  let y : ZMod q := (a : ZMod q) ^ k
  have hy : y ^ 2 = -1 := hsq
  have hy0 : y ≠ 0 := by
    intro hy0
    simp [hy0] at hy
  let u := (q - 1) / 2
  have hu : Odd u := Nat.odd_iff.mpr (by
    dsimp [u]
    clear * - hmod
    omega)
  have hqu : q - 1 = 2 * u := by
    dsimp [u]
    clear * - hmod
    omega
  have hF := ZMod.pow_card_sub_one_eq_one hy0
  rw [hqu, pow_mul, hy, hu.neg_pow, one_pow] at hF
  have htwo : (2 : ZMod q) = 0 := by
    have h := congrArg (fun x : ZMod q => x + 1) hF
    simpa only [neg_add_cancel, one_add_one_eq_two] using h.symm
  have hd2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by exact_mod_cast htwo)
  have hqle := Nat.le_of_dvd (by decide : 0 < 2) hd2
  omega

private theorem large_multiplier_166783 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 166783 ∣ p + 1) (h3 : ¬ 3 ∣ p + 1) (h7 : ¬ 7 ∣ p + 1)
    (h13 : ¬ 13 ∣ p + 1) : 12341941 ≤ p := by
  by_contra! hsmall
  obtain ⟨k, hk⟩ := hd
  have hodd := hp.eq_two_or_odd.resolve_left hp2
  have htwo : 2 ∣ p + 1 := by clear * - hodd; omega
  have hkEven := (Nat.prime_two.dvd_mul.mp (hk ▸ htwo)).resolve_left (by decide)
  obtain ⟨t, ht⟩ := hkEven
  have htpos : 0 < t := by clear * - hk ht; omega
  have htlt : t < 37 := by clear * - hsmall hk ht; omega
  have heq : p + 1 = 333566 * t := by rw [hk, ht]; ring
  have hpEq : p = 333566 * t - 1 := by rw [← heq, Nat.add_sub_cancel]
  rw [hpEq] at hp h3 h7 h13
  clear * - htpos htlt hp h3 h7 h13
  interval_cases t
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 5 ∣ 333565) (by norm_num) (by norm_num)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 3 ∣ 667131) (by norm_num) (by norm_num)) hp
  · exact h3 (by norm_num : 3 ∣ 1000698)
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 7 ∣ 1334263) (by norm_num) (by norm_num)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 3 ∣ 1667829) (by norm_num) (by norm_num)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 5 ∣ 2001395) (by norm_num) (by norm_num)) hp
  · exact h7 (by norm_num : 7 ∣ 2334962)
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 3 ∣ 2668527) (by norm_num) (by norm_num)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 71 ∣ 3002093) (by norm_num) (by norm_num)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 19 ∣ 3335659) (by norm_num) (by norm_num)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 3 ∣ 3669225) (by norm_num) (by norm_num)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 13 ∣ 4002791) (by norm_num) (by norm_num)) hp
  · exact h13 (by norm_num : 13 ∣ 4336358)
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 3 ∣ 4669923) (by norm_num) (by norm_num)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 23 ∣ 5003489) (by norm_num) (by norm_num)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 5 ∣ 5337055) (by norm_num) (by norm_num)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 3 ∣ 5670621) (by norm_num) (by norm_num)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 7 ∣ 6004187) (by norm_num) (by norm_num)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 17 ∣ 6337753) (by norm_num) (by norm_num)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 3 ∣ 6671319) (by norm_num) (by norm_num)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 5 ∣ 7004885) (by norm_num) (by norm_num)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 421 ∣ 7338451) (by norm_num) (by norm_num)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 3 ∣ 7672017) (by norm_num) (by norm_num)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 2711 ∣ 8005583) (by norm_num) (by norm_num)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 7 ∣ 8339149) (by norm_num) (by norm_num)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 3 ∣ 8672715) (by norm_num) (by norm_num)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 37 ∣ 9006281) (by norm_num) (by norm_num)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 11 ∣ 9339847) (by norm_num) (by norm_num)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 3 ∣ 9673413) (by norm_num) (by norm_num)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 101 ∣ 10006979) (by norm_num) (by norm_num)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 5 ∣ 10340545) (by norm_num) (by norm_num)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 3 ∣ 10674111) (by norm_num) (by norm_num)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 619 ∣ 11007677) (by norm_num) (by norm_num)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 443 ∣ 11341243) (by norm_num) (by norm_num)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 3 ∣ 11674809) (by norm_num) (by norm_num)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 5 ∣ 12008375) (by norm_num) (by norm_num)) hp

/-- In the branch with 3301, any simple source of 166783 is at least 12341941. -/
theorem supplier_bound_166783 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (h3301 : 3301 ∈ P) (hp : p ∈ P) (hd : 166783 ∣ p + 1) :
    12341941 ≤ p := by
  have hz : Nat.Prime 41 := by norm_num
  have hK : ∀ c : ℕ, c.Prime → c ∣ 41 ^ e → c ∈ ({41} : Finset ℕ) :=
    fun c hc hdiv => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hdiv))
  obtain ⟨F1, _, F3, _, _, _, _, _⟩ := facts hP hK E
  obtain ⟨_, _, _, h3src⟩ := setup5 hP hz (by decide) E hm4
  have h13 := F1 13 (by decide) (by decide) (by decide) 3301 h3301 (by decide)
  apply large_multiplier_166783 (hP p hp).1 (hP p hp).2 hd
  · intro d
    exact (by decide : ¬ 166783 ∣ 5 + 1) (h3src p hp d ▸ hd)
  · intro d
    have heq := F3 7 (by decide) (by decide) (by decide) p hp 13 h13 d (by decide)
    exact (by decide : ¬ 166783 ∣ 13 + 1) (heq ▸ hd)
  · intro d
    have heq := F3 13 (by decide) (by decide) (by decide) p hp 3301 h3301 d (by decide)
    exact (by decide : ¬ 166783 ∣ 3301 + 1) (heq ▸ hd)

/-- If 166783 occurs, it has exactly one simple source, at least 12341941. -/
theorem source_of_166783 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (he2 : 2 ∣ e) (h3301 : 3301 ∈ P) (h166783 : 166783 ∈ P) :
    ∃! p : ℕ, p ∈ P ∧ 166783 ∣ p + 1 ∧ 12341941 ≤ p := by
  have hz : Nat.Prime 41 := by norm_num
  have hK : ∀ c : ℕ, c.Prime → c ∣ 41 ^ e → c ∈ ({41} : Finset ℕ) :=
    fun c hc hdiv => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hdiv))
  obtain ⟨_, _, F3, _, _, _, _, _⟩ := facts hP hK E
  have hc := (hP 166783 h166783).1
  have hd : 166783 ∣ (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) := by
    rw [E]
    exact (Finset.dvd_prod_of_mem (fun p => p) h166783).mul_left _
  have hleft : ¬ 166783 ∣ (2 ^ m + 1) * (1 + 41 ^ e) := by
    rw [hc.dvd_mul]
    intro h
    rcases h with h | h
    · exact no_even_root166783 hc (by norm_num) (by omega) h
    · rw [add_comm] at h
      exact no_even_root166783 hc (by norm_num) he2 h
  obtain ⟨p, hp, hdiv⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp ((hc.dvd_mul.mp hd).resolve_left hleft)
  exact ⟨p, ⟨hp, hdiv, supplier_bound_166783 hP E hm4 h3301 hp hdiv⟩,
    fun q hq => F3 166783 hc (by decide) (by decide) q hq.1 p hp hq.2.1 hdiv⟩



private theorem supplier_even_multiplier {p q : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hq : ¬ 2 ∣ q) (hd : q ∣ p + 1) : ∃ t : ℕ, 0 < t ∧ p + 1 = 2 * q * t := by
  obtain ⟨k, hk⟩ := hd
  have hodd := hp.eq_two_or_odd.resolve_left hp2
  have htwo : 2 ∣ p + 1 := by clear * - hodd; omega
  obtain ⟨t, ht⟩ := (Nat.prime_two.dvd_mul.mp (hk ▸ htwo)).resolve_left hq
  refine ⟨t, ?_, ?_⟩
  · by_contra! ht0
    simp [Nat.eq_zero_of_le_zero ht0] at ht
    rw [ht, mul_zero] at hk
    omega
  · rw [hk, ht]; ring

private theorem arithmetic_supplier_bound_262111 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 262111 ∣ p + 1) (h3 : ¬ 3 ∣ p + 1) (h7 : ¬ 7 ∣ p + 1) (hne : p ≠ 524221) : 9960217 ≤ p := by
  by_contra! hsmall
  obtain ⟨t, htpos, heq⟩ := supplier_even_multiplier hp hp2 (by norm_num) hd
  have htlt : t < 19 := by clear * - hsmall heq; omega
  have hpEq : p = 524222 * t - 1 := by rw [← heq, Nat.add_sub_cancel]
  rw [hpEq] at hp h3 h7 hne
  clear * - htpos htlt hp h3 h7 hne
  interval_cases t
  · exact hne (by norm_num)
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 3 ∣ 1048443) (by norm_num) (by norm_num)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 5 ∣ 1572665) (by norm_num) (by norm_num)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 13 ∣ 2096887) (by norm_num) (by norm_num)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 3 ∣ 2621109) (by norm_num) (by norm_num)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 7 ∣ 3145331) (by norm_num) (by norm_num)) hp
  · exact h7 (by norm_num : 7 ∣ 3669554)
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 3 ∣ 4193775) (by norm_num) (by norm_num)) hp
  · exact h3 (by norm_num : 3 ∣ 4717998)
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 41 ∣ 5242219) (by norm_num) (by norm_num)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 3 ∣ 5766441) (by norm_num) (by norm_num)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 17 ∣ 6290663) (by norm_num) (by norm_num)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 5 ∣ 6814885) (by norm_num) (by norm_num)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 3 ∣ 7339107) (by norm_num) (by norm_num)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 103 ∣ 7863329) (by norm_num) (by norm_num)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 137 ∣ 8387551) (by norm_num) (by norm_num)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 3 ∣ 8911773) (by norm_num) (by norm_num)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 5 ∣ 9435995) (by norm_num) (by norm_num)) hp

private theorem arithmetic_supplier_bound_524221 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 524221 ∣ p + 1) (h3 : ¬ 3 ∣ p + 1) (h11 : ¬ 11 ∣ p + 1) : 28307933 ≤ p := by
  by_contra! hsmall
  obtain ⟨t, htpos, heq⟩ := supplier_even_multiplier hp hp2 (by norm_num) hd
  have htlt : t < 27 := by clear * - hsmall heq; omega
  have hpEq : p = 1048442 * t - 1 := by rw [← heq, Nat.add_sub_cancel]
  rw [hpEq] at hp h3 h11
  clear * - htpos htlt hp h3 h11
  interval_cases t
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 17 ∣ 1048441) (by norm_num) (by norm_num)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 3 ∣ 2096883) (by norm_num) (by norm_num)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 5 ∣ 3145325) (by norm_num) (by norm_num)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 41 ∣ 4193767) (by norm_num) (by norm_num)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 3 ∣ 5242209) (by norm_num) (by norm_num)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 29 ∣ 6290651) (by norm_num) (by norm_num)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 23 ∣ 7339093) (by norm_num) (by norm_num)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 3 ∣ 8387535) (by norm_num) (by norm_num)) hp
  · exact h3 (by norm_num : 3 ∣ 9435978)
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 11 ∣ 10484419) (by norm_num) (by norm_num)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 3 ∣ 11532861) (by norm_num) (by norm_num)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 7 ∣ 12581303) (by norm_num) (by norm_num)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 5 ∣ 13629745) (by norm_num) (by norm_num)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 3 ∣ 14678187) (by norm_num) (by norm_num)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 109 ∣ 15726629) (by norm_num) (by norm_num)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 1447 ∣ 16775071) (by norm_num) (by norm_num)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 3 ∣ 17823513) (by norm_num) (by norm_num)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 5 ∣ 18871955) (by norm_num) (by norm_num)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 7 ∣ 19920397) (by norm_num) (by norm_num)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 3 ∣ 20968839) (by norm_num) (by norm_num)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 11 ∣ 22017281) (by norm_num) (by norm_num)) hp
  · exact h11 (by norm_num : 11 ∣ 23065724)
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 3 ∣ 24114165) (by norm_num) (by norm_num)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 31 ∣ 25162607) (by norm_num) (by norm_num)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 97 ∣ 26211049) (by norm_num) (by norm_num)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 3 ∣ 27259491) (by norm_num) (by norm_num)) hp

/-- After 3301 is present, a source of 262111 is 524221 or at least 9960217. -/
theorem supplier_bound_262111 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (h3301 : 3301 ∈ P) (hp : p ∈ P) (hd : 262111 ∣ p + 1) :
    p = 524221 ∨ 9960217 ≤ p := by
  by_cases eq : p = 524221
  · exact Or.inl eq
  right
  have hz : Nat.Prime 41 := by norm_num
  have hK : ∀ c : ℕ, c.Prime → c ∣ 41 ^ e → c ∈ ({41} : Finset ℕ) :=
    fun c hc hdiv => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hdiv))
  obtain ⟨F1, _, F3, _, _, _, _, _⟩ := facts hP hK E
  obtain ⟨_, _, _, h3src⟩ := setup5 hP hz (by decide) E hm4
  have h13 := F1 13 (by decide) (by decide) (by decide) 3301 h3301 (by decide)
  apply arithmetic_supplier_bound_262111 (hP p hp).1 (hP p hp).2 hd _ _ eq
  · intro d
    exact (by decide : ¬ 262111 ∣ 5 + 1) (h3src p hp d ▸ hd)
  · intro d
    have heq := F3 7 (by decide) (by decide) (by decide) p hp 13 h13 d (by decide)
    exact (by decide : ¬ 262111 ∣ 13 + 1) (heq ▸ hd)

/-- With 11 excluded, a simple source of 524221 is at least 28307933. -/
theorem supplier_bound_524221 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hn11 : 11 ∉ P) (hp : p ∈ P) (hd : 524221 ∣ p + 1) :
    28307933 ≤ p := by
  have hz : Nat.Prime 41 := by norm_num
  have hK : ∀ c : ℕ, c.Prime → c ∣ 41 ^ e → c ∈ ({41} : Finset ℕ) :=
    fun c hc hdiv => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hdiv))
  obtain ⟨F1, _, _, _, _, _, _, _⟩ := facts hP hK E
  obtain ⟨_, _, _, h3src⟩ := setup5 hP hz (by decide) E hm4
  apply arithmetic_supplier_bound_524221 (hP p hp).1 (hP p hp).2 hd
  · intro d
    exact (by decide : ¬ 524221 ∣ 5 + 1) (h3src p hp d ▸ hd)
  · intro d
    exact hn11 (F1 11 (by decide) (by decide) (by decide) p hp d)
private theorem arithmetic_supplier_bound_524287 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 524287 ∣ p + 1) (h3 : ¬ 3 ∣ p + 1) (hne : p ≠ 1048573) : 16777183 ≤ p := by
  by_contra! hsmall
  obtain ⟨t, htpos, heq⟩ := supplier_even_multiplier hp hp2 (by norm_num) hd
  have htlt : t < 16 := by clear * - hsmall heq; omega
  have hpEq : p = 1048574 * t - 1 := by rw [← heq, Nat.add_sub_cancel]
  rw [hpEq] at hp h3 hne
  clear * - htpos htlt hp h3 hne
  interval_cases t
  · exact hne (by norm_num)
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 3 ∣ 2097147) (by norm_num) (by norm_num)) hp
  · exact h3 (by norm_num : 3 ∣ 3145722)
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 5 ∣ 4194295) (by norm_num) (by norm_num)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 3 ∣ 5242869) (by norm_num) (by norm_num)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 23 ∣ 6291443) (by norm_num) (by norm_num)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 577 ∣ 7340017) (by norm_num) (by norm_num)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 3 ∣ 8388591) (by norm_num) (by norm_num)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 5 ∣ 9437165) (by norm_num) (by norm_num)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 11 ∣ 10485739) (by norm_num) (by norm_num)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 3 ∣ 11534313) (by norm_num) (by norm_num)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 47 ∣ 12582887) (by norm_num) (by norm_num)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 557 ∣ 13631461) (by norm_num) (by norm_num)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 3 ∣ 14680035) (by norm_num) (by norm_num)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 13 ∣ 15728609) (by norm_num) (by norm_num)) hp

private theorem arithmetic_supplier_bound_1048573 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 1048573 ∣ p + 1) (h3 : ¬ 3 ∣ p + 1) : 46137211 ≤ p := by
  by_contra! hsmall
  obtain ⟨t, htpos, heq⟩ := supplier_even_multiplier hp hp2 (by norm_num) hd
  have htlt : t < 22 := by clear * - hsmall heq; omega
  have hpEq : p = 2097146 * t - 1 := by rw [← heq, Nat.add_sub_cancel]
  rw [hpEq] at hp h3
  clear * - htpos htlt hp h3
  interval_cases t
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 5 ∣ 2097145) (by norm_num) (by norm_num)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 3 ∣ 4194291) (by norm_num) (by norm_num)) hp
  · exact h3 (by norm_num : 3 ∣ 6291438)
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 7 ∣ 8388583) (by norm_num) (by norm_num)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 3 ∣ 10485729) (by norm_num) (by norm_num)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 5 ∣ 12582875) (by norm_num) (by norm_num)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 2879 ∣ 14680021) (by norm_num) (by norm_num)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 3 ∣ 16777167) (by norm_num) (by norm_num)) hp
  · exact h3 (by norm_num : 3 ∣ 18874314)
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 19 ∣ 20971459) (by norm_num) (by norm_num)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 3 ∣ 23068605) (by norm_num) (by norm_num)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 13 ∣ 25165751) (by norm_num) (by norm_num)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 59 ∣ 27262897) (by norm_num) (by norm_num)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 3 ∣ 29360043) (by norm_num) (by norm_num)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 71 ∣ 31457189) (by norm_num) (by norm_num)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 5 ∣ 33554335) (by norm_num) (by norm_num)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 3 ∣ 35651481) (by norm_num) (by norm_num)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 7 ∣ 37748627) (by norm_num) (by norm_num)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 11 ∣ 39845773) (by norm_num) (by norm_num)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 3 ∣ 41942919) (by norm_num) (by norm_num)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 5 ∣ 44040065) (by norm_num) (by norm_num)) hp


/-- The small possible simple source of 524287 is 1048573. -/
theorem supplier_bound_524287 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hp : p ∈ P) (hd : 524287 ∣ p + 1) :
    p = 1048573 ∨ 16777183 ≤ p := by
  by_cases eq : p = 1048573
  · exact Or.inl eq
  right
  obtain ⟨_, _, _, h3src⟩ := setup5 hP (by norm_num : Nat.Prime 41) (by decide) E hm4
  apply arithmetic_supplier_bound_524287 (hP p hp).1 (hP p hp).2 hd _ eq
  intro d
  exact (by decide : ¬ 524287 ∣ 5 + 1) (h3src p hp d ▸ hd)

/-- All simple sources of 1048573 are at least 46137211. -/
theorem supplier_bound_1048573 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hp : p ∈ P) (hd : 1048573 ∣ p + 1) :
    46137211 ≤ p := by
  obtain ⟨_, _, _, h3src⟩ := setup5 hP (by norm_num : Nat.Prime 41) (by decide) E hm4
  apply arithmetic_supplier_bound_1048573 (hP p hp).1 (hP p hp).2 hd
  intro d
  exact (by decide : ¬ 1048573 ∣ 5 + 1) (h3src p hp d ▸ hd)

private theorem pow_eq_by_split {q i j k : ℕ} {a x y r : ZMod q}
    (hi : i = j + k) (hj : a ^ j = x) (hk : a ^ k = y) (hxy : x * y = r) :
    a ^ i = r := by
  rw [hi, pow_add, hj, hk, hxy]

private theorem no_two_root_1048573 {m : ℕ} (hm4 : m % 4 = 2) (hm28 : m % 28 ≠ 14) :
    ¬ 1048573 ∣ 2 ^ m + 1 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hPow4 : (2 : ZMod 1048573) ^ (4 : ℕ) = 16 := by decide
  have hPow16 : (2 : ZMod 1048573) ^ (16 : ℕ) = 65536 := by decide
  have hPow32 : (2 : ZMod 1048573) ^ (32 : ℕ) = 12288 := 
    pow_eq_by_split (by decide) hPow16 hPow16 (by decide)
  have hPow64 : (2 : ZMod 1048573) ^ (64 : ℕ) = 432 := 
    pow_eq_by_split (by decide) hPow32 hPow32 (by decide)
  have hPow128 : (2 : ZMod 1048573) ^ (128 : ℕ) = 186624 := 
    pow_eq_by_split (by decide) hPow64 hPow64 (by decide)
  have hPow256 : (2 : ZMod 1048573) ^ (256 : ℕ) = 165181 := 
    pow_eq_by_split (by decide) hPow128 hPow128 (by decide)
  have hPow512 : (2 : ZMod 1048573) ^ (512 : ℕ) = 893301 := 
    pow_eq_by_split (by decide) hPow256 hPow256 (by decide)
  have hPow1024 : (2 : ZMod 1048573) ^ (1024 : ℕ) = 603568 := 
    pow_eq_by_split (by decide) hPow512 hPow512 (by decide)
  have hPow2048 : (2 : ZMod 1048573) ^ (2048 : ℕ) = 147537 := 
    pow_eq_by_split (by decide) hPow1024 hPow1024 (by decide)
  have hPow4096 : (2 : ZMod 1048573) ^ (4096 : ℕ) = 888035 := 
    pow_eq_by_split (by decide) hPow2048 hPow2048 (by decide)
  have hPow8192 : (2 : ZMod 1048573) ^ (8192 : ℕ) = 622250 := 
    pow_eq_by_split (by decide) hPow4096 hPow4096 (by decide)
  have hPow16384 : (2 : ZMod 1048573) ^ (16384 : ℕ) = 45093 := 
    pow_eq_by_split (by decide) hPow8192 hPow8192 (by decide)
  have hPow32768 : (2 : ZMod 1048573) ^ (32768 : ℕ) = 195602 := 
    pow_eq_by_split (by decide) hPow16384 hPow16384 (by decide)
  have hPow65536 : (2 : ZMod 1048573) ^ (65536 : ℕ) = 859353 := 
    pow_eq_by_split (by decide) hPow32768 hPow32768 (by decide)
  have hPow131072 : (2 : ZMod 1048573) ^ (131072 : ℕ) = 683315 := 
    pow_eq_by_split (by decide) hPow65536 hPow65536 (by decide)
  have hPow36 : (2 : ZMod 1048573) ^ (36 : ℕ) = 196608 := 
    pow_eq_by_split (by decide) hPow4 hPow32 (by decide)
  have hPow292 : (2 : ZMod 1048573) ^ (292 : ℕ) = 551665 := 
    pow_eq_by_split (by decide) hPow36 hPow256 (by decide)
  have hPow2340 : (2 : ZMod 1048573) ^ (2340 : ℕ) = 762845 := 
    pow_eq_by_split (by decide) hPow292 hPow2048 (by decide)
  have hPow18724 : (2 : ZMod 1048573) ^ (18724 : ℕ) = 532320 := 
    pow_eq_by_split (by decide) hPow2340 hPow16384 (by decide)
  have hPow149796 : (2 : ZMod 1048573) ^ (149796 : ℕ) = 655684 := 
    pow_eq_by_split (by decide) hPow18724 hPow131072 (by decide)
  have hc : ((2 : ZMod 1048573) ^ (149796 : ℕ)) ^ (7 : ℕ) = 1 := by
    rw [hPow149796]
    decide
  have hn : (2 : ZMod 1048573) ^ (149796 : ℕ) ≠ 1 := by
    rw [hPow149796]
    decide
  have horder := orderOf_eq_prime hc hn
  intro hd
  have hz := (ZMod.natCast_eq_zero_iff (2 ^ m + 1) 1048573).mpr hd
  push_cast at hz
  have hneg : (2 : ZMod 1048573) ^ m = -1 := eq_neg_of_add_eq_zero_left hz
  have hh : ((2 : ZMod 1048573) ^ (149796 : ℕ)) ^ m = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, hneg,
      (show Even (149796 : ℕ) from ⟨74898, rfl⟩).neg_pow, one_pow]
  have h7 := orderOf_dvd_of_pow_eq_one hh
  rw [horder] at h7
  exact hm28 (by omega)

private theorem no_fortyone_root_1048573 {e : ℕ} (he : 32 ∣ e) :
    ¬ 1048573 ∣ 1 + 41 ^ e := by
  obtain ⟨k, rfl⟩ := he
  have hc : ((41 : ZMod 1048573) ^ (32 : ℕ)) ^ (1971 : ℕ) = 1 := by decide
  intro hd
  have hz := (ZMod.natCast_eq_zero_iff (1 + 41 ^ (32 * k)) 1048573).mpr hd
  push_cast at hz
  rw [pow_mul, add_comm] at hz
  have hneg : ((41 : ZMod 1048573) ^ (32 : ℕ)) ^ k = -1 := eq_neg_of_add_eq_zero_left hz
  have hh : (((41 : ZMod 1048573) ^ (32 : ℕ)) ^ k) ^ (1971 : ℕ) = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, hc, one_pow]
  rw [hneg] at hh
  exact (by decide : (-1 : ZMod 1048573) ^ (1971 : ℕ) ≠ 1) hh

private theorem source_of_no_roots {m e q : ℕ} {P : Finset ℕ} {Q : ℕ → Prop}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hq : q ∈ P) (hq41 : q ≠ 41)
    (h2 : ¬ q ∣ 2 ^ m + 1) (h41 : ¬ q ∣ 1 + 41 ^ e)
    (hQ : ∀ p ∈ P, q ∣ p + 1 → Q p) :
    ∃! p : ℕ, p ∈ P ∧ q ∣ p + 1 ∧ Q p := by
  have hc := (hP q hq).1
  have hK : ∀ c : ℕ, c.Prime → c ∣ 41 ^ e → c ∈ ({41} : Finset ℕ) :=
    fun c hcd hdiv => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hcd (by norm_num)).mp (hcd.dvd_of_dvd_pow hdiv))
  obtain ⟨_, _, F3, _, _, _, _, _⟩ := facts hP hK E
  have hd : q ∣ (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) := by
    rw [E]
    exact (Finset.dvd_prod_of_mem (fun p => p) hq).mul_left _
  have hleft : ¬ q ∣ (2 ^ m + 1) * (1 + 41 ^ e) := by
    rw [hc.dvd_mul]
    exact fun h => h.elim h2 h41
  obtain ⟨p, hp, hdiv⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp
    ((hc.dvd_mul.mp hd).resolve_left hleft)
  have hqK : q ∉ ({41} : Finset ℕ) := by simpa using hq41
  exact ⟨p, ⟨hp, hdiv, hQ p hp hdiv⟩, fun r hr => F3 q hc (hP q hq).2 hqK r hr.1 p hp hr.2.1 hdiv⟩

/-- Under the modulus-28 exclusion 1048573 has a unique large simple source. -/
theorem source_of_1048573 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm28 : m % 28 ≠ 14) (he : 32 ∣ e) (hq : 1048573 ∈ P) :
    ∃! p : ℕ, p ∈ P ∧ 1048573 ∣ p + 1 ∧ 46137211 ≤ p :=
  source_of_no_roots hP E hq (by decide) (no_two_root_1048573 hm4 hm28)
    (no_fortyone_root_1048573 he) (fun _ hp hd => supplier_bound_1048573 hP E hm4 hp hd)

private theorem arithmetic_supplier_bound_671743 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 671743 ∣ p + 1) (h3 : ¬ 3 ∣ p + 1) (h7 : ¬ 7 ∣ p + 1)
    (h11 : ¬ 11 ∣ p + 1) : 57769897 ≤ p := by
  by_contra! hsmall
  obtain ⟨t, htpos, heq⟩ := supplier_even_multiplier hp hp2 (by norm_num) hd
  have htlt : t < 43 := by clear * - hsmall heq; omega
  have hpEq : p = 1343486 * t - 1 := by rw [← heq, Nat.add_sub_cancel]
  rw [hpEq] at hp h3 h7 h11
  clear * - htpos htlt hp h3 h7 h11
  interval_cases t
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 5 ∣ 1343485) (by norm_num) (by norm_num)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 3 ∣ 2686971) (by norm_num) (by norm_num)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 71 ∣ 4030457) (by norm_num) (by norm_num)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 31 ∣ 5373943) (by norm_num) (by norm_num)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 3 ∣ 6717429) (by norm_num) (by norm_num)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 5 ∣ 8060915) (by norm_num) (by norm_num)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 23 ∣ 9404401) (by norm_num) (by norm_num)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 3 ∣ 10747887) (by norm_num) (by norm_num)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 7 ∣ 12091373) (by norm_num) (by norm_num)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 29 ∣ 13434859) (by norm_num) (by norm_num)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 3 ∣ 14778345) (by norm_num) (by norm_num)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 11 ∣ 16121831) (by norm_num) (by norm_num)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 509 ∣ 17465317) (by norm_num) (by norm_num)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 3 ∣ 18808803) (by norm_num) (by norm_num)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 137 ∣ 20152289) (by norm_num) (by norm_num)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 5 ∣ 21495775) (by norm_num) (by norm_num)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 3 ∣ 22839261) (by norm_num) (by norm_num)) hp
  · exact h3 (by norm_num : 3 ∣ 24182748)
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 149 ∣ 25526233) (by norm_num) (by norm_num)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 3 ∣ 26869719) (by norm_num) (by norm_num)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 5 ∣ 28213205) (by norm_num) (by norm_num)) hp
  · exact h11 (by norm_num : 11 ∣ 29556692)
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 3 ∣ 30900177) (by norm_num) (by norm_num)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 53 ∣ 32243663) (by norm_num) (by norm_num)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 61 ∣ 33587149) (by norm_num) (by norm_num)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 3 ∣ 34930635) (by norm_num) (by norm_num)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 13 ∣ 36274121) (by norm_num) (by norm_num)) hp
  · exact h7 (by norm_num : 7 ∣ 37617608)
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 3 ∣ 38961093) (by norm_num) (by norm_num)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 7 ∣ 40304579) (by norm_num) (by norm_num)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 5 ∣ 41648065) (by norm_num) (by norm_num)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 3 ∣ 42991551) (by norm_num) (by norm_num)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 19 ∣ 44335037) (by norm_num) (by norm_num)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 11 ∣ 45678523) (by norm_num) (by norm_num)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 3 ∣ 47022009) (by norm_num) (by norm_num)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 5 ∣ 48365495) (by norm_num) (by norm_num)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 7 ∣ 49708981) (by norm_num) (by norm_num)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 3 ∣ 51052467) (by norm_num) (by norm_num)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 29 ∣ 52395953) (by norm_num) (by norm_num)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 13 ∣ 53739439) (by norm_num) (by norm_num)) hp
  · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 3 ∣ 55082925) (by norm_num) (by norm_num)) hp
  · exact h3 (by norm_num : 3 ∣ 56426412)


/-- With 3301 present and 11 excluded, a simple source of 671743 is at least 57769897. -/
theorem supplier_bound_671743 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (h3301 : 3301 ∈ P) (hn11 : 11 ∉ P)
    (hp : p ∈ P) (hd : 671743 ∣ p + 1) : 57769897 ≤ p := by
  have hz : Nat.Prime 41 := by norm_num
  have hK : ∀ c : ℕ, c.Prime → c ∣ 41 ^ e → c ∈ ({41} : Finset ℕ) :=
    fun c hc hdiv => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hdiv))
  obtain ⟨F1, _, F3, _, _, _, _, _⟩ := facts hP hK E
  obtain ⟨_, _, _, h3src⟩ := setup5 hP hz (by decide) E hm4
  have h13 := F1 13 (by decide) (by decide) (by decide) 3301 h3301 (by decide)
  apply arithmetic_supplier_bound_671743 (hP p hp).1 (hP p hp).2 hd
  · intro d
    exact (by decide : ¬ 671743 ∣ 5 + 1) (h3src p hp d ▸ hd)
  · intro d
    have heq := F3 7 (by decide) (by decide) (by decide) p hp 13 h13 d (by decide)
    exact (by decide : ¬ 671743 ∣ 13 + 1) (heq ▸ hd)
  · intro d
    exact hn11 (F1 11 (by decide) (by decide) (by decide) p hp d)

/-- The simple source of 524287 is unique, with one small candidate. -/
theorem source_of_524287 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (he2 : 2 ∣ e) (hq : 524287 ∈ P) :
    ∃! p : ℕ, p ∈ P ∧ 524287 ∣ p + 1 ∧ (p = 1048573 ∨ 16777183 ≤ p) :=
  source_of_no_roots hP E hq (by decide) (no_even_root166783 (hP 524287 hq).1 (by decide) (by omega))
    (by rw [add_comm]; exact no_even_root166783 (hP 524287 hq).1 (by decide) he2)
    (fun _ hp hd => supplier_bound_524287 hP E hm4 hp hd)

/-- In the 26407 branch, 671743 has a unique simple source of at least 57769897. -/
theorem source_of_671743 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (he2 : 2 ∣ e) (h3301 : 3301 ∈ P) (hn11 : 11 ∉ P) (hq : 671743 ∈ P) :
    ∃! p : ℕ, p ∈ P ∧ 671743 ∣ p + 1 ∧ 57769897 ≤ p :=
  source_of_no_roots hP E hq (by decide) (no_even_root166783 (hP 671743 hq).1 (by decide) (by omega))
    (by rw [add_comm]; exact no_even_root166783 (hP 671743 hq).1 (by decide) he2)
    (fun _ hp hd => supplier_bound_671743 hP E hm4 h3301 hn11 hp hd)

/-- The simple primes forced in the branch containing 166783 and 131071. -/
def coreWith131071 : Finset ℕ := {3, 5, 7, 13, 127, 163, 1303, 3301, 3361, 8191, 26407, 166783, 131071}

private theorem core_with_131071_subset {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 41 ∉ P)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h163 : 163 ∈ P) (hn103 : 103 ∉ P) (hn2131 : 2131 ∉ P)
    (h3361 : 3361 ∈ P) (h3301 : 3301 ∈ P) (h26407 : 26407 ∈ P)
    (h166783 : 166783 ∈ P) (h131071 : 131071 ∈ P) :
    coreWith131071 ⊆ P := by
  have hz : Nat.Prime 41 := by norm_num
  have h1303 := OMA.Erdos1052Z41Requires1303.requires_1303 hP hzP E hm4 hm he h127 h163 hn103
  have h8191 := (OMA.Erdos1052Z41TwoAlternatives.requires_2131_or_8191
    hP hzP E hm4 hm he h127 h163 hn103).resolve_left hn2131
  obtain ⟨h3, h5, _, _⟩ := setup5 hP hz (by decide) E hm4
  have hK : ∀ c : ℕ, c.Prime → c ∣ 41 ^ e → c ∈ ({41} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨F1, _, _, _, _, _, _, _⟩ := facts hP hK E
  have h13 := F1 13 (by decide) (by decide) (by decide) 3301 h3301 (by decide)
  have h7 := F1 7 (by decide) (by decide) (by decide) 13 h13 (by decide)
  intro q hq
  simp only [coreWith131071, Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

/-- Any simple prime outside the forced set is at least 272717. -/
theorem additional_prime_bound_with_131071 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hS : coreWith131071 ⊆ P) : ∀ p ∈ P, p ∉ coreWith131071 → 272717 ≤ p := by
  have hcap : (2 : ℚ) ≤ (1 + 1 / (272716 : ℚ)) *
      ∏ q ∈ coreWith131071, (1 + 1 / (q : ℚ)) := by
    norm_num [coreWith131071, Finset.prod_insert, Finset.prod_singleton]
  exact fun p hp hout => Nat.succ_le_of_lt
    (OMA.Erdos1052Z83.lower_prod_cutoff hP (by norm_num) E hS hcap p hp hout)

private theorem form_supplier_131071 {i j : ℕ} (hij : 2 ^ i * 41 ^ j < 256)
    (hp : (2 * 131071 * (2 ^ i * 41 ^ j) - 1).Prime) :
    2 * 131071 * (2 ^ i * 41 ^ j) - 1 = 4194271 := by
  have hi : i < 8 := by
    by_contra! hi
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) hi
    have hmul : 2 ^ i ≤ 2 ^ i * 41 ^ j := Nat.le_mul_of_pos_right _ (by positivity)
    norm_num at hpow
    omega
  have hj : j < 2 := by
    by_contra! hj
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 41) hj
    have hmul : 41 ^ j ≤ 2 ^ i * 41 ^ j := Nat.le_mul_of_pos_left _ (by positivity)
    norm_num at hpow
    omega
  interval_cases j <;> interval_cases i <;> norm_num at hij
  all_goals norm_num at hp
  all_goals norm_num

private theorem small_cofactor_of_known_source {m e p q r : ℕ} {P : Finset ℕ}
    (hP : ∀ c ∈ P, c.Prime ∧ c ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ c ∈ P, (c + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ c ∈ P, c)
    (hm4 : m % 4 = 2) (hS : coreWith131071 ⊆ P) (hp : p ∈ P)
    (hq : q ∈ ({8191, 131071, 671743, 1048447} : Finset ℕ)) (hd : q ∣ p + 1)
    (hr : r.Prime) (hr2 : r ≠ 2) (hrd : r ∣ p + 1) (hrsmall : r < 1681) : r = 41 := by
  by_contra hr41
  have hcut := additional_prime_bound_with_131071 hP E hS
  have hz : Nat.Prime 41 := by norm_num
  have hK : ∀ c : ℕ, c.Prime → c ∣ 41 ^ e → c ∈ ({41} : Finset ℕ) :=
    fun c hc hce => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hce))
  obtain ⟨_, _, h5no, h3src⟩ := setup5 hP hz (by decide) E hm4
  obtain ⟨F1, _, F3, _, _, _, _, _⟩ := facts hP hK E
  have hrP := F1 r hr hr2 (Finset.notMem_singleton.mpr hr41) p hp hrd
  have hrS : r ∈ coreWith131071 := by
    by_contra hn
    exact (by omega : ¬ 272717 ≤ r) (hcut r hrP hn)
  have hrsmall' : r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 13 ∨ r = 127 ∨ r = 163 ∨ r = 1303 := by
    simp only [coreWith131071, Finset.mem_insert, Finset.mem_singleton] at hrS
    clear * - hrsmall hrS
    omega
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hrsmall' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [h3src p hp hrd] at hd
    rcases hq with rfl | rfl | rfl | rfl <;> norm_num at hd
  · exact h5no p hp hrd
  · rw [F3 7 hr hr2 (by decide) p hp 13 (hS (by decide)) hrd (by decide)] at hd
    rcases hq with rfl | rfl | rfl | rfl <;> norm_num at hd
  · rw [F3 13 hr hr2 (by decide) p hp 3301 (hS (by decide)) hrd (by decide)] at hd
    rcases hq with rfl | rfl | rfl | rfl <;> norm_num at hd
  · rw [F3 127 hr hr2 (by decide) p hp 3301 (hS (by decide)) hrd (by decide)] at hd
    rcases hq with rfl | rfl | rfl | rfl <;> norm_num at hd
  · rw [F3 163 hr hr2 (by decide) p hp 1303 (hS (by decide)) hrd (by decide)] at hd
    rcases hq with rfl | rfl | rfl | rfl <;> norm_num at hd
  · rw [F3 1303 hr hr2 (by decide) p hp 166783 (hS (by decide)) hrd (by decide)] at hd
    rcases hq with rfl | rfl | rfl | rfl <;> norm_num at hd

/-- The simple source of 131071 is 4194271 or is at least 67108351. -/
theorem supplier_bound_in_131071_branch {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (hS : coreWith131071 ⊆ P) (hp : p ∈ P) (hd : 131071 ∣ p + 1) :
    p = 4194271 ∨ 67108351 ≤ p := by
  by_cases hfar : 67108351 ≤ p
  · exact Or.inr hfar
  left
  obtain ⟨t, htpos, ht⟩ := supplier_even_multiplier (hP p hp).1 (hP p hp).2 (by decide) hd
  have htlt : t < 256 := by clear * - ht hfar; omega
  have hcofactor : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ t → r = 41 := by
    intro r hr hr2 hrt
    have hrd : r ∣ p + 1 := by rw [ht]; exact hrt.mul_left _
    have hrsmall : r < 1681 := (Nat.le_of_dvd htpos hrt).trans_lt (by omega)
    exact small_cofactor_of_known_source hP E hm4 hS hp (by decide) hd hr hr2 hrd hrsmall
  obtain ⟨i, j, htform⟩ := two_pow_mul_pow_of_odd_primes_eq htpos.ne' hcofactor
  have hpEq : p = 2 * 131071 * (2 ^ i * 41 ^ j) - 1 := by rw [← htform, ← ht, Nat.add_sub_cancel]
  exact hpEq.trans (form_supplier_131071 (htform ▸ htlt) (hpEq ▸ (hP p hp).1))

/-- The prime 131071 has exactly one simple source in this branch. -/
theorem source_of_131071 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (heven : 2 ∣ e) (hS : coreWith131071 ⊆ P) :
    ∃! p : ℕ, p ∈ P ∧ 131071 ∣ p + 1 ∧ (p = 4194271 ∨ 67108351 ≤ p) := by
  have hmeven : 2 ∣ m := by omega
  have htwo : ¬ 131071 ∣ 2 ^ m + 1 := no_even_root166783 (hP 131071 (hS (by decide))).1 (by decide) hmeven
  have hfortyone : ¬ 131071 ∣ 1 + 41 ^ e := by
    rw [Nat.add_comm]
    exact no_even_root166783 (hP 131071 (hS (by decide))).1 (by decide) heven
  exact source_of_no_roots hP E (hS (by decide)) (by decide) htwo hfortyone
    (fun _ hp hd => supplier_bound_in_131071_branch hP E hm4 hS hp hd)

#print axioms additional_prime_bound_with_131071
#print axioms source_of_131071

private theorem form_supplier_8191_with_131071 {i j : ℕ} (hij : 2 ^ i * 41 ^ j < 1681)
    (hp : (2 * 8191 * (2 ^ i * 41 ^ j) - 1).Prime) :
    2 * 8191 * (2 ^ i * 41 ^ j) - 1 = 16381 ∨
      2 * 8191 * (2 ^ i * 41 ^ j) - 1 = 262111 ∨
      2 * 8191 * (2 ^ i * 41 ^ j) - 1 = 1048447 := by
  have hi : i < 11 := by
    by_contra! hi
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) hi
    have hmul : 2 ^ i ≤ 2 ^ i * 41 ^ j := Nat.le_mul_of_pos_right _ (by positivity)
    norm_num at hpow
    omega
  have hj : j < 2 := by
    by_contra! hj
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 41) hj
    have hmul : 41 ^ j ≤ 2 ^ i * 41 ^ j := Nat.le_mul_of_pos_left _ (by positivity)
    norm_num at hpow
    omega
  interval_cases j <;> interval_cases i <;> norm_num at hij
  all_goals norm_num at hp
  all_goals norm_num

/-- A simple source of 8191 is 1048447 or at least 27538141 in this branch. -/
theorem supplier_8191_bound_with_131071 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (hS : coreWith131071 ⊆ P) (hp : p ∈ P) (hd : 8191 ∣ p + 1) :
    p = 1048447 ∨ 27538141 ≤ p := by
  by_cases hfar : 27538141 ≤ p
  · exact Or.inr hfar
  left
  have hcut := additional_prime_bound_with_131071 hP E hS
  obtain ⟨t, htpos, ht⟩ := supplier_even_multiplier (hP p hp).1 (hP p hp).2 (by decide) hd
  have htlt : t < 1681 := by clear * - ht hfar; omega
  have hcofactor : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ t → r = 41 := by
    intro r hr hr2 hrt
    have hrd : r ∣ p + 1 := by rw [ht]; exact hrt.mul_left _
    have hrsmall := (Nat.le_of_dvd htpos hrt).trans_lt htlt
    exact small_cofactor_of_known_source hP E hm4 hS hp (by decide) hd hr hr2 hrd hrsmall
  obtain ⟨i, j, htform⟩ := two_pow_mul_pow_of_odd_primes_eq htpos.ne' hcofactor
  have hpEq : p = 2 * 8191 * (2 ^ i * 41 ^ j) - 1 := by rw [← htform, ← ht, Nat.add_sub_cancel]
  have hcases : p = 16381 ∨ p = 262111 ∨ p = 1048447 :=
    hpEq.symm ▸ form_supplier_8191_with_131071 (htform ▸ htlt) (hpEq ▸ (hP p hp).1)
  rcases hcases with rfl | rfl | hp
  · exact ((by decide : ¬ 272717 ≤ 16381) (hcut _ hp (by decide))).elim
  · exact ((by decide : ¬ 272717 ≤ 262111) (hcut _ hp (by decide))).elim
  · exact hp

/-- The simple source of 8191 is unique and satisfies the sharpened bound. -/
theorem source_of_8191_with_131071 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (heven : 2 ∣ e) (hS : coreWith131071 ⊆ P) :
    ∃! p : ℕ, p ∈ P ∧ 8191 ∣ p + 1 ∧ (p = 1048447 ∨ 27538141 ≤ p) := by
  have h8191 : 8191 ∈ P := hS (by decide)
  have hmeven : 2 ∣ m := by omega
  have htwo : ¬ 8191 ∣ 2 ^ m + 1 := no_even_root166783 (hP 8191 h8191).1 (by decide) hmeven
  have hfortyone : ¬ 8191 ∣ 1 + 41 ^ e := by
    rw [Nat.add_comm]
    exact no_even_root166783 (hP 8191 h8191).1 (by decide) heven
  exact source_of_no_roots hP E h8191 (by decide) htwo hfortyone
    (fun _ hp hd => supplier_8191_bound_with_131071 hP E hm4 hS hp hd)

#print axioms source_of_8191_with_131071

/-- The forced primes with 671743 and 1048447 give a sharper cutoff for other simple primes. -/
theorem additional_prime_bound_with_671743_and_1048447 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hS : coreWith131071 ⊆ P) (h671743 : 671743 ∈ P) (h1048447 : 1048447 ∈ P) :
    ∀ p ∈ P, p ∉ insert 1048447 (insert 671743 coreWith131071) → 816755 ≤ p := by
  have hcap : (2 : ℚ) ≤ (1 + 1 / (816754 : ℚ)) *
      ∏ q ∈ insert 1048447 (insert 671743 coreWith131071), (1 + 1 / (q : ℚ)) := by
    norm_num [coreWith131071, Finset.prod_insert, Finset.prod_singleton]
  have hsubset := Finset.insert_subset h1048447 (Finset.insert_subset h671743 hS)
  exact fun p hp hout => Nat.succ_le_of_lt
    (OMA.Erdos1052Z83.lower_prod_cutoff hP (by norm_num) E hsubset hcap p hp hout)

private theorem form_supplier_1048447 {i j : ℕ} (hij : 2 ^ i * 41 ^ j < 1681)
    (hp : (2 * 1048447 * (2 ^ i * 41 ^ j) - 1).Prime) :
    2 * 1048447 * (2 ^ i * 41 ^ j) - 1 = 2096893 := by
  have hi : i < 11 := by
    by_contra! hi
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) hi
    have hmul : 2 ^ i ≤ 2 ^ i * 41 ^ j := Nat.le_mul_of_pos_right _ (by positivity)
    norm_num at hpow
    omega
  have hj : j < 2 := by
    by_contra! hj
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 41) hj
    have hmul : 41 ^ j ≤ 2 ^ i * 41 ^ j := Nat.le_mul_of_pos_left _ (by positivity)
    norm_num at hpow
    omega
  interval_cases j <;> interval_cases i <;> norm_num at hij
  all_goals norm_num at hp
  all_goals norm_num

private theorem form_supplier_671743 {i j : ℕ} (hij : 2 ^ i * 41 ^ j < 1312)
    (hp : (2 * 671743 * (2 ^ i * 41 ^ j) - 1).Prime) : False := by
  have hi : i < 11 := by
    by_contra! hi
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) hi
    have hmul : 2 ^ i ≤ 2 ^ i * 41 ^ j := Nat.le_mul_of_pos_right _ (by positivity)
    norm_num at hpow
    omega
  have hj : j < 2 := by
    by_contra! hj
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 41) hj
    have hmul : 41 ^ j ≤ 2 ^ i * 41 ^ j := Nat.le_mul_of_pos_left _ (by positivity)
    norm_num at hpow
    omega
  interval_cases j <;> interval_cases i <;> norm_num at hij
  all_goals norm_num at hp

/-- The two possible sizes of a simple source of 1048447 in the branch with 131071. -/
theorem supplier_bound_1048447_with_131071 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (hS : coreWith131071 ⊆ P) (hp : p ∈ P)
    (hd : 1048447 ∣ p + 1) : p = 2096893 ∨ 3524878813 ≤ p := by
  by_cases hfar : 3524878813 ≤ p
  · exact Or.inr hfar
  left
  obtain ⟨t, htpos, ht⟩ := supplier_even_multiplier (hP p hp).1 (hP p hp).2 (by decide) hd
  have htlt : t < 1681 := by clear * - ht hfar; omega
  have hcofactor : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ t → r = 41 := by
    intro r hr hr2 hrt
    have hrd : r ∣ p + 1 := by rw [ht]; exact hrt.mul_left _
    have hrsmall := (Nat.le_of_dvd htpos hrt).trans_lt htlt
    exact small_cofactor_of_known_source hP E hm4 hS hp (by decide) hd hr hr2 hrd hrsmall
  obtain ⟨i, j, htform⟩ := two_pow_mul_pow_of_odd_primes_eq htpos.ne' hcofactor
  have hpEq : p = 2 * 1048447 * (2 ^ i * 41 ^ j) - 1 := by rw [← htform, ← ht, Nat.add_sub_cancel]
  exact hpEq.symm ▸ form_supplier_1048447 (htform ▸ htlt) (hpEq ▸ (hP p hp).1)

/-- A simple source of 671743 is at least 1762653631 in the branch with 131071. -/
theorem supplier_bound_671743_with_131071 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (hS : coreWith131071 ⊆ P) (hp : p ∈ P)
    (hd : 671743 ∣ p + 1) : 1762653631 ≤ p := by
  by_contra hfar
  obtain ⟨t, htpos, ht⟩ := supplier_even_multiplier (hP p hp).1 (hP p hp).2 (by decide) hd
  have htlt : t < 1312 := by clear * - ht hfar; omega
  have hcofactor : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ t → r = 41 := by
    intro r hr hr2 hrt
    have hrd : r ∣ p + 1 := by rw [ht]; exact hrt.mul_left _
    have hrsmall : r < 1681 := (Nat.le_of_dvd htpos hrt).trans_lt (lt_trans htlt (by decide))
    exact small_cofactor_of_known_source hP E hm4 hS hp (by decide) hd hr hr2 hrd hrsmall
  obtain ⟨i, j, htform⟩ := two_pow_mul_pow_of_odd_primes_eq htpos.ne' hcofactor
  have hpEq : p = 2 * 671743 * (2 ^ i * 41 ^ j) - 1 := by rw [← htform, ← ht, Nat.add_sub_cancel]
  exact form_supplier_671743 (htform ▸ htlt) (hpEq ▸ (hP p hp).1)

/-- The simple source of 1048447 is unique, with one small candidate. -/
theorem source_of_1048447_with_131071 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (he2 : 2 ∣ e) (hS : coreWith131071 ⊆ P)
    (hq : 1048447 ∈ P) : ∃! p : ℕ, p ∈ P ∧ 1048447 ∣ p + 1 ∧ (p = 2096893 ∨ 3524878813 ≤ p) :=
  source_of_no_roots hP E hq (by decide)
    (no_even_root166783 (hP 1048447 hq).1 (by decide) (by omega))
    (by rw [add_comm]; exact no_even_root166783 (hP 1048447 hq).1 (by decide) he2)
    (fun _ hp hd => supplier_bound_1048447_with_131071 hP E hm4 hS hp hd)

/-- The source of 671743 is unique, with the sharper lower bound in the 131071 branch. -/
theorem source_of_671743_with_131071 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (he2 : 2 ∣ e) (hS : coreWith131071 ⊆ P)
    (hq : 671743 ∈ P) : ∃! p : ℕ, p ∈ P ∧ 671743 ∣ p + 1 ∧ 1762653631 ≤ p :=
  source_of_no_roots hP E hq (by decide)
    (no_even_root166783 (hP 671743 hq).1 (by decide) (by omega))
    (by rw [add_comm]; exact no_even_root166783 (hP 671743 hq).1 (by decide) he2)
    (fun _ hp hd => supplier_bound_671743_with_131071 hP E hm4 hS hp hd)

theorem exponent_ge_61_with_131071 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hS : coreWith131071 ⊆ P) : 61 ≤ m := by
  have hdivS : 2 ^ 61 ∣ ∏ p ∈ coreWith131071, (p + 1) := by
    norm_num [coreWith131071, Finset.prod_insert, Finset.prod_singleton]
  have hdivP := hdivS.trans (Finset.prod_dvd_prod_of_subset _ _ (fun p => p + 1) hS)
  have h41even : 2 ∣ 1 + 41 ^ e := by
    have h41odd : Odd (41 ^ e) := (show Odd (41 : ℕ) by decide).pow
    obtain ⟨k, hk⟩ := h41odd
    exact ⟨k + 1, by omega⟩
  have hdiv : 2 ^ (61 + 1) ∣ 2 ^ (m + 1) * (41 ^ e * ∏ p ∈ P, p) := by
    rw [← mul_assoc, ← E, mul_assoc, pow_succ, mul_comm (2 ^ 61) 2]
    exact (mul_dvd_mul h41even hdivP).mul_left _
  have hno_two : ¬ 2 ∣ 41 ^ e * ∏ p ∈ P, p := by
    intro h
    rcases Nat.prime_two.dvd_mul.mp h with h | h
    · exact (by decide : ¬ 2 ∣ (41 : ℕ)) (Nat.prime_two.dvd_of_dvd_pow h)
    · obtain ⟨p, hp, hdp⟩ := (Prime.dvd_finsetProd_iff Nat.prime_two.prime _).mp h
      exact (hP p hp).2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hP p hp).1).mp hdp).symm
  have hcop := (Nat.prime_two.coprime_iff_not_dvd.mpr hno_two).pow_left (61 + 1)
  have hpower : 2 ^ (61 + 1) ∣ 2 ^ (m + 1) := hcop.dvd_of_dvd_mul_right hdiv
  have h := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < (2 : ℕ))).mp hpower
  omega

theorem supplier_bound_4194271 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 4194271 ∣ p + 1) : 33554167 ≤ p := by
  by_contra! hsmall
  obtain ⟨t, htpos, ht⟩ := supplier_even_multiplier hp hp2 (by decide) hd
  have htlt : t < 4 := by clear * - ht hsmall; omega
  have hpeq : p = 8388542 * t - 1 := by rw [← ht, Nat.add_sub_cancel]
  rw [hpeq] at hp
  clear * - htpos htlt hp
  interval_cases t
  · exact (show 7 = 1 ∨ 7 = 8388541 from (Nat.dvd_prime hp).mp (by decide)).elim (by decide) (by decide)
  · exact (show 3 = 1 ∨ 3 = 16777083 from (Nat.dvd_prime hp).mp (by decide)).elim (by decide) (by decide)
  · exact (show 5 = 1 ∨ 5 = 25165625 from (Nat.dvd_prime hp).mp (by decide)).elim (by decide) (by decide)

private inductive CapCase where
  | no262111
  | no524287
  | no671743
  | closedNear
  | mersenne
  | mersenneFar
  | mersenneNo524287
  | mersenneWithout2096893
  deriving DecidableEq

private theorem no262111_ne_no524287 : CapCase.no262111 ≠ .no524287 := by decide
private theorem no262111_ne_no671743 : CapCase.no262111 ≠ .no671743 := by decide
private theorem no262111_ne_closedNear : CapCase.no262111 ≠ .closedNear := by decide
private theorem no524287_ne_no262111 : CapCase.no524287 ≠ .no262111 := by decide
private theorem no524287_ne_no671743 : CapCase.no524287 ≠ .no671743 := by decide
private theorem no524287_ne_closedNear : CapCase.no524287 ≠ .closedNear := by decide
private theorem no671743_ne_no262111 : CapCase.no671743 ≠ .no262111 := by decide
private theorem no671743_ne_no524287 : CapCase.no671743 ≠ .no524287 := by decide
private theorem no671743_ne_closedNear : CapCase.no671743 ≠ .closedNear := by decide
private theorem closedNear_ne_no262111 : CapCase.closedNear ≠ .no262111 := by decide
private theorem closedNear_ne_no524287 : CapCase.closedNear ≠ .no524287 := by decide
private theorem closedNear_ne_no671743 : CapCase.closedNear ≠ .no671743 := by decide

private theorem no262111_ne_mersenne : CapCase.no262111 ≠ .mersenne := by decide
private theorem no524287_ne_mersenne : CapCase.no524287 ≠ .mersenne := by decide
private theorem no671743_ne_mersenne : CapCase.no671743 ≠ .mersenne := by decide
private theorem closedNear_ne_mersenne : CapCase.closedNear ≠ .mersenne := by decide
private theorem mersenne_ne_no262111 : CapCase.mersenne ≠ .no262111 := by decide
private theorem mersenne_ne_no524287 : CapCase.mersenne ≠ .no524287 := by decide
private theorem mersenne_ne_no671743 : CapCase.mersenne ≠ .no671743 := by decide
private theorem mersenne_ne_closedNear : CapCase.mersenne ≠ .closedNear := by decide

private theorem no262111_ne_mersenneFar : CapCase.no262111 ≠ .mersenneFar := by decide
private theorem no524287_ne_mersenneFar : CapCase.no524287 ≠ .mersenneFar := by decide
private theorem no671743_ne_mersenneFar : CapCase.no671743 ≠ .mersenneFar := by decide
private theorem closedNear_ne_mersenneFar : CapCase.closedNear ≠ .mersenneFar := by decide
private theorem mersenne_ne_mersenneFar : CapCase.mersenne ≠ .mersenneFar := by decide
private theorem mersenneFar_ne_no262111 : CapCase.mersenneFar ≠ .no262111 := by decide
private theorem mersenneFar_ne_no524287 : CapCase.mersenneFar ≠ .no524287 := by decide
private theorem mersenneFar_ne_no671743 : CapCase.mersenneFar ≠ .no671743 := by decide
private theorem mersenneFar_ne_closedNear : CapCase.mersenneFar ≠ .closedNear := by decide
private theorem mersenneFar_ne_mersenne : CapCase.mersenneFar ≠ .mersenne := by decide
private theorem no262111_ne_mersenneNo524287 : CapCase.no262111 ≠ .mersenneNo524287 := by decide
private theorem no524287_ne_mersenneNo524287 : CapCase.no524287 ≠ .mersenneNo524287 := by decide
private theorem no671743_ne_mersenneNo524287 : CapCase.no671743 ≠ .mersenneNo524287 := by decide
private theorem closedNear_ne_mersenneNo524287 : CapCase.closedNear ≠ .mersenneNo524287 := by decide
private theorem mersenne_ne_mersenneNo524287 : CapCase.mersenne ≠ .mersenneNo524287 := by decide
private theorem mersenneFar_ne_mersenneNo524287 : CapCase.mersenneFar ≠ .mersenneNo524287 := by decide
private theorem mersenneNo524287_ne_no262111 : CapCase.mersenneNo524287 ≠ .no262111 := by decide
private theorem mersenneNo524287_ne_no524287 : CapCase.mersenneNo524287 ≠ .no524287 := by decide
private theorem mersenneNo524287_ne_no671743 : CapCase.mersenneNo524287 ≠ .no671743 := by decide
private theorem mersenneNo524287_ne_closedNear : CapCase.mersenneNo524287 ≠ .closedNear := by decide
private theorem mersenneNo524287_ne_mersenne : CapCase.mersenneNo524287 ≠ .mersenne := by decide
private theorem mersenneNo524287_ne_mersenneFar : CapCase.mersenneNo524287 ≠ .mersenneFar := by decide
private theorem no262111_ne_mersenneWithout2096893 : CapCase.no262111 ≠ .mersenneWithout2096893 := by decide
private theorem no524287_ne_mersenneWithout2096893 : CapCase.no524287 ≠ .mersenneWithout2096893 := by decide
private theorem no671743_ne_mersenneWithout2096893 : CapCase.no671743 ≠ .mersenneWithout2096893 := by decide
private theorem closedNear_ne_mersenneWithout2096893 : CapCase.closedNear ≠ .mersenneWithout2096893 := by decide
private theorem mersenne_ne_mersenneWithout2096893 : CapCase.mersenne ≠ .mersenneWithout2096893 := by decide
private theorem mersenneFar_ne_mersenneWithout2096893 : CapCase.mersenneFar ≠ .mersenneWithout2096893 := by decide
private theorem mersenneNo524287_ne_mersenneWithout2096893 : CapCase.mersenneNo524287 ≠ .mersenneWithout2096893 := by decide
private theorem mersenneWithout2096893_ne_no262111 : CapCase.mersenneWithout2096893 ≠ .no262111 := by decide
private theorem mersenneWithout2096893_ne_no524287 : CapCase.mersenneWithout2096893 ≠ .no524287 := by decide
private theorem mersenneWithout2096893_ne_no671743 : CapCase.mersenneWithout2096893 ≠ .no671743 := by decide
private theorem mersenneWithout2096893_ne_closedNear : CapCase.mersenneWithout2096893 ≠ .closedNear := by decide
private theorem mersenneWithout2096893_ne_mersenne : CapCase.mersenneWithout2096893 ≠ .mersenne := by decide
private theorem mersenneWithout2096893_ne_mersenneFar : CapCase.mersenneWithout2096893 ≠ .mersenneFar := by decide
private theorem mersenneWithout2096893_ne_mersenneNo524287 : CapCase.mersenneWithout2096893 ≠ .mersenneNo524287 := by decide
attribute [local simp]
  no262111_ne_no524287 no262111_ne_no671743 no262111_ne_closedNear no524287_ne_no262111 no524287_ne_no671743 no524287_ne_closedNear no671743_ne_no262111 no671743_ne_no524287 no671743_ne_closedNear closedNear_ne_no262111 closedNear_ne_no524287 closedNear_ne_no671743
  no262111_ne_mersenne no524287_ne_mersenne no671743_ne_mersenne closedNear_ne_mersenne mersenne_ne_no262111 mersenne_ne_no524287 mersenne_ne_no671743 mersenne_ne_closedNear
  no262111_ne_mersenneFar no524287_ne_mersenneFar no671743_ne_mersenneFar closedNear_ne_mersenneFar mersenne_ne_mersenneFar mersenneFar_ne_no262111 mersenneFar_ne_no524287 mersenneFar_ne_no671743 mersenneFar_ne_closedNear mersenneFar_ne_mersenne
  no262111_ne_mersenneNo524287 no524287_ne_mersenneNo524287 no671743_ne_mersenneNo524287 closedNear_ne_mersenneNo524287 mersenne_ne_mersenneNo524287 mersenneFar_ne_mersenneNo524287 mersenneNo524287_ne_no262111 mersenneNo524287_ne_no524287 mersenneNo524287_ne_no671743 mersenneNo524287_ne_closedNear mersenneNo524287_ne_mersenne mersenneNo524287_ne_mersenneFar
  no262111_ne_mersenneWithout2096893 no524287_ne_mersenneWithout2096893 no671743_ne_mersenneWithout2096893 closedNear_ne_mersenneWithout2096893 mersenne_ne_mersenneWithout2096893 mersenneFar_ne_mersenneWithout2096893 mersenneNo524287_ne_mersenneWithout2096893 mersenneWithout2096893_ne_no262111 mersenneWithout2096893_ne_no524287 mersenneWithout2096893_ne_no671743 mersenneWithout2096893_ne_closedNear mersenneWithout2096893_ne_mersenne mersenneWithout2096893_ne_mersenneFar mersenneWithout2096893_ne_mersenneNo524287

private abbrev omitWeight (mode : CapCase) (p : ℕ) : Prop :=
  (p = 524287 ∧ (mode = .no524287 ∨ mode = .mersenne ∨ mode = .mersenneNo524287 ∨ mode = .mersenneWithout2096893)) ∨
    (p = 671743 ∧ (mode = .no671743 ∨ mode = .mersenne ∨ mode = .mersenneFar))

private def capPremises (mode : CapCase) (P : Finset ℕ) : Prop :=
  match mode with
  | .no262111 => 262111 ∉ P
  | .no524287 => 262111 ∈ P ∧ 524287 ∉ P
  | .no671743 => 262111 ∈ P ∧ 671743 ∉ P
  | .closedNear => 262111 ∈ P
  | .mersenne => 262111 ∉ P ∧ 524287 ∉ P ∧ 671743 ∉ P
  | .mersenneFar => 262111 ∉ P ∧ 671743 ∉ P ∧ 1048573 ∉ P ∧ 1048447 ∉ P
  | .mersenneNo524287 => 262111 ∉ P ∧ 524287 ∉ P ∧ 1048447 ∉ P
  | .mersenneWithout2096893 =>
      262111 ∉ P ∧ 524287 ∉ P ∧ 1048447 ∈ P ∧ 2096893 ∉ P

private def capMersenne (mode : CapCase) (P : Finset ℕ) : Prop :=
  match mode with
  | .mersenne | .mersenneFar | .mersenneNo524287 | .mersenneWithout2096893 => 131071 ∈ P
  | _ => 131071 ∉ P

private def b8191VeryFar : ℚ := (8192 / 8191) * ratio 27538141
private def b524287Far : ℚ := (524288 / 524287) * ratio 16777183
private def b131071WithSource : ℚ := (131072 / 131071) * ratio 4194271
private def b4194271 : ℚ := (4194272 / 4194271) * ratio 33554167
private def b131071WithBoundedSource : ℚ := (131072 / 131071) * b4194271
private def b1048447Far : ℚ := (1048448 / 1048447) * ratio 3524878813
private def b8191With1048447 : ℚ := (8192 / 8191) * b1048447Far

private def b166783 : ℚ := (166784 / 166783) * ratio 12341941
private def b1303Near : ℚ := (1304 / 1303) * b166783
private def b163Near : ℚ := (164 / 163) * b1303Near
private def b8191Far : ℚ := (8192 / 8191) * ratio 1048447
private def b524221 : ℚ := (524222 / 524221) * ratio 28307933
private def b262111 : ℚ := (262112 / 262111) * b524221
private def b671743 : ℚ := (671744 / 671743) * ratio 57769897
private def b8191Near : ℚ := (8192 / 8191) * b262111
private def b1048573 : ℚ := (1048574 / 1048573) * ratio 46137211
private def b524287 : ℚ := (524288 / 524287) * b1048573
private def weight166783 (mode : CapCase) (p : ℕ) : ℚ :=
  if omitWeight mode p then 1 else
  if p = 131071 ∧ mode = .mersenneWithout2096893 then b131071WithBoundedSource else
  if p = 4194271 ∧ mode = .mersenneWithout2096893 then b4194271 else
  if p = 131071 ∧ (mode = .mersenne ∨ mode = .mersenneFar ∨ mode = .mersenneNo524287) then b131071WithSource else
  if p = 1048447 ∧ mode = .mersenneWithout2096893 then b1048447Far else
  if p = 524287 ∧ mode = .mersenneFar then b524287Far else
  if p = 524287 ∧ (mode = .no671743 ∨ mode = .closedNear) then b524287 else
  if p = 1048573 ∧ (mode = .no671743 ∨ mode = .closedNear) then b1048573 else
  if p = 671743 ∧ (mode = .closedNear ∨ mode = .mersenneNo524287 ∨ mode = .mersenneWithout2096893) then b671743 else
  if p = 163 then b163Near else if p = 1303 then b1303Near else
  if p = 166783 then b166783 else
  if p = 8191 then
    (if mode = .mersenneWithout2096893 then b8191With1048447 else
      if mode = .mersenneFar ∨ mode = .mersenneNo524287 then b8191VeryFar else
      if mode = .no262111 ∨ mode = .mersenne then b8191Far else b8191Near) else
  if p = 262111 then b262111 else if p = 524221 then b524221 else weight p

private theorem weight166783_bounds (mode : CapCase) {p : ℕ} (hp : 2 ≤ p)
    (hn : p ∈ excluded → p = 131071 ∧ (mode = .mersenne ∨ mode = .mersenneFar ∨ mode = .mersenneNo524287 ∨ mode = .mersenneWithout2096893))
    (hskip : ¬ omitWeight mode p) :
    1 + 1 / (p : ℚ) ≤ weight166783 mode p ∧ weight166783 mode p ≤ ratio p := by
  rcases eq_or_ne p 131071 with rfl | h131071
  · rcases (hn (by decide)).2 with rfl | rfl | rfl | rfl <;>
      norm_num [weight166783, omitWeight, b131071WithSource, b131071WithBoundedSource, b4194271, ratio]
  rcases eq_or_ne p 4194271 with rfl | h4194271
  · cases mode <;> norm_num [weight166783, omitWeight, weight, excluded, b4194271, ratio]
  rcases eq_or_ne p 1048447 with rfl | h1048447
  · cases mode <;> norm_num [weight166783, omitWeight, weight, excluded, b1048447Far, ratio]
  rcases eq_or_ne p 524287 with rfl | h524287
  · cases mode with
    | no262111 => norm_num [weight166783, omitWeight, weight, excluded, ratio]
    | no524287 => exact (hskip (Or.inl ⟨rfl, Or.inl rfl⟩)).elim
    | mersenne => exact (hskip (Or.inl ⟨rfl, Or.inr (Or.inl rfl)⟩)).elim
    | mersenneNo524287 => exact (hskip (Or.inl ⟨rfl, Or.inr (Or.inr (Or.inl rfl))⟩)).elim
    | mersenneWithout2096893 => exact (hskip (Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr rfl))⟩)).elim
    | no671743 | closedNear => norm_num [weight166783, omitWeight, b524287, b1048573, ratio]
    | mersenneFar => norm_num [weight166783, omitWeight, b524287Far, ratio]
  rcases eq_or_ne p 1048573 with rfl | h1048573
  · cases mode <;> norm_num [weight166783, omitWeight, weight, excluded, b1048573, ratio]
  rcases eq_or_ne p 671743 with rfl | h671743
  · cases mode with
    | no671743 => exact (hskip (Or.inr ⟨rfl, Or.inl rfl⟩)).elim
    | mersenne => exact (hskip (Or.inr ⟨rfl, Or.inr (Or.inl rfl)⟩)).elim
    | mersenneFar => exact (hskip (Or.inr ⟨rfl, Or.inr (Or.inr rfl)⟩)).elim
    | _ => norm_num [weight166783, omitWeight, b671743, weight, excluded, ratio]
  rcases eq_or_ne p 163 with rfl | h163
  · norm_num [weight166783, omitWeight, b163Near, b1303Near, b166783, ratio]
  rcases eq_or_ne p 1303 with rfl | h1303
  · norm_num [weight166783, omitWeight, b1303Near, b166783, ratio]
  rcases eq_or_ne p 166783 with rfl | h166783
  · norm_num [weight166783, omitWeight, b166783, ratio]
  rcases eq_or_ne p 8191 with rfl | h8191
  · cases mode <;> norm_num [weight166783, omitWeight, b8191Far, b8191VeryFar, b524287Far, b8191Near, b262111, b524221, b8191With1048447, b1048447Far, ratio]
  rcases eq_or_ne p 262111 with rfl | h262111
  · norm_num [weight166783, omitWeight, b262111, b524221, ratio]
  rcases eq_or_ne p 524221 with rfl | h524221
  · norm_num [weight166783, omitWeight, b524221, ratio]
  simpa [weight166783, hskip, h131071, h4194271, h1048447, h524287, h1048573, h671743, h163, h1303, h166783, h8191, h262111, h524221] using
    weight_bounds hp (fun h => h131071 (hn h).1)

private def leafCap166783 (mode : CapCase) : ℚ := (∏ p ∈ leafExceptions, weight166783 mode p) * leafTail
private def mersenneCap166783 (mode : CapCase) : ℚ :=
  (∏ p ∈ mersenneExceptions, weight166783 mode p) * (536870912 / 536870911)

private theorem leaf_bound166783 (mode : CapCase) {T : Finset ℕ} (hTp : ∀ p ∈ T, p.Prime)
    (hL : ∀ x ∈ T, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ x + 1 = 2 ^ k * 41 ^ j)
    (hβ : ∀ p ∈ T, 1 ≤ weight166783 mode p ∧ weight166783 mode p ≤ ratio p) :
    ∏ p ∈ T, weight166783 mode p ≤ leafCap166783 mode := by
  classical
  have hd : ∀ p ∈ leafExceptions, 1 ≤ weight166783 mode p := by
    intro p hp
    simp only [leafExceptions, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases mode <;>
      norm_num [weight166783, omitWeight, weight, excluded, ratio, b163Near, b1303Near, b166783, b3361, b671743]
  have hsplit := split_product (weight166783 mode) hβ hd
  have htail := leaf_tail_bound (R := T.filter (fun p => p ∉ leafExceptions))
    (fun p hp => hTp p (Finset.mem_filter.mp hp).1)
    (fun _ hp => (Finset.mem_filter.mp hp).2) (fun p hp => hL p (Finset.mem_filter.mp hp).1)
  exact hsplit.trans (mul_le_mul_of_nonneg_left htail
    (Finset.prod_nonneg fun p hp => zero_le_one.trans (hd p hp)))

private def capMinExponent166783 (mode : CapCase) : ℕ :=
  if mode = .mersenneWithout2096893 then 26 else 22

private theorem cap_certificate166783 (mode : CapCase) :
    (1 + 1 / (2 : ℚ) ^ capMinExponent166783 mode) * (((1 + 41 ^ 32 : ℕ) : ℚ) / ((41 ^ 32 : ℕ) : ℚ)) *
      (mersenneCap166783 mode * leafCap166783 mode) < 2 := by
  cases mode <;> norm_num [capMinExponent166783, mersenneCap166783, leafCap166783, leafTail, mersenneExceptions, leafExceptions, weight166783, omitWeight, weight, excluded,
    Finset.prod_insert, Finset.prod_singleton, ratio, b131071WithSource, b131071WithBoundedSource, b4194271, b1048447Far, b8191With1048447, b7, b13, b3301, b26407, b163Near, b1303Near, b166783, b3361, b8191Far, b8191VeryFar, b524287Far, b8191Near, b262111, b524221, b524287, b1048573, b671743]

set_option maxHeartbeats 1500000 in
/-- Contradictions from the product bounds for the three missing-prime cases. -/
private theorem close_166783_cases {m e : ℕ} {P : Finset ℕ} (mode : CapCase)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 41 ∉ P)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e) (hedvd : 32 ∣ e)
    (h127 : 127 ∈ P) (h163 : 163 ∈ P) (hn103 : 103 ∉ P) (hn2131 : 2131 ∉ P)
    (h3361 : 3361 ∈ P) (h3301 : 3301 ∈ P) (h26407 : 26407 ∈ P) (h166783 : 166783 ∈ P)
    (hmersenne : capMersenne mode P) (hmode : capPremises mode P) : False := by
  classical
  have hskip (p : ℕ) (hp : p ∈ P) : ¬ omitWeight mode p := by
    rintro (⟨rfl, rfl | rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩)
    · exact (show 262111 ∈ P ∧ 524287 ∉ P from hmode).2 hp
    · exact (show 262111 ∉ P ∧ 524287 ∉ P ∧ 671743 ∉ P from hmode).2.1 hp
    · exact (show 262111 ∉ P ∧ 524287 ∉ P ∧ 1048447 ∉ P from hmode).2.1 hp
    · exact (show 262111 ∉ P ∧ 524287 ∉ P ∧ 1048447 ∈ P ∧ 2096893 ∉ P from hmode).2.1 hp
    · exact (show 262111 ∈ P ∧ 671743 ∉ P from hmode).2 hp
    · exact (show 262111 ∉ P ∧ 524287 ∉ P ∧ 671743 ∉ P from hmode).2.2 hp
    · exact (show 262111 ∉ P ∧ 671743 ∉ P ∧ 1048573 ∉ P ∧ 1048447 ∉ P from hmode).2.1 hp
  have hnear (hne : ¬ (mode = .no262111 ∨ mode = .mersenne ∨ mode = .mersenneFar ∨ mode = .mersenneNo524287 ∨ mode = .mersenneWithout2096893)) : 262111 ∈ P := by
    cases mode with
    | no262111 => exact (hne (Or.inl rfl)).elim
    | no524287 => exact (show 262111 ∈ P ∧ 524287 ∉ P from hmode).1
    | no671743 => exact (show 262111 ∈ P ∧ 671743 ∉ P from hmode).1
    | closedNear => exact hmode
    | mersenne => exact (hne (Or.inr (Or.inl rfl))).elim
    | mersenneFar => exact (hne (Or.inr (Or.inr (Or.inl rfl)))).elim
    | mersenneNo524287 => exact (hne (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).elim
    | mersenneWithout2096893 => exact (hne (Or.inr (Or.inr (Or.inr (Or.inr rfl))))).elim
  have hmode_of_131071 (hp : 131071 ∈ P) :
      mode = .mersenne ∨ mode = .mersenneFar ∨ mode = .mersenneNo524287 ∨ mode = .mersenneWithout2096893 := by
    cases mode <;>
      first
      | exact Or.inl rfl
      | exact Or.inr (Or.inl rfl)
      | exact Or.inr (Or.inr (Or.inl rfl))
      | exact Or.inr (Or.inr (Or.inr rfl))
      | exact (hmersenne hp).elim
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
  have hBd (p : ℕ) (hp : p ∈ P) := weight166783_bounds mode (hP p hp).1.two_le (by
    simp only [excluded, Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl | rfl | rfl | rfl)
    · exact (hn31 hp).elim
    · exact (hn41983 hp).elim
    · exact (hn53791 hp).elim
    · exact ⟨rfl, hmode_of_131071 hp⟩) (hskip p hp)
  have hstep : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({41} : Finset ℕ) → q ∣ p + 1 → c ≤ q) →
      weight166783 mode c ≠ ratio c → (1 + 1 / (c : ℚ)) * weight166783 mode p ≤ weight166783 mode c := by
    intro p hp c hc hd hl hn
    have hwp := (hBd p hp).2
    by_cases hc3 : c = 3
    · subst c
      rw [h3src p hp hd]
      norm_num [weight166783, omitWeight, weight]
    by_cases hc5 : c = 5
    · subst c
      exact (h5no p hp hd).elim
    by_cases hc7 : c = 7
    · subst c
      rw [F3 7 (by decide) (by decide) (by decide) p hp 13 h13 hd (by decide)]
      norm_num [weight166783, omitWeight, weight, b7, b13, b3301, b26407, ratio]
    by_cases hc13 : c = 13
    · subst c
      rw [F3 13 (by decide) (by decide) (by decide) p hp 3301 h3301 hd (by decide)]
      norm_num [weight166783, omitWeight, weight, b13, b3301, b26407, ratio]
    by_cases hc127 : c = 127
    · subst c
      have hEq := F3 127 (by decide) (by decide) (by decide) p hp 3301 h3301 hd (by decide)
      exact ((by decide : ¬ 127 ≤ (13 : ℕ)) (hl 13 (by decide) (by decide) (by decide) (hEq.symm ▸ (by decide : 13 ∣ 3301 + 1)))).elim
    by_cases hc163 : c = 163
    · subst c
      rw [F3 163 (by decide) (by decide) (by decide) p hp 1303 h1303 hd (by decide)]
      norm_num [weight166783, omitWeight, weight, b163Near, b1303Near, b166783, ratio]
    by_cases hc1303 : c = 1303
    · subst c
      rw [F3 1303 (by norm_num) (by decide) (by decide) p hp 166783 h166783 hd (by decide)]
      norm_num [weight166783, omitWeight, b1303Near, b166783, ratio]
    by_cases hc166783 : c = 166783
    · subst c
      exact far_step (c := 166783) (N := 12341941) (by decide)
        (supplier_bound_166783 hP E hm4 h3301 hp hd) hwp
        (by norm_num [weight166783, omitWeight, b166783, ratio])
    by_cases hc3301 : c = 3301
    · subst c
      rw [F3 3301 (by decide) (by decide) (by decide) p hp 26407 h26407 hd (by decide)]
      norm_num [weight166783, omitWeight, weight, b3301, b26407, ratio]
    by_cases hc3361 : c = 3361
    · subst c
      exact far_step (c := 3361) (N := 141108223) (by decide)
        (supplier_bound hP hzP E hm4 hm he h127 h163 hn103 hn2131 h3361 h3301 h26407 hp hd) hwp
        (by norm_num [weight166783, omitWeight, weight, b3361, ratio])
    by_cases hc8191 : c = 8191
    · subst c
      by_cases hnearSupp : mode = .mersenneWithout2096893
      · subst mode
        have h1048447 := (show 262111 ∉ P ∧ 524287 ∉ P ∧ 1048447 ∈ P ∧ 2096893 ∉ P from hmode).2.2.1
        rw [F3 8191 (by norm_num) (by decide) (by decide) p hp 1048447 h1048447 hd (by decide)]
        norm_num [weight166783, omitWeight, b8191With1048447]
      by_cases hveryFar : mode = .mersenneFar ∨ mode = .mersenneNo524287
      · have h131071 : 131071 ∈ P := by rcases hveryFar with rfl | rfl <;> exact hmersenne
        have hn1048447 : 1048447 ∉ P := by
          rcases hveryFar with rfl | rfl
          · exact (show 262111 ∉ P ∧ 671743 ∉ P ∧ 1048573 ∉ P ∧ 1048447 ∉ P from hmode).2.2.2
          · exact (show 262111 ∉ P ∧ 524287 ∉ P ∧ 1048447 ∉ P from hmode).2.2
        have hCore := core_with_131071_subset hP hzP E hm4 hm he h127 h163 hn103 hn2131
          h3361 h3301 h26407 h166783 h131071
        have hmin := (supplier_8191_bound_with_131071 hP E hm4 hCore hp hd).resolve_left
          (fun eq => hn1048447 (eq ▸ hp))
        exact far_step (c := 8191) (N := 27538141) (by decide) hmin hwp
          (by norm_num [weight166783, omitWeight, b8191VeryFar, ratio, hveryFar, hnearSupp])
      by_cases hfar : mode = .no262111 ∨ mode = .mersenne
      · have hn262111 : 262111 ∉ P := by
          rcases hfar with rfl | rfl
          · exact hmode
          · exact (show 262111 ∉ P ∧ 524287 ∉ P ∧ 671743 ∉ P from hmode).1
        have hf := (other_supplier_bounds hP hzP E hm4 hm he h127 h163 hn103 hn2131 h3361 h3301 h26407 hp).2 hd
        have hmin : 1048447 ≤ p := hf.resolve_left (fun eq => hn262111 (eq ▸ hp))
        exact far_step (c := 8191) (N := 1048447) (by decide) hmin hwp
          (by norm_num [weight166783, omitWeight, b8191Far, ratio, hfar, hveryFar, hnearSupp])
      · have h262111 := hnear (by
          rintro (heq | heq | heq | heq | heq)
          · exact hfar (Or.inl heq)
          · exact hfar (Or.inr heq)
          · exact hveryFar (Or.inl heq)
          · exact hveryFar (Or.inr heq)
          · exact hnearSupp heq)
        rw [F3 8191 (by norm_num) (by decide) (by decide) p hp 262111 h262111 hd (by decide)]
        norm_num [weight166783, omitWeight, b8191Near, b262111, b524221, ratio, hfar, hveryFar, hnearSupp]
    by_cases hc131071 : c = 131071
    · subst c
      have hcase := hmode_of_131071 hc
      have hCore := core_with_131071_subset hP hzP E hm4 hm he h127 h163 hn103 hn2131
        h3361 h3301 h26407 h166783 hc
      have hb := supplier_bound_in_131071_branch hP E hm4 hCore hp hd
      by_cases hf : mode = .mersenneWithout2096893
      · subst mode
        rcases hb with rfl | hfar
        · norm_num [weight166783, omitWeight, b131071WithBoundedSource, b4194271]
        · exact far_step (c := 131071) (N := 67108351) (by decide) hfar hwp
            (by norm_num [weight166783, omitWeight, b131071WithBoundedSource, b4194271, ratio])
      · have hcase' : mode = .mersenne ∨ mode = .mersenneFar ∨ mode = .mersenneNo524287 := by
          rcases hcase with h₁ | h₂ | h₃ | h₄
          · exact Or.inl h₁
          · exact Or.inr (Or.inl h₂)
          · exact Or.inr (Or.inr h₃)
          · exact (hf h₄).elim
        have hmin : 4194271 ≤ p := by rcases hb with rfl | hb <;> omega
        exact far_step (c := 131071) (N := 4194271) (by decide) hmin hwp
          (by norm_num [weight166783, omitWeight, b131071WithSource, ratio, hcase', hf])
    by_cases hc4194271 : c = 4194271
    · subst c
      by_cases hf : mode = .mersenneWithout2096893
      · subst mode
        exact far_step (c := 4194271) (N := 33554167) (by decide)
          (supplier_bound_4194271 (hP p hp).1 (hP p hp).2 hd) hwp
          (by norm_num [weight166783, omitWeight, b4194271, ratio])
      · exact (hn (by simp [weight166783, omitWeight, weight, excluded, hf])).elim
    by_cases hc1048447 : c = 1048447
    · subst c
      by_cases hf : mode = .mersenneWithout2096893
      · subst mode
        have hCore := core_with_131071_subset hP hzP E hm4 hm he h127 h163 hn103 hn2131
          h3361 h3301 h26407 h166783 hmersenne
        have hn2096893 : 2096893 ∉ P :=
          (show 262111 ∉ P ∧ 524287 ∉ P ∧ 1048447 ∈ P ∧ 2096893 ∉ P from hmode).2.2.2
        have hmin := (supplier_bound_1048447_with_131071 hP E hm4 hCore hp hd).resolve_left
          (fun eq => hn2096893 (eq ▸ hp))
        exact far_step (c := 1048447) (N := 3524878813) (by decide) hmin hwp
          (by norm_num [weight166783, omitWeight, b1048447Far, ratio])
      · exact (hn (by simp [weight166783, weight, hskip _ hc, hf, excluded])).elim
    by_cases hc262111 : c = 262111
    · subst c
      rcases supplier_bound_262111 hP E hm4 h3301 hp hd with rfl | hfar
      · norm_num [weight166783, omitWeight, b262111, b524221, ratio]
      · exact far_step (c := 262111) (N := 9960217) (by decide) hfar hwp
          (by norm_num [weight166783, omitWeight, b262111, b524221, ratio])
    by_cases hc524221 : c = 524221
    · subst c
      have hn11 : 11 ∉ P := fun hp11 => (by decide : ¬ 57830 ≤ (11 : ℕ)) (hcut _ hp11 (by decide))
      exact far_step (c := 524221) (N := 28307933) (by decide)
        (supplier_bound_524221 hP E hm4 hn11 hp hd) hwp (by norm_num [weight166783, omitWeight, b524221, ratio])
    by_cases hc524287 : c = 524287
    · subst c
      cases mode with
      | no262111 => exact (hn (by norm_num [weight166783, omitWeight, weight, excluded])).elim
      | no524287 => exact ((show 262111 ∈ P ∧ 524287 ∉ P from hmode).2 hc).elim
      | mersenne => exact ((show 262111 ∉ P ∧ 524287 ∉ P ∧ 671743 ∉ P from hmode).2.1 hc).elim
      | mersenneNo524287 =>
        exact ((show 262111 ∉ P ∧ 524287 ∉ P ∧ 1048447 ∉ P from hmode).2.1 hc).elim
      | mersenneWithout2096893 =>
        exact ((show 262111 ∉ P ∧ 524287 ∉ P ∧ 1048447 ∈ P ∧ 2096893 ∉ P from hmode).2.1 hc).elim
      | mersenneFar =>
        have hmin := (supplier_bound_524287 hP E hm4 hp hd).resolve_left
          (fun eq => (show 262111 ∉ P ∧ 671743 ∉ P ∧ 1048573 ∉ P ∧ 1048447 ∉ P from hmode).2.2.1 (eq ▸ hp))
        exact far_step (c := 524287) (N := 16777183) (by decide) hmin hwp
          (by norm_num [weight166783, omitWeight, b524287Far, ratio])
      | no671743 | closedNear =>
        rcases supplier_bound_524287 hP E hm4 hp hd with rfl | hfar
        · norm_num [weight166783, omitWeight, b524287, b1048573, ratio]
        · exact far_step (c := 524287) (N := 16777183) (by decide) hfar hwp
            (by norm_num [weight166783, omitWeight, b524287, b1048573, ratio])
    by_cases hc1048573 : c = 1048573
    · subst c
      cases mode with
      | no262111 | no524287 | mersenne | mersenneFar | mersenneNo524287 | mersenneWithout2096893 =>
        exact (hn (by norm_num [weight166783, omitWeight, weight, excluded])).elim
      | no671743 | closedNear =>
        exact far_step (c := 1048573) (N := 46137211) (by decide)
          (supplier_bound_1048573 hP E hm4 hp hd) hwp
          (by norm_num [weight166783, omitWeight, b1048573, ratio])
    by_cases hc671743 : c = 671743
    · subst c
      by_cases hs : mode = .closedNear ∨ mode = .mersenneNo524287 ∨ mode = .mersenneWithout2096893
      · have hn11 : 11 ∉ P := fun hp11 => (by decide : ¬ 57830 ≤ (11 : ℕ)) (hcut _ hp11 (by decide))
        exact far_step (c := 671743) (N := 57769897) (by decide)
          (supplier_bound_671743 hP E hm4 h3301 hn11 hp hd) hwp
          (by rcases hs with rfl | rfl | rfl <;> norm_num [weight166783, omitWeight, b671743, ratio])
      · exact (hn (by simp [weight166783, weight, hskip _ hc, hs, excluded])).elim
    by_cases hc26407 : c = 26407
    · subst c
      obtain ⟨q, ⟨hq, hqd, hqmin⟩, _⟩ := OMA.Erdos1052Z41Source3301.source_of_26407
        hP hzP E hm4 hm he ((by decide : 2 ∣ 32).trans hedvd) h127 h163 hn103 hn2131 h3361 h3301 h26407
      have heq := F3 26407 (hP 26407 h26407).1 (by decide) (by decide) p hp q hq hd hqd
      exact far_step (c := 26407) (N := 13520383) (by decide) (heq.symm ▸ hqmin) hwp
        (by norm_num [weight166783, omitWeight, weight, b26407, ratio])
    have hex : c ∉ excluded := by
      simp only [excluded, Finset.mem_insert, Finset.mem_singleton]
      rintro (rfl | rfl | rfl | rfl)
      · exact hn31 hc
      · exact hn41983 hc
      · exact hn53791 hc
      · exact hc131071 rfl
    exact (hn (by simp [weight166783, hskip c hc, hc131071, hc4194271, hc1048447, hc524287, hc1048573, hc671743, hc262111, hc524221,
      hc166783, hc163, hc1303, hc8191, weight, hc3, hc5, hc7, hc13, hc127, hc3361,
      hc3301, hc26407, hex])).elim
  obtain ⟨L, hLP, hLf, hmain⟩ := master_gen hP hK (by positivity) E (weight166783 mode) hBd hstep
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
  have hβ (x : ℕ) (hx : x ∈ L) : 1 ≤ weight166783 mode x ∧ weight166783 mode x ≤ ratio x := by
    obtain ⟨hl, hu⟩ := hBd x (hLP hx)
    exact ⟨by linarith [show (0 : ℚ) ≤ 1 / (x : ℚ) by positivity], hu⟩
  have hZ := leaf_bound166783 mode (T := L.filter fun x => 41 ∣ x + 1)
    (fun x hx => (hP x (hLP (Finset.mem_filter.mp hx).1)).1) hform
    (fun x hx => hβ x (Finset.mem_filter.mp hx).1)
  have hM : ∏ x ∈ L.filter (fun x => ¬ 41 ∣ x + 1), weight166783 mode x ≤ mersenneCap166783 mode := by
    refine mersenne_product_sharp (weight166783 mode) (fun x hx => (hP x (hLP (Finset.mem_filter.mp hx).1)).1) ?_
      (fun x hx => hβ x (Finset.mem_filter.mp hx).1) ?_
    · intro x hx
      obtain ⟨hxl, hxn⟩ := Finset.mem_filter.mp hx
      exact two_pow_of_no_odd_prime (fun c hc hc2 hd => hxn ((Finset.mem_singleton.mp (hLf x hxl c hc hc2 hd)) ▸ hd))
    · intro x hx
      simp only [mersenneExceptions, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases mode <;>
        norm_num [weight166783, omitWeight, weight, excluded, ratio, b131071WithSource, b131071WithBoundedSource, b4194271, b1048447Far, b8191With1048447, b7, b13, b3301, b26407, b8191Far, b8191VeryFar, b524287Far, b8191Near, b262111, b524221, b524287, b1048573, b671743]
  have hM0 : 0 ≤ mersenneCap166783 mode := by
    cases mode <;> norm_num [mersenneCap166783, mersenneExceptions, weight166783, omitWeight, weight, excluded, ratio, b131071WithSource, b131071WithBoundedSource, b4194271, b1048447Far, b8191With1048447, b7, b13, b3301, b26407, b8191Far, b8191VeryFar, b524287Far, b8191Near, b262111, b524221, b524287, b1048573,
      Finset.prod_insert, Finset.prod_singleton]
  have hZ0 : 0 ≤ leafCap166783 mode := by
    cases mode <;> norm_num [leafCap166783, leafTail, leafExceptions, weight166783, omitWeight, weight, excluded, ratio, b163Near, b1303Near, b166783, b3361, b671743,
      Finset.prod_insert, Finset.prod_singleton]
  have hX : ∏ x ∈ L, weight166783 mode x ≤ mersenneCap166783 mode * leafCap166783 mode := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 41 ∣ x + 1), mul_comm]
    exact mul_le_mul hM hZ (Finset.prod_nonneg fun x hx => zero_le_one.trans (hβ x (Finset.mem_filter.mp hx).1).1) hM0
  have hmCase : capMinExponent166783 mode ≤ m := by
    by_cases hcase : mode = .mersenneWithout2096893
    · subst mode
      have hCore := core_with_131071_subset hP hzP E hm4 hm he h127 h163 hn103 hn2131
        h3361 h3301 h26407 h166783 hmersenne
      change 26 ≤ m
      exact (by decide : 26 ≤ 61).trans (exponent_ge_61_with_131071 hP E hCore)
    · simpa [capMinExponent166783, hcase] using hm
  apply table_close hmCase ?_ (by positivity) (kk_le (by decide : 1 ≤ (41 : ℕ)) (le_refl 41) he)
    hM0 hZ0 (le_refl (leafCap166783 mode)) (cap_certificate166783 mode)
  exact hmain.trans (mul_le_mul_of_nonneg_left hX (by positivity))

theorem one_of_two_of_166783 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 41 ∉ P)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e) (hedvd : 32 ∣ e)
    (h127 : 127 ∈ P) (h163 : 163 ∈ P) (hn103 : 103 ∉ P) (hn2131 : 2131 ∉ P)
    (h3361 : 3361 ∈ P) (h3301 : 3301 ∈ P) (h26407 : 26407 ∈ P) (h166783 : 166783 ∈ P) :
    131071 ∈ P ∨ 262111 ∈ P := by
  classical
  by_contra! hn
  obtain ⟨hn131071, hn262111⟩ := hn
  exact close_166783_cases .no262111 hP hzP E hm4 hm he hedvd h127 h163 hn103 hn2131
    h3361 h3301 h26407 h166783 hn131071 hn262111

/-- When both near suppliers occur, 524287 must also occur. -/
theorem requires_524287_of_262111 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 41 ∉ P)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e) (hedvd : 32 ∣ e)
    (h127 : 127 ∈ P) (h163 : 163 ∈ P) (hn103 : 103 ∉ P) (hn2131 : 2131 ∉ P)
    (h3361 : 3361 ∈ P) (h3301 : 3301 ∈ P) (h26407 : 26407 ∈ P)
    (h166783 : 166783 ∈ P) (h262111 : 262111 ∈ P) : 524287 ∈ P := by
  by_contra hn524287
  have hn131071 := no_131071_of_small_suppliers hP hzP E hm4 hm he h127 h163 hn103 hn2131
    h3361 h3301 h26407 h166783 h262111
  exact close_166783_cases .no524287 hP hzP E hm4 hm he hedvd h127 h163 hn103 hn2131
    h3361 h3301 h26407 h166783 hn131071 ⟨h262111, hn524287⟩

/-- When 166783 and 262111 are both present, 671743 must also occur. -/
theorem requires_671743_of_262111 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 41 ∉ P)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e) (hedvd : 32 ∣ e)
    (h127 : 127 ∈ P) (h163 : 163 ∈ P) (hn103 : 103 ∉ P) (hn2131 : 2131 ∉ P)
    (h3361 : 3361 ∈ P) (h3301 : 3301 ∈ P) (h26407 : 26407 ∈ P)
    (h166783 : 166783 ∈ P) (h262111 : 262111 ∈ P) : 671743 ∈ P := by
  by_contra hn671743
  have hn131071 := no_131071_of_small_suppliers hP hzP E hm4 hm he h127 h163 hn103 hn2131
    h3361 h3301 h26407 h166783 h262111
  exact close_166783_cases .no671743 hP hzP E hm4 hm he hedvd h127 h163 hn103 hn2131
    h3361 h3301 h26407 h166783 hn131071 ⟨h262111, hn671743⟩

/-- The large 26407 branch with 166783 excludes 262111. -/
theorem excludes_262111 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 41 ∉ P)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e) (hedvd : 32 ∣ e)
    (h127 : 127 ∈ P) (h163 : 163 ∈ P) (hn103 : 103 ∉ P) (hn2131 : 2131 ∉ P)
    (h3361 : 3361 ∈ P) (h3301 : 3301 ∈ P) (h26407 : 26407 ∈ P)
    (h166783 : 166783 ∈ P) (h262111 : 262111 ∈ P) : False := by
  have hn131071 := no_131071_of_small_suppliers hP hzP E hm4 hm he h127 h163 hn103 hn2131
    h3361 h3301 h26407 h166783 h262111
  exact close_166783_cases .closedNear hP hzP E hm4 hm he hedvd h127 h163 hn103 hn2131
    h3361 h3301 h26407 h166783 hn131071 h262111

/-- In this branch with 166783, exactly one of 131071 and 262111 divides n. -/
theorem exactly_one_of_two_of_166783_of_large_h2 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 41)
    (he : n.factorization 41 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) (hn2131 : ¬ 2131 ∣ n) (hd3361 : 3361 ∣ n) (hd26407 : 26407 ∣ n)
    (hd166783 : 166783 ∣ n) :
    (131071 ∣ n ∧ ¬ 262111 ∣ n) ∨ (262111 ∣ n ∧ ¬ 131071 ∣ n) := by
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
  have h166783 := mem_of_dvd 166783 (by norm_num) (by decide) (by decide) hd166783
  have hno := no_131071_of_small_suppliers hP hzP E h4 (Nat.succ_le_of_lt ha) he32 h127 h163 hn103 hn'
    h3361 h3301 h26407 h166783
  rcases one_of_two_of_166783 hP hzP E h4 (Nat.succ_le_of_lt ha) he32 hedvd h127 h163 hn103 hn'
    h3361 h3301 h26407 h166783 with h131071 | h262111
  · exact Or.inl ⟨dvd_of_mem _ h131071, fun hd =>
      hno (mem_of_dvd 262111 (by norm_num) (by decide) (by decide) hd) h131071⟩
  · exact Or.inr ⟨dvd_of_mem _ h262111, fun hd =>
      hno h262111 (mem_of_dvd 131071 (by norm_num) (by decide) (by decide) hd)⟩

/-- In this branch, the near supplier 262111 forces 524287 to divide n. -/
theorem divisor_524287_of_262111_of_large_h2 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 41)
    (he : n.factorization 41 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) (hn2131 : ¬ 2131 ∣ n) (hd3361 : 3361 ∣ n) (hd26407 : 26407 ∣ n)
    (hd166783 : 166783 ∣ n) (hd262111 : 262111 ∣ n) : 524287 ∣ n := by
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
  have h166783 := mem_of_dvd 166783 (by norm_num) (by decide) (by decide) hd166783
  have h262111 := mem_of_dvd 262111 (by norm_num) (by decide) (by decide) hd262111
  exact dvd_of_mem _ (requires_524287_of_262111 hP hzP E h4 (Nat.succ_le_of_lt ha)
    he32 hedvd h127 h163 hn103 hn' h3361 h3301 h26407 h166783 h262111)

/-- The two mutually exclusive patterns when 166783 divides n. -/
theorem exact_patterns_of_166783_of_large_h2 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 41)
    (he : n.factorization 41 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) (hn2131 : ¬ 2131 ∣ n) (hd3361 : 3361 ∣ n)
    (hd26407 : 26407 ∣ n) (hd166783 : 166783 ∣ n) :
    (131071 ∣ n ∧ ¬ 262111 ∣ n) ∨ (262111 ∣ n ∧ 524287 ∣ n ∧ ¬ 131071 ∣ n) := by
  rcases exactly_one_of_two_of_166783_of_large_h2 h hS he h4 ha hn2131 hd3361 hd26407 hd166783
    with h131071 | ⟨h262111, hn131071⟩
  · exact Or.inl h131071
  · exact Or.inr ⟨h262111, divisor_524287_of_262111_of_large_h2 h hS he h4 ha hn2131
      hd3361 hd26407 hd166783 h262111, hn131071⟩

/-- In this branch, the near supplier 262111 forces 671743 to divide n. -/
theorem divisor_671743_of_262111_of_large_h2 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 41)
    (he : n.factorization 41 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) (hn2131 : ¬ 2131 ∣ n) (hd3361 : 3361 ∣ n) (hd26407 : 26407 ∣ n)
    (hd166783 : 166783 ∣ n) (hd262111 : 262111 ∣ n) : 671743 ∣ n := by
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
  have h166783 := mem_of_dvd 166783 (by norm_num) (by decide) (by decide) hd166783
  have h262111 := mem_of_dvd 262111 (by norm_num) (by decide) (by decide) hd262111
  exact dvd_of_mem _ (requires_671743_of_262111 hP hzP E h4 (Nat.succ_le_of_lt ha)
    he32 hedvd h127 h163 hn103 hn' h3361 h3301 h26407 h166783 h262111)

/-- Below the abundancy threshold, 262111 is excluded in this branch. -/
theorem excludes_262111_of_large_h2 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 41)
    (he : n.factorization 41 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) (hn2131 : ¬ 2131 ∣ n) (hd3361 : 3361 ∣ n) (hd26407 : 26407 ∣ n)
    (hd166783 : 166783 ∣ n) : ¬ 262111 ∣ n := by
  intro hd262111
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
  have h166783 := mem_of_dvd 166783 (by norm_num) (by decide) (by decide) hd166783
  have h262111 := mem_of_dvd 262111 (by norm_num) (by decide) (by decide) hd262111
  exact excludes_262111 hP hzP E h4 (Nat.succ_le_of_lt ha)
    he32 hedvd h127 h163 hn103 hn' h3361 h3301 h26407 h166783 h262111

#print axioms excludes_262111_of_large_h2
#print axioms divisor_671743_of_262111_of_large_h2
#print axioms source_of_1048573
#print axioms source_of_524287
#print axioms source_of_671743
#print axioms supplier_bound_524287
#print axioms exact_patterns_of_166783_of_large_h2
#print axioms supplier_bound_262111
#print axioms supplier_bound_524221
#print axioms requires_524287_of_262111
#print axioms divisor_524287_of_262111_of_large_h2
#print axioms source_of_166783
#print axioms one_of_two_of_166783
#print axioms exactly_one_of_two_of_166783_of_large_h2

#print axioms one_of_two
#print axioms one_of_two_divides_of_large_h2


/-- The branch with 131071 requires 524287 or 671743. -/
theorem requires_524287_or_671743_of_131071 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 41 ∉ P)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e) (hedvd : 32 ∣ e)
    (h127 : 127 ∈ P) (h163 : 163 ∈ P) (hn103 : 103 ∉ P) (hn2131 : 2131 ∉ P)
    (h3361 : 3361 ∈ P) (h3301 : 3301 ∈ P) (h26407 : 26407 ∈ P)
    (h166783 : 166783 ∈ P) (h131071 : 131071 ∈ P) : 524287 ∈ P ∨ 671743 ∈ P := by
  by_contra! hn
  have hn262111 : 262111 ∉ P := fun hp =>
    excludes_262111 hP hzP E hm4 hm he hedvd h127 h163 hn103 hn2131 h3361 h3301 h26407 h166783 hp
  exact close_166783_cases .mersenne hP hzP E hm4 hm he hedvd h127 h163 hn103 hn2131
    h3361 h3301 h26407 h166783 h131071 ⟨hn262111, hn.1, hn.2⟩

/-- The large z = 41 branch with 166783 forces 131071. -/
theorem divisor_131071_of_166783_of_large_h2 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 41)
    (he : n.factorization 41 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) (hn2131 : ¬ 2131 ∣ n) (hd3361 : 3361 ∣ n) (hd26407 : 26407 ∣ n)
    (hd166783 : 166783 ∣ n) : 131071 ∣ n := by
  rcases exactly_one_of_two_of_166783_of_large_h2 h hS he h4 ha hn2131 hd3361 hd26407 hd166783 with h | hpair
  · exact h.1
  · exact (excludes_262111_of_large_h2 h hS he h4 ha hn2131 hd3361 hd26407 hd166783 hpair.1).elim

#print axioms divisor_131071_of_166783_of_large_h2

/-- If 524287 and 671743 both occur, every new simple prime is at least 3692799. -/
theorem additional_prime_bound_with_524287_and_671743 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hS : coreWith131071 ⊆ P) (h524287 : 524287 ∈ P) (h671743 : 671743 ∈ P) :
    ∀ p ∈ P, p ∉ insert 524287 (insert 671743 coreWith131071) → 3692799 ≤ p := by
  have hcap : (2 : ℚ) ≤ (1 + 1 / (3692798 : ℚ)) *
      ∏ q ∈ insert 524287 (insert 671743 coreWith131071), (1 + 1 / (q : ℚ)) := by
    norm_num [coreWith131071, Finset.prod_insert, Finset.prod_singleton]
  have hsubset := Finset.insert_subset h524287 (Finset.insert_subset h671743 hS)
  exact fun p hp hout => Nat.succ_le_of_lt
    (OMA.Erdos1052Z83.lower_prod_cutoff hP (by norm_num) E hsubset hcap p hp hout)

/-- If both divisors occur, the unique simple source of 524287 is at least 16777183. -/
theorem source_of_524287_with_671743 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (he2 : 2 ∣ e) (hS : coreWith131071 ⊆ P)
    (h524287 : 524287 ∈ P) (h671743 : 671743 ∈ P) :
    ∃! p : ℕ, p ∈ P ∧ 524287 ∣ p + 1 ∧ 16777183 ≤ p := by
  have hn1048573 : 1048573 ∉ P := fun hp =>
    (by decide : ¬ 3692799 ≤ 1048573)
      (additional_prime_bound_with_524287_and_671743 hP E hS h524287 h671743 _ hp (by decide))
  obtain ⟨p, ⟨hp, hd, hc⟩, hu⟩ := source_of_524287 hP E hm4 he2 h524287
  exact ⟨p, ⟨hp, hd, hc.resolve_left (fun eq => hn1048573 (eq ▸ hp))⟩,
    fun q hq => hu q ⟨hq.1, hq.2.1, Or.inr hq.2.2⟩⟩

/-- The additional small source 4194271 sharply raises the cutoff in the branch with both divisors. -/
theorem additional_prime_bound_with_three_suppliers {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hS : coreWith131071 ⊆ P) (h524287 : 524287 ∈ P) (h671743 : 671743 ∈ P)
    (h4194271 : 4194271 ∈ P) :
    ∀ p ∈ P, p ∉ insert 4194271 (insert 524287 (insert 671743 coreWith131071)) → 30886226 ≤ p := by
  have hcap : (2 : ℚ) ≤ (1 + 1 / (30886225 : ℚ)) *
      ∏ q ∈ insert 4194271 (insert 524287 (insert 671743 coreWith131071)),
        (1 + 1 / (q : ℚ)) := by
    norm_num [coreWith131071, Finset.prod_insert, Finset.prod_singleton]
  have hsubset := Finset.insert_subset h4194271 (Finset.insert_subset h524287 (Finset.insert_subset h671743 hS))
  exact fun p hp hout => Nat.succ_le_of_lt
    (OMA.Erdos1052Z83.lower_prod_cutoff hP (by norm_num) E hsubset hcap p hp hout)

#print axioms additional_prime_bound_with_524287_and_671743
#print axioms source_of_524287_with_671743
#print axioms additional_prime_bound_with_three_suppliers


/-- Without 671743, the branch with 166783 needs one of the two small suppliers. -/
theorem requires_1048573_or_1048447_without_671743 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 41 ∉ P)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e) (hedvd : 32 ∣ e)
    (h127 : 127 ∈ P) (h163 : 163 ∈ P) (hn103 : 103 ∉ P) (hn2131 : 2131 ∉ P)
    (h3361 : 3361 ∈ P) (h3301 : 3301 ∈ P) (h26407 : 26407 ∈ P)
    (h166783 : 166783 ∈ P) (h131071 : 131071 ∈ P) (hn671743 : 671743 ∉ P) :
    1048573 ∈ P ∨ 1048447 ∈ P := by
  by_contra! hn
  have hn262111 : 262111 ∉ P := fun hp =>
    excludes_262111 hP hzP E hm4 hm he hedvd h127 h163 hn103 hn2131 h3361 h3301 h26407 h166783 hp
  exact close_166783_cases .mersenneFar hP hzP E hm4 hm he hedvd h127 h163 hn103 hn2131
    h3361 h3301 h26407 h166783 h131071 ⟨hn262111, hn671743, hn.1, hn.2⟩

/-- The two small suppliers cannot coexist with 524287 and the forced set. -/
theorem small_suppliers_are_incompatible {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hS : coreWith131071 ⊆ P) (h524287 : 524287 ∈ P)
    (h1048573 : 1048573 ∈ P) : 1048447 ∉ P := by
  intro hp
  apply OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1.lower_kill
    hP (by norm_num) E
    (Finset.insert_subset hp (Finset.insert_subset h1048573 (Finset.insert_subset h524287 hS)))
  norm_num [coreWith131071, Finset.prod_insert, Finset.prod_singleton]

#print axioms requires_1048573_or_1048447_without_671743
#print axioms small_suppliers_are_incompatible


/-- Without 671743, precisely one small supplier accompanies 524287. -/
theorem exact_small_suppliers_without_671743 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 41 ∉ P)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e) (hedvd : 32 ∣ e)
    (h127 : 127 ∈ P) (h163 : 163 ∈ P) (hn103 : 103 ∉ P) (hn2131 : 2131 ∉ P)
    (h3361 : 3361 ∈ P) (h3301 : 3301 ∈ P) (h26407 : 26407 ∈ P)
    (h166783 : 166783 ∈ P) (h131071 : 131071 ∈ P) (hn671743 : 671743 ∉ P) :
    524287 ∈ P ∧ ((1048573 ∈ P ∧ 1048447 ∉ P) ∨ (1048447 ∈ P ∧ 1048573 ∉ P)) := by
  have h524287 := (requires_524287_or_671743_of_131071 hP hzP E hm4 hm he hedvd
    h127 h163 hn103 hn2131 h3361 h3301 h26407 h166783 h131071).resolve_right hn671743
  have hS := core_with_131071_subset hP hzP E hm4 hm he h127 h163 hn103 hn2131
    h3361 h3301 h26407 h166783 h131071
  refine ⟨h524287, ?_⟩
  rcases requires_1048573_or_1048447_without_671743 hP hzP E hm4 hm he hedvd
    h127 h163 hn103 hn2131 h3361 h3301 h26407 h166783 h131071 hn671743 with hp | hp
  · exact Or.inl ⟨hp, small_suppliers_are_incompatible hP E hS h524287 hp⟩
  · exact Or.inr ⟨hp, fun hq => small_suppliers_are_incompatible hP E hS h524287 hq hp⟩

/-- The necessary divisors and exact small-supplier alternatives in the branch with 166783. -/
theorem further_patterns_of_166783_of_large_h2 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 41)
    (he : n.factorization 41 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) (hn2131 : ¬ 2131 ∣ n) (hd3361 : 3361 ∣ n) (hd26407 : 26407 ∣ n)
    (hd166783 : 166783 ∣ n) :
    (524287 ∣ n ∨ 671743 ∣ n) ∧
      (¬ 671743 ∣ n → 524287 ∣ n ∧
        ((1048573 ∣ n ∧ ¬ 1048447 ∣ n) ∨ (1048447 ∣ n ∧ ¬ 1048573 ∣ n))) := by
  have hd3301 := OMA.Erdos1052Z41TwoAlternatives.divisor_3301_of_3361_of_large_h2 h hS he h4 ha hn2131 hd3361
  have hd163 := OMA.Erdos1052Z41Further.divisor_163_of_large_h2 h hS he h4 ha
  obtain ⟨hd127, hd103⟩ := OMA.Erdos1052Z41.divisor_127_of_large_h2 h hS he h4 ha
  have hd131071 := divisor_131071_of_166783_of_large_h2 h hS he h4 ha hn2131 hd3361 hd26407 hd166783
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
  have hn103 : 103 ∉ P := fun hp => hd103 (dvd_of_mem 103 hp)
  have hn2131' : 2131 ∉ P := fun hp => hn2131 (dvd_of_mem 2131 hp)
  have h3361 := mem_of_dvd 3361 (by norm_num) (by decide) (by decide) hd3361
  have h3301 := mem_of_dvd 3301 (by norm_num) (by decide) (by decide) hd3301
  have h26407 := mem_of_dvd 26407 (by norm_num) (by decide) (by decide) hd26407
  have h166783 := mem_of_dvd 166783 (by norm_num) (by decide) (by decide) hd166783
  have h131071 := mem_of_dvd 131071 (by norm_num) (by decide) (by decide) hd131071
  have hdivs := requires_524287_or_671743_of_131071 hP hzP E h4 (Nat.succ_le_of_lt ha) he32 hedvd
    h127 h163 hn103 hn2131' h3361 h3301 h26407 h166783 h131071
  refine ⟨Or.imp (dvd_of_mem 524287) (dvd_of_mem 671743) hdivs, ?_⟩
  intro hn671743
  obtain ⟨h524287, hsup⟩ := exact_small_suppliers_without_671743 hP hzP E h4
    (Nat.succ_le_of_lt ha) he32 hedvd h127 h163 hn103 hn2131' h3361 h3301 h26407 h166783
    h131071 (fun hp => hn671743 (dvd_of_mem _ hp))
  refine ⟨dvd_of_mem _ h524287, ?_⟩
  rcases hsup with ⟨hp, hq⟩ | ⟨hp, hq⟩
  · exact Or.inl ⟨dvd_of_mem _ hp, fun hd => hq (mem_of_dvd _ (by norm_num) (by decide) (by decide) hd)⟩
  · exact Or.inr ⟨dvd_of_mem _ hp, fun hd => hq (mem_of_dvd _ (by norm_num) (by decide) (by decide) hd)⟩

/-- The large branch with 166783 requires 524287 or 671743 as an additional divisor. -/
theorem further_divisors_of_166783_of_large_h2 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 41)
    (he : n.factorization 41 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) (hn2131 : ¬ 2131 ∣ n) (hd3361 : 3361 ∣ n) (hd26407 : 26407 ∣ n)
    (hd166783 : 166783 ∣ n) : 524287 ∣ n ∨ 671743 ∣ n :=
  (further_patterns_of_166783_of_large_h2 h hS he h4 ha hn2131 hd3361 hd26407 hd166783).1

#print axioms further_divisors_of_166783_of_large_h2
#print axioms exact_small_suppliers_without_671743
#print axioms further_patterns_of_166783_of_large_h2

/-- When 524287 is absent, the branch with 166783 requires 1048447. -/
theorem requires_1048447_without_524287 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 41 ∉ P)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e) (hedvd : 32 ∣ e)
    (h127 : 127 ∈ P) (h163 : 163 ∈ P) (hn103 : 103 ∉ P) (hn2131 : 2131 ∉ P)
    (h3361 : 3361 ∈ P) (h3301 : 3301 ∈ P) (h26407 : 26407 ∈ P)
    (h166783 : 166783 ∈ P) (h131071 : 131071 ∈ P) (hn524287 : 524287 ∉ P) :
    1048447 ∈ P := by
  by_contra hn1048447
  have hn262111 : 262111 ∉ P := fun hp =>
    excludes_262111 hP hzP E hm4 hm he hedvd h127 h163 hn103 hn2131 h3361 h3301 h26407 h166783 hp
  exact close_166783_cases .mersenneNo524287 hP hzP E hm4 hm he hedvd
    h127 h163 hn103 hn2131 h3361 h3301 h26407 h166783 h131071 ⟨hn262111, hn524287, hn1048447⟩

/-- In a large unitary-perfect solution with 166783, the absence of 524287 forces 1048447. -/
theorem divisor_1048447_without_524287_of_large_h2 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 41)
    (he : n.factorization 41 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) (hn2131 : ¬ 2131 ∣ n) (hd3361 : 3361 ∣ n) (hd26407 : 26407 ∣ n)
    (hd166783 : 166783 ∣ n) (hn524287 : ¬ 524287 ∣ n) : 1048447 ∣ n := by
  have hd3301 := OMA.Erdos1052Z41TwoAlternatives.divisor_3301_of_3361_of_large_h2 h hS he h4 ha hn2131 hd3361
  have hd163 := OMA.Erdos1052Z41Further.divisor_163_of_large_h2 h hS he h4 ha
  obtain ⟨hd127, hd103⟩ := OMA.Erdos1052Z41.divisor_127_of_large_h2 h hS he h4 ha
  have hd131071 := divisor_131071_of_166783_of_large_h2 h hS he h4 ha hn2131 hd3361 hd26407 hd166783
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
  have hn103 : 103 ∉ P := fun hp => hd103 (dvd_of_mem 103 hp)
  have hn2131' : 2131 ∉ P := fun hp => hn2131 (dvd_of_mem 2131 hp)
  have h3361 := mem_of_dvd 3361 (by norm_num) (by decide) (by decide) hd3361
  have h3301 := mem_of_dvd 3301 (by norm_num) (by decide) (by decide) hd3301
  have h26407 := mem_of_dvd 26407 (by norm_num) (by decide) (by decide) hd26407
  have h166783 := mem_of_dvd 166783 (by norm_num) (by decide) (by decide) hd166783
  have h131071 := mem_of_dvd 131071 (by norm_num) (by decide) (by decide) hd131071
  exact dvd_of_mem _ (requires_1048447_without_524287 hP hzP E h4 (Nat.succ_le_of_lt ha) he32 hedvd
    h127 h163 hn103 hn2131' h3361 h3301 h26407 h166783 h131071 (fun hp => hn524287 (dvd_of_mem _ hp)))


/-- Without 524287, the large branch requires the simple supplier 2096893. -/
theorem requires_2096893_without_524287 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 41 ∉ P)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e) (hedvd : 32 ∣ e)
    (h127 : 127 ∈ P) (h163 : 163 ∈ P) (hn103 : 103 ∉ P) (hn2131 : 2131 ∉ P)
    (h3361 : 3361 ∈ P) (h3301 : 3301 ∈ P) (h26407 : 26407 ∈ P)
    (h166783 : 166783 ∈ P) (h131071 : 131071 ∈ P) (hn524287 : 524287 ∉ P) :
    2096893 ∈ P := by
  by_contra hn2096893
  have hn262111 : 262111 ∉ P := fun hp =>
    excludes_262111 hP hzP E hm4 hm he hedvd h127 h163 hn103 hn2131 h3361 h3301 h26407 h166783 hp
  have h1048447 := requires_1048447_without_524287 hP hzP E hm4 hm he hedvd
    h127 h163 hn103 hn2131 h3361 h3301 h26407 h166783 h131071 hn524287
  exact close_166783_cases .mersenneWithout2096893 hP hzP E hm4 hm he hedvd
    h127 h163 hn103 hn2131 h3361 h3301 h26407 h166783 h131071 ⟨hn262111, hn524287, h1048447, hn2096893⟩

/-- Without 524287, the forced branches require one of two additional sources. -/
theorem requires_small_source_without_524287 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 41 ∉ P)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e) (hedvd : 32 ∣ e)
    (h127 : 127 ∈ P) (h163 : 163 ∈ P) (hn103 : 103 ∉ P) (hn2131 : 2131 ∉ P)
    (h3361 : 3361 ∈ P) (h3301 : 3301 ∈ P) (h26407 : 26407 ∈ P)
    (h166783 : 166783 ∈ P) (h131071 : 131071 ∈ P) (hn524287 : 524287 ∉ P) :
    4194271 ∈ P ∨ 2096893 ∈ P := by
  exact Or.inr (requires_2096893_without_524287 hP hzP E hm4 hm he hedvd
    h127 h163 hn103 hn2131 h3361 h3301 h26407 h166783 h131071 hn524287)

/-- In the large branch without 524287, 2096893 divides n. -/
theorem divisor_2096893_without_524287_of_large_h2 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 41)
    (he : n.factorization 41 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) (hn2131 : ¬ 2131 ∣ n) (hd3361 : 3361 ∣ n) (hd26407 : 26407 ∣ n)
    (hd166783 : 166783 ∣ n) (hn524287 : ¬ 524287 ∣ n) : 2096893 ∣ n := by
  have hd3301 := OMA.Erdos1052Z41TwoAlternatives.divisor_3301_of_3361_of_large_h2 h hS he h4 ha hn2131 hd3361
  have hd163 := OMA.Erdos1052Z41Further.divisor_163_of_large_h2 h hS he h4 ha
  obtain ⟨hd127, hd103⟩ := OMA.Erdos1052Z41.divisor_127_of_large_h2 h hS he h4 ha
  have hd131071 := divisor_131071_of_166783_of_large_h2 h hS he h4 ha hn2131 hd3361 hd26407 hd166783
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
  have hn103 : 103 ∉ P := fun hp => hd103 (dvd_of_mem 103 hp)
  have hn2131' : 2131 ∉ P := fun hp => hn2131 (dvd_of_mem 2131 hp)
  have h3361 := mem_of_dvd 3361 (by norm_num) (by decide) (by decide) hd3361
  have h3301 := mem_of_dvd 3301 (by norm_num) (by decide) (by decide) hd3301
  have h26407 := mem_of_dvd 26407 (by norm_num) (by decide) (by decide) hd26407
  have h166783 := mem_of_dvd 166783 (by norm_num) (by decide) (by decide) hd166783
  have h131071 := mem_of_dvd 131071 (by norm_num) (by decide) (by decide) hd131071
  exact dvd_of_mem _ (requires_2096893_without_524287 hP hzP E h4
    (Nat.succ_le_of_lt ha) he32 hedvd h127 h163 hn103 hn2131' h3361 h3301 h26407 h166783 h131071
    (fun hp => hn524287 (dvd_of_mem _ hp)))

/-- In the large branch without 524287, either 4194271 or 2096893 divides n. -/
theorem small_source_divisors_without_524287_of_large_h2 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 41)
    (he : n.factorization 41 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) (hn2131 : ¬ 2131 ∣ n) (hd3361 : 3361 ∣ n) (hd26407 : 26407 ∣ n)
    (hd166783 : 166783 ∣ n) (hn524287 : ¬ 524287 ∣ n) : 4194271 ∣ n ∨ 2096893 ∣ n := by
  exact Or.inr (divisor_2096893_without_524287_of_large_h2 h hS he h4 ha hn2131 hd3361 hd26407
    hd166783 hn524287)


private def b2096893 : ℚ := (2096894 / 2096893) * ratio 343890451
private def b1048447With2096893 : ℚ := (1048448 / 1048447) * b2096893
private def b8191With2096893 : ℚ := (8192 / 8191) * b1048447With2096893
private def b131071Without4194271 : ℚ := (131072 / 131071) * ratio 67108351
private def b671743Without4194271 : ℚ := (671744 / 671743) * ratio 1762653631
private def b10747903 : ℚ := (10747904 / 10747903) * ratio 64487417
private def b13770751 : ℚ := (13770752 / 13770751) * ratio 165249011

private def weightWithout4194271 (p : ℕ) : ℚ :=
  if p = 8191 then b8191With2096893 else
  if p = 131071 then b131071Without4194271 else
  if p = 671743 then b671743Without4194271 else
  if p = 1048447 then b1048447With2096893 else
  if p = 2096893 then b2096893 else
  if p = 10747903 then b10747903 else
  if p = 13770751 then b13770751 else weight166783 .mersenneWithout2096893 p

private theorem weightWithout4194271_bounds {p : ℕ} (hp : 2 ≤ p)
    (hn : p ∈ excluded → p = 131071) (hskip : ¬ omitWeight .mersenneWithout2096893 p) :
    1 + 1 / (p : ℚ) ≤ weightWithout4194271 p ∧ weightWithout4194271 p ≤ ratio p := by
  rcases eq_or_ne p 8191 with rfl | h8191
  · norm_num [weightWithout4194271, ratio, b2096893, b1048447With2096893, b8191With2096893, b131071Without4194271, b671743Without4194271, b10747903, b13770751]
  rcases eq_or_ne p 131071 with rfl | h131071
  · norm_num [weightWithout4194271, ratio, b2096893, b1048447With2096893, b8191With2096893, b131071Without4194271, b671743Without4194271, b10747903, b13770751]
  rcases eq_or_ne p 671743 with rfl | h671743
  · norm_num [weightWithout4194271, ratio, b2096893, b1048447With2096893, b8191With2096893, b131071Without4194271, b671743Without4194271, b10747903, b13770751]
  rcases eq_or_ne p 1048447 with rfl | h1048447
  · norm_num [weightWithout4194271, ratio, b2096893, b1048447With2096893, b8191With2096893, b131071Without4194271, b671743Without4194271, b10747903, b13770751]
  rcases eq_or_ne p 2096893 with rfl | h2096893
  · norm_num [weightWithout4194271, ratio, b2096893, b1048447With2096893, b8191With2096893, b131071Without4194271, b671743Without4194271, b10747903, b13770751]
  rcases eq_or_ne p 10747903 with rfl | h10747903
  · norm_num [weightWithout4194271, ratio, b2096893, b1048447With2096893, b8191With2096893, b131071Without4194271, b671743Without4194271, b10747903, b13770751]
  rcases eq_or_ne p 13770751 with rfl | h13770751
  · norm_num [weightWithout4194271, ratio, b2096893, b1048447With2096893, b8191With2096893, b131071Without4194271, b671743Without4194271, b10747903, b13770751]
  simpa only [weightWithout4194271, h8191, h131071, h671743, h1048447, h2096893, h10747903, h13770751, if_false] using
    weight166783_bounds .mersenneWithout2096893 hp
      (fun he => ⟨hn he, Or.inr (Or.inr (Or.inr rfl))⟩) hskip

private def leafCapWithout4194271 : ℚ := (∏ p ∈ leafExceptions, weightWithout4194271 p) * leafTail
private def mersenneCapWithout4194271 : ℚ :=
  (∏ p ∈ mersenneExceptions, weightWithout4194271 p) * (536870912 / 536870911)

private theorem leaf_boundWithout4194271 {T : Finset ℕ} (hTp : ∀ p ∈ T, p.Prime)
    (hL : ∀ x ∈ T, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ x + 1 = 2 ^ k * 41 ^ j)
    (hβ : ∀ p ∈ T, 1 ≤ weightWithout4194271 p ∧ weightWithout4194271 p ≤ ratio p) :
    ∏ p ∈ T, weightWithout4194271 p ≤ leafCapWithout4194271 := by
  classical
  have hd : ∀ p ∈ leafExceptions, 1 ≤ weightWithout4194271 p := by
    intro p hp
    simp only [leafExceptions, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [weightWithout4194271, weight166783, omitWeight, weight, excluded, ratio, b163Near, b1303Near, b166783, b3361, b671743, b2096893, b1048447With2096893, b8191With2096893, b131071Without4194271, b671743Without4194271, b10747903, b13770751]
  have hsplit := split_product (weightWithout4194271) hβ hd
  have htail := leaf_tail_bound (R := T.filter (fun p => p ∉ leafExceptions))
    (fun p hp => hTp p (Finset.mem_filter.mp hp).1)
    (fun _ hp => (Finset.mem_filter.mp hp).2) (fun p hp => hL p (Finset.mem_filter.mp hp).1)
  exact hsplit.trans (mul_le_mul_of_nonneg_left htail
    (Finset.prod_nonneg fun p hp => zero_le_one.trans (hd p hp)))

set_option maxHeartbeats 10000000 in
/-- The sharpened balance in the large branch without 524287 forces 4194271. -/
theorem requires_4194271_without_524287 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 41 ∉ P)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e) (hedvd : 32 ∣ e)
    (h127 : 127 ∈ P) (h163 : 163 ∈ P) (hn103 : 103 ∉ P) (hn2131 : 2131 ∉ P)
    (h3361 : 3361 ∈ P) (h3301 : 3301 ∈ P) (h26407 : 26407 ∈ P)
    (h166783 : 166783 ∈ P) (h131071 : 131071 ∈ P) (hn524287 : 524287 ∉ P)
    (hbound209 : coreWith131071 ⊆ P → ∀ p ∈ P, 2096893 ∣ p + 1 → 343890451 ≤ p)
    (hbound107 : ∀ p ∈ P, 10747903 ∣ p + 1 → 64487417 ≤ p)
    (hbound137 : ∀ p ∈ P, 13770751 ∣ p + 1 → 165249011 ≤ p) :
    4194271 ∈ P := by
  by_contra hn4194271
  have hn262111 : 262111 ∉ P := fun hp =>
    excludes_262111 hP hzP E hm4 hm he hedvd h127 h163 hn103 hn2131 h3361 h3301 h26407 h166783 hp
  have h1048447 := requires_1048447_without_524287 hP hzP E hm4 hm he hedvd
    h127 h163 hn103 hn2131 h3361 h3301 h26407 h166783 h131071 hn524287
  have h2096893 := requires_2096893_without_524287 hP hzP E hm4 hm he hedvd
    h127 h163 hn103 hn2131 h3361 h3301 h26407 h166783 h131071 hn524287
  have hCore := core_with_131071_subset hP hzP E hm4 hm he h127 h163 hn103 hn2131
    h3361 h3301 h26407 h166783 h131071
  have hskip (p : ℕ) (hp : p ∈ P) : ¬ omitWeight .mersenneWithout2096893 p := by
    simpa [omitWeight] using (fun h : p = 524287 => hn524287 (h ▸ hp))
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
  have hBd (p : ℕ) (hp : p ∈ P) := weightWithout4194271_bounds (hP p hp).1.two_le (by
    simp only [excluded, Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl | rfl | rfl | rfl)
    · exact (hn31 hp).elim
    · exact (hn41983 hp).elim
    · exact (hn53791 hp).elim
    · rfl) (hskip p hp)
  have hstep : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({41} : Finset ℕ) → q ∣ p + 1 → c ≤ q) →
      weightWithout4194271 c ≠ ratio c → (1 + 1 / (c : ℚ)) * weightWithout4194271 p ≤ weightWithout4194271 c := by
    intro p hp c hc hd hl hn
    have hwp := (hBd p hp).2
    by_cases hc3 : c = 3
    · subst c
      rw [h3src p hp hd]
      norm_num [weightWithout4194271, weight166783, omitWeight, weight]
    by_cases hc5 : c = 5
    · subst c
      exact (h5no p hp hd).elim
    by_cases hc7 : c = 7
    · subst c
      rw [F3 7 (by decide) (by decide) (by decide) p hp 13 h13 hd (by decide)]
      norm_num [weightWithout4194271, weight166783, omitWeight, weight, b7, b13, b3301, b26407, ratio]
    by_cases hc13 : c = 13
    · subst c
      rw [F3 13 (by decide) (by decide) (by decide) p hp 3301 h3301 hd (by decide)]
      norm_num [weightWithout4194271, weight166783, omitWeight, weight, b13, b3301, b26407, ratio]
    by_cases hc127 : c = 127
    · subst c
      have hEq := F3 127 (by decide) (by decide) (by decide) p hp 3301 h3301 hd (by decide)
      exact ((by decide : ¬ 127 ≤ (13 : ℕ)) (hl 13 (by decide) (by decide) (by decide) (hEq.symm ▸ (by decide : 13 ∣ 3301 + 1)))).elim
    by_cases hc163 : c = 163
    · subst c
      rw [F3 163 (by decide) (by decide) (by decide) p hp 1303 h1303 hd (by decide)]
      norm_num [weightWithout4194271, weight166783, omitWeight, weight, b163Near, b1303Near, b166783, ratio]
    by_cases hc1303 : c = 1303
    · subst c
      rw [F3 1303 (by norm_num) (by decide) (by decide) p hp 166783 h166783 hd (by decide)]
      norm_num [weightWithout4194271, weight166783, omitWeight, b1303Near, b166783, ratio]
    by_cases hc166783 : c = 166783
    · subst c
      exact far_step (c := 166783) (N := 12341941) (by decide)
        (supplier_bound_166783 hP E hm4 h3301 hp hd) hwp
        (by norm_num [weightWithout4194271, weight166783, omitWeight, b166783, ratio])
    by_cases hc3301 : c = 3301
    · subst c
      rw [F3 3301 (by decide) (by decide) (by decide) p hp 26407 h26407 hd (by decide)]
      norm_num [weightWithout4194271, weight166783, omitWeight, weight, b3301, b26407, ratio]
    by_cases hc3361 : c = 3361
    · subst c
      exact far_step (c := 3361) (N := 141108223) (by decide)
        (supplier_bound hP hzP E hm4 hm he h127 h163 hn103 hn2131 h3361 h3301 h26407 hp hd) hwp
        (by norm_num [weightWithout4194271, weight166783, omitWeight, weight, b3361, ratio])
    by_cases hc8191 : c = 8191
    · subst c
      rw [F3 8191 (hP _ hc).1 (by decide) (by decide) p hp 1048447 h1048447 hd (by decide)]
      norm_num [weightWithout4194271, b8191With2096893]
    by_cases hc1048447 : c = 1048447
    · subst c
      rw [F3 1048447 (hP _ hc).1 (by decide) (by decide) p hp 2096893 h2096893 hd (by decide)]
      norm_num [weightWithout4194271, b1048447With2096893]
    by_cases hc131071 : c = 131071
    · subst c
      have hfar := (supplier_bound_in_131071_branch hP E hm4 hCore hp hd).resolve_left
        (fun heq => hn4194271 (heq ▸ hp))
      exact far_step (c := 131071) (N := 67108351) (by decide) hfar hwp
        (by norm_num [weightWithout4194271, b131071Without4194271, ratio])
    by_cases hc2096893 : c = 2096893
    · subst c
      exact far_step (c := 2096893) (N := 343890451) (by decide) (hbound209 hCore p hp hd) hwp
        (by norm_num [weightWithout4194271, b2096893, ratio])
    by_cases hc671743 : c = 671743
    · subst c
      exact far_step (c := 671743) (N := 1762653631) (by decide)
        (supplier_bound_671743_with_131071 hP E hm4 hCore hp hd) hwp
        (by norm_num [weightWithout4194271, b671743Without4194271, ratio])
    by_cases hc10747903 : c = 10747903
    · subst c
      exact far_step (c := 10747903) (N := 64487417) (by decide) (hbound107 p hp hd) hwp
        (by norm_num [weightWithout4194271, b10747903, ratio])
    by_cases hc13770751 : c = 13770751
    · subst c
      exact far_step (c := 13770751) (N := 165249011) (by decide) (hbound137 p hp hd) hwp
        (by norm_num [weightWithout4194271, b13770751, ratio])
    by_cases hc262111 : c = 262111
    · subst c
      exact (hn262111 hc).elim
    by_cases hc524287 : c = 524287
    · subst c
      exact (hn524287 hc).elim
    by_cases hc4194271 : c = 4194271
    · subst c
      exact (hn4194271 hc).elim
    by_cases hc524221 : c = 524221
    · subst c
      have hn11 : 11 ∉ P := fun hp11 => (by decide : ¬ 57830 ≤ (11 : ℕ)) (hcut _ hp11 (by decide))
      exact far_step (c := 524221) (N := 28307933) (by decide)
        (supplier_bound_524221 hP E hm4 hn11 hp hd) hwp
        (by norm_num [weightWithout4194271, weight166783, omitWeight, b524221, ratio])
    by_cases hc26407 : c = 26407
    · subst c
      obtain ⟨q, ⟨hq, hqd, hqmin⟩, _⟩ := OMA.Erdos1052Z41Source3301.source_of_26407
        hP hzP E hm4 hm he ((by decide : 2 ∣ 32).trans hedvd) h127 h163 hn103 hn2131 h3361 h3301 h26407
      have heq := F3 26407 (hP 26407 h26407).1 (by decide) (by decide) p hp q hq hd hqd
      exact far_step (c := 26407) (N := 13520383) (by decide) (heq.symm ▸ hqmin) hwp
        (by norm_num [weightWithout4194271, weight166783, omitWeight, weight, b26407, ratio])
    have hex : c ∉ excluded := by
      simp only [excluded, Finset.mem_insert, Finset.mem_singleton]
      rintro (rfl | rfl | rfl | rfl)
      · exact hn31 hc
      · exact hn41983 hc
      · exact hn53791 hc
      · exact hc131071 rfl
    exact (hn (by simp [weightWithout4194271, weight166783, hskip c hc, hc131071, hc4194271,
      hc1048447, hc524287, hc671743, hc262111, hc524221, hc2096893, hc10747903, hc13770751,
      hc166783, hc163, hc1303, hc8191, weight, hc3, hc5, hc7, hc13, hc127, hc3361,
      hc3301, hc26407, hex])).elim
  obtain ⟨L, hLP, hLf, hmain⟩ := master_gen hP hK (by positivity) E (weightWithout4194271) hBd hstep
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
  have hβ (x : ℕ) (hx : x ∈ L) : 1 ≤ weightWithout4194271 x ∧ weightWithout4194271 x ≤ ratio x := by
    obtain ⟨hl, hu⟩ := hBd x (hLP hx)
    exact ⟨by linarith [show (0 : ℚ) ≤ 1 / (x : ℚ) by positivity], hu⟩
  have hZ := leaf_boundWithout4194271 (T := L.filter fun x => 41 ∣ x + 1)
    (fun x hx => (hP x (hLP (Finset.mem_filter.mp hx).1)).1) hform
    (fun x hx => hβ x (Finset.mem_filter.mp hx).1)
  have hM : ∏ x ∈ L.filter (fun x => ¬ 41 ∣ x + 1), weightWithout4194271 x ≤ mersenneCapWithout4194271 := by
    refine mersenne_product_sharp (weightWithout4194271) (fun x hx => (hP x (hLP (Finset.mem_filter.mp hx).1)).1) ?_
      (fun x hx => hβ x (Finset.mem_filter.mp hx).1) ?_
    · intro x hx
      obtain ⟨hxl, hxn⟩ := Finset.mem_filter.mp hx
      exact two_pow_of_no_odd_prime (fun c hc hc2 hd => hxn ((Finset.mem_singleton.mp (hLf x hxl c hc hc2 hd)) ▸ hd))
    · intro x hx
      simp only [mersenneExceptions, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        norm_num [weightWithout4194271, weight166783, omitWeight, weight, excluded, ratio, b131071WithSource, b131071WithBoundedSource, b4194271, b1048447Far, b8191With1048447, b7, b13, b3301, b26407, b8191Far, b8191VeryFar, b524287Far, b8191Near, b262111, b524221, b524287, b1048573, b671743, b2096893, b1048447With2096893, b8191With2096893, b131071Without4194271, b671743Without4194271, b10747903, b13770751]
  have hM0 : 0 ≤ mersenneCapWithout4194271 := by
     norm_num [mersenneCapWithout4194271, mersenneExceptions, weightWithout4194271, weight166783, omitWeight, weight, excluded, ratio, b131071WithSource, b131071WithBoundedSource, b4194271, b1048447Far, b8191With1048447, b7, b13, b3301, b26407, b8191Far, b8191VeryFar, b524287Far, b8191Near, b262111, b524221, b524287, b1048573, b2096893, b1048447With2096893, b8191With2096893, b131071Without4194271, b671743Without4194271, b10747903, b13770751,
      Finset.prod_insert, Finset.prod_singleton]
  have hZ0 : 0 ≤ leafCapWithout4194271 := by
     norm_num [leafCapWithout4194271, leafTail, leafExceptions, weightWithout4194271, weight166783, omitWeight, weight, excluded, ratio, b163Near, b1303Near, b166783, b3361, b671743, b2096893, b1048447With2096893, b8191With2096893, b131071Without4194271, b671743Without4194271, b10747903, b13770751,
      Finset.prod_insert, Finset.prod_singleton]
  have hX : ∏ x ∈ L, weightWithout4194271 x ≤ mersenneCapWithout4194271 * leafCapWithout4194271 := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 41 ∣ x + 1), mul_comm]
    exact mul_le_mul hM hZ (Finset.prod_nonneg fun x hx => zero_le_one.trans (hβ x (Finset.mem_filter.mp hx).1).1) hM0
  have hm26 : 26 ≤ m :=
    (by decide : 26 ≤ 61).trans (exponent_ge_61_with_131071 hP E hCore)
  apply table_close hm26 ?_ (by positivity) (kk_le (by decide : 1 ≤ (41 : ℕ)) (le_refl 41) he)
    hM0 hZ0 (le_refl leafCapWithout4194271) ?_
  · exact hmain.trans (mul_le_mul_of_nonneg_left hX (by positivity))
  · norm_num [mersenneCapWithout4194271, leafCapWithout4194271, leafTail, mersenneExceptions, leafExceptions, weightWithout4194271, weight166783, omitWeight, weight, excluded, Finset.prod_insert, Finset.prod_singleton, ratio, b7, b13, b3301, b26407, b163Near, b1303Near, b166783, b3361, b2096893, b1048447With2096893, b8191With2096893, b131071Without4194271, b671743Without4194271, b10747903, b13770751]



private def deepB13520383 : ℚ := (13520384 / 13520383) * ratio 108163063
private def deepB166783 : ℚ := (166784 / 166783) * ratio 1121115325
private def deepB33554167 : ℚ := (33554168 / 33554167) * ratio 1073733343
private def deepB343890451 : ℚ := (343890452 / 343890451) * ratio 44017977727
private def deepB26407 : ℚ := (26408 / 26407) * deepB13520383
private def deepB3301 : ℚ := (3302 / 3301) * deepB26407
private def deepB13 : ℚ := (14 / 13) * deepB3301
private def deepB7 : ℚ := (8 / 7) * deepB13
private def deepB1303 : ℚ := (1304 / 1303) * deepB166783
private def deepB163 : ℚ := (164 / 163) * deepB1303
private def deepB4194271 : ℚ := (4194272 / 4194271) * deepB33554167
private def deepB131071 : ℚ := (131072 / 131071) * deepB4194271
private def deepB2096893 : ℚ := (2096894 / 2096893) * deepB343890451
private def deepB1048447 : ℚ := (1048448 / 1048447) * deepB2096893
private def deepB8191 : ℚ := (8192 / 8191) * deepB1048447

private def deepWeight (p : ℕ) : ℚ :=
  if p = 13520383 then deepB13520383 else
  if p = 166783 then deepB166783 else
  if p = 33554167 then deepB33554167 else
  if p = 343890451 then deepB343890451 else
  if p = 26407 then deepB26407 else
  if p = 3301 then deepB3301 else
  if p = 13 then deepB13 else
  if p = 7 then deepB7 else
  if p = 1303 then deepB1303 else
  if p = 163 then deepB163 else
  if p = 4194271 then deepB4194271 else
  if p = 131071 then deepB131071 else
  if p = 2096893 then deepB2096893 else
  if p = 1048447 then deepB1048447 else
  if p = 8191 then deepB8191 else
    weightWithout4194271 p

private theorem deepWeight_bounds {p : ℕ} (hp : 2 ≤ p)
    (hn : p ∈ excluded → p = 131071) (hskip : ¬ omitWeight .mersenneWithout2096893 p) :
    1 + 1 / (p : ℚ) ≤ deepWeight p ∧ deepWeight p ≤ ratio p := by
  rcases eq_or_ne p 13520383 with rfl | h13520383
  · norm_num [deepWeight, weightWithout4194271, weight166783, omitWeight, weight, excluded, ratio, deepB13520383, deepB166783, deepB33554167, deepB343890451, deepB26407, deepB3301, deepB13, deepB7, deepB1303, deepB163, deepB4194271, deepB131071, deepB2096893, deepB1048447, deepB8191]
  rcases eq_or_ne p 166783 with rfl | h166783
  · norm_num [deepWeight, weightWithout4194271, weight166783, omitWeight, weight, excluded, ratio, deepB13520383, deepB166783, deepB33554167, deepB343890451, deepB26407, deepB3301, deepB13, deepB7, deepB1303, deepB163, deepB4194271, deepB131071, deepB2096893, deepB1048447, deepB8191]
  rcases eq_or_ne p 33554167 with rfl | h33554167
  · norm_num [deepWeight, weightWithout4194271, weight166783, omitWeight, weight, excluded, ratio, deepB13520383, deepB166783, deepB33554167, deepB343890451, deepB26407, deepB3301, deepB13, deepB7, deepB1303, deepB163, deepB4194271, deepB131071, deepB2096893, deepB1048447, deepB8191]
  rcases eq_or_ne p 343890451 with rfl | h343890451
  · norm_num [deepWeight, weightWithout4194271, weight166783, omitWeight, weight, excluded, ratio, deepB13520383, deepB166783, deepB33554167, deepB343890451, deepB26407, deepB3301, deepB13, deepB7, deepB1303, deepB163, deepB4194271, deepB131071, deepB2096893, deepB1048447, deepB8191]
  rcases eq_or_ne p 26407 with rfl | h26407
  · norm_num [deepWeight, weightWithout4194271, weight166783, omitWeight, weight, excluded, ratio, deepB13520383, deepB166783, deepB33554167, deepB343890451, deepB26407, deepB3301, deepB13, deepB7, deepB1303, deepB163, deepB4194271, deepB131071, deepB2096893, deepB1048447, deepB8191]
  rcases eq_or_ne p 3301 with rfl | h3301
  · norm_num [deepWeight, weightWithout4194271, weight166783, omitWeight, weight, excluded, ratio, deepB13520383, deepB166783, deepB33554167, deepB343890451, deepB26407, deepB3301, deepB13, deepB7, deepB1303, deepB163, deepB4194271, deepB131071, deepB2096893, deepB1048447, deepB8191]
  rcases eq_or_ne p 13 with rfl | h13
  · norm_num [deepWeight, weightWithout4194271, weight166783, omitWeight, weight, excluded, ratio, deepB13520383, deepB166783, deepB33554167, deepB343890451, deepB26407, deepB3301, deepB13, deepB7, deepB1303, deepB163, deepB4194271, deepB131071, deepB2096893, deepB1048447, deepB8191]
  rcases eq_or_ne p 7 with rfl | h7
  · norm_num [deepWeight, weightWithout4194271, weight166783, omitWeight, weight, excluded, ratio, deepB13520383, deepB166783, deepB33554167, deepB343890451, deepB26407, deepB3301, deepB13, deepB7, deepB1303, deepB163, deepB4194271, deepB131071, deepB2096893, deepB1048447, deepB8191]
  rcases eq_or_ne p 1303 with rfl | h1303
  · norm_num [deepWeight, weightWithout4194271, weight166783, omitWeight, weight, excluded, ratio, deepB13520383, deepB166783, deepB33554167, deepB343890451, deepB26407, deepB3301, deepB13, deepB7, deepB1303, deepB163, deepB4194271, deepB131071, deepB2096893, deepB1048447, deepB8191]
  rcases eq_or_ne p 163 with rfl | h163
  · norm_num [deepWeight, weightWithout4194271, weight166783, omitWeight, weight, excluded, ratio, deepB13520383, deepB166783, deepB33554167, deepB343890451, deepB26407, deepB3301, deepB13, deepB7, deepB1303, deepB163, deepB4194271, deepB131071, deepB2096893, deepB1048447, deepB8191]
  rcases eq_or_ne p 4194271 with rfl | h4194271
  · norm_num [deepWeight, weightWithout4194271, weight166783, omitWeight, weight, excluded, ratio, deepB13520383, deepB166783, deepB33554167, deepB343890451, deepB26407, deepB3301, deepB13, deepB7, deepB1303, deepB163, deepB4194271, deepB131071, deepB2096893, deepB1048447, deepB8191]
  rcases eq_or_ne p 131071 with rfl | h131071
  · norm_num [deepWeight, weightWithout4194271, weight166783, omitWeight, weight, excluded, ratio, deepB13520383, deepB166783, deepB33554167, deepB343890451, deepB26407, deepB3301, deepB13, deepB7, deepB1303, deepB163, deepB4194271, deepB131071, deepB2096893, deepB1048447, deepB8191]
  rcases eq_or_ne p 2096893 with rfl | h2096893
  · norm_num [deepWeight, weightWithout4194271, weight166783, omitWeight, weight, excluded, ratio, deepB13520383, deepB166783, deepB33554167, deepB343890451, deepB26407, deepB3301, deepB13, deepB7, deepB1303, deepB163, deepB4194271, deepB131071, deepB2096893, deepB1048447, deepB8191]
  rcases eq_or_ne p 1048447 with rfl | h1048447
  · norm_num [deepWeight, weightWithout4194271, weight166783, omitWeight, weight, excluded, ratio, deepB13520383, deepB166783, deepB33554167, deepB343890451, deepB26407, deepB3301, deepB13, deepB7, deepB1303, deepB163, deepB4194271, deepB131071, deepB2096893, deepB1048447, deepB8191]
  rcases eq_or_ne p 8191 with rfl | h8191
  · norm_num [deepWeight, weightWithout4194271, weight166783, omitWeight, weight, excluded, ratio, deepB13520383, deepB166783, deepB33554167, deepB343890451, deepB26407, deepB3301, deepB13, deepB7, deepB1303, deepB163, deepB4194271, deepB131071, deepB2096893, deepB1048447, deepB8191]
  simpa only [deepWeight, h13520383, h166783, h33554167, h343890451, h26407, h3301, h13, h7, h1303, h163, h4194271, h131071, h2096893, h1048447, h8191, if_false] using
    weightWithout4194271_bounds hp hn hskip

private def deepLeafCap : ℚ := (∏ p ∈ leafExceptions, deepWeight p) * leafTail
private def deepMersenneCap : ℚ :=
  (∏ p ∈ mersenneExceptions, deepWeight p) * (536870912 / 536870911)

private theorem deep_leaf_bound {T : Finset ℕ} (hTp : ∀ p ∈ T, p.Prime)
    (hL : ∀ x ∈ T, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ x + 1 = 2 ^ k * 41 ^ j)
    (hβ : ∀ p ∈ T, 1 ≤ deepWeight p ∧ deepWeight p ≤ ratio p) :
    ∏ p ∈ T, deepWeight p ≤ deepLeafCap := by
  classical
  have hd : ∀ p ∈ leafExceptions, 1 ≤ deepWeight p := by
    intro p hp
    simp only [leafExceptions, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [deepWeight, weightWithout4194271, weight166783, omitWeight, weight, excluded, ratio, deepB13520383, deepB166783, deepB33554167, deepB343890451, deepB26407, deepB3301, deepB13, deepB7, deepB1303, deepB163, deepB4194271, deepB131071, deepB2096893, deepB1048447, deepB8191, weight166783, omitWeight, weight, excluded, ratio, b163Near, b1303Near, b166783, b3361, b671743, b2096893, b1048447With2096893, b8191With2096893, b131071Without4194271, b671743Without4194271, b10747903, b13770751]
  have hsplit := split_product (deepWeight) hβ hd
  have htail := leaf_tail_bound (R := T.filter (fun p => p ∉ leafExceptions))
    (fun p hp => hTp p (Finset.mem_filter.mp hp).1)
    (fun _ hp => (Finset.mem_filter.mp hp).2) (fun p hp => hL p (Finset.mem_filter.mp hp).1)
  exact hsplit.trans (mul_le_mul_of_nonneg_left htail
    (Finset.prod_nonneg fun p hp => zero_le_one.trans (hd p hp)))

set_option maxHeartbeats 10000000 in
/-- The deeper supplier bounds give a contradiction throughout the large branch without 524287. -/
theorem impossible_without_524287_of_deep_bounds {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 41 ∉ P)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e) (hedvd : 32 ∣ e)
    (h127 : 127 ∈ P) (h163 : 163 ∈ P) (hn103 : 103 ∉ P) (hn2131 : 2131 ∉ P)
    (h3361 : 3361 ∈ P) (h3301 : 3301 ∈ P) (h26407 : 26407 ∈ P)
    (h166783 : 166783 ∈ P) (h131071 : 131071 ∈ P) (h4194271 : 4194271 ∈ P)
    (hn524287 : 524287 ∉ P)
    (hGap209 : coreWith131071 ⊆ P → ∀ p ∈ P, 2096893 ∣ p + 1 → p = 343890451 ∨ 7049754265 ≤ p)
    (hGap419 : coreWith131071 ⊆ P → ∀ p ∈ P, 4194271 ∣ p + 1 → p = 33554167 ∨ 11005767103 ≤ p)
    (hGap264 : coreWith131071 ⊆ P → ∀ p ∈ P, 26407 ∣ p + 1 → p = 13520383 ∨ 69291967 ≤ p)
    (hBound166 : coreWith131071 ⊆ P → ∀ p ∈ P, 166783 ∣ p + 1 → 1121115325 ≤ p)
    (hBound335 : coreWith131071 ⊆ P → ∀ p ∈ P, 33554167 ∣ p + 1 → 1073733343 ≤ p)
    (hBound343 : coreWith131071 ⊆ P → ∀ p ∈ P, 343890451 ∣ p + 1 → 44017977727 ≤ p)
    (hBound135 : ∀ p ∈ P, 13520383 ∣ p + 1 → 108163063 ≤ p)
    (hbound107 : ∀ p ∈ P, 10747903 ∣ p + 1 → 64487417 ≤ p)
    (hbound137 : ∀ p ∈ P, 13770751 ∣ p + 1 → 165249011 ≤ p) : False := by
  have hn262111 : 262111 ∉ P := fun hp =>
    excludes_262111 hP hzP E hm4 hm he hedvd h127 h163 hn103 hn2131 h3361 h3301 h26407 h166783 hp
  have h1048447 := requires_1048447_without_524287 hP hzP E hm4 hm he hedvd
    h127 h163 hn103 hn2131 h3361 h3301 h26407 h166783 h131071 hn524287
  have h2096893 := requires_2096893_without_524287 hP hzP E hm4 hm he hedvd
    h127 h163 hn103 hn2131 h3361 h3301 h26407 h166783 h131071 hn524287
  have hCore := core_with_131071_subset hP hzP E hm4 hm he h127 h163 hn103 hn2131
    h3361 h3301 h26407 h166783 h131071
  have hskip (p : ℕ) (hp : p ∈ P) : ¬ omitWeight .mersenneWithout2096893 p := by
    simpa [omitWeight] using (fun h : p = 524287 => hn524287 (h ▸ hp))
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
  have hBd (p : ℕ) (hp : p ∈ P) := deepWeight_bounds (hP p hp).1.two_le (by
    simp only [excluded, Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl | rfl | rfl | rfl)
    · exact (hn31 hp).elim
    · exact (hn41983 hp).elim
    · exact (hn53791 hp).elim
    · rfl) (hskip p hp)
  have hstep : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({41} : Finset ℕ) → q ∣ p + 1 → c ≤ q) →
      deepWeight c ≠ ratio c → (1 + 1 / (c : ℚ)) * deepWeight p ≤ deepWeight c := by
    intro p hp c hc hd hl hn
    have hwp := (hBd p hp).2
    by_cases hc3 : c = 3
    · subst c
      rw [h3src p hp hd]
      norm_num [deepWeight, weightWithout4194271, weight166783, omitWeight, weight, excluded, ratio, deepB13520383, deepB166783, deepB33554167, deepB343890451, deepB26407, deepB3301, deepB13, deepB7, deepB1303, deepB163, deepB4194271, deepB131071, deepB2096893, deepB1048447, deepB8191, weight166783, omitWeight, weight]
    by_cases hc5 : c = 5
    · subst c
      exact (h5no p hp hd).elim
    by_cases hc7 : c = 7
    · subst c
      rw [F3 7 (by decide) (by decide) (by decide) p hp 13 h13 hd (by decide)]
      norm_num [deepWeight, weightWithout4194271, weight166783, omitWeight, weight, excluded, ratio, deepB13520383, deepB166783, deepB33554167, deepB343890451, deepB26407, deepB3301, deepB13, deepB7, deepB1303, deepB163, deepB4194271, deepB131071, deepB2096893, deepB1048447, deepB8191]
    by_cases hc13 : c = 13
    · subst c
      rw [F3 13 (by decide) (by decide) (by decide) p hp 3301 h3301 hd (by decide)]
      norm_num [deepWeight, weightWithout4194271, weight166783, omitWeight, weight, excluded, ratio, deepB13520383, deepB166783, deepB33554167, deepB343890451, deepB26407, deepB3301, deepB13, deepB7, deepB1303, deepB163, deepB4194271, deepB131071, deepB2096893, deepB1048447, deepB8191]
    by_cases hc127 : c = 127
    · subst c
      have hEq := F3 127 (by decide) (by decide) (by decide) p hp 3301 h3301 hd (by decide)
      exact ((by decide : ¬ 127 ≤ (13 : ℕ)) (hl 13 (by decide) (by decide) (by decide) (hEq.symm ▸ (by decide : 13 ∣ 3301 + 1)))).elim
    by_cases hc163 : c = 163
    · subst c
      rw [F3 163 (by decide) (by decide) (by decide) p hp 1303 h1303 hd (by decide)]
      norm_num [deepWeight, weightWithout4194271, weight166783, omitWeight, weight, excluded, ratio, deepB13520383, deepB166783, deepB33554167, deepB343890451, deepB26407, deepB3301, deepB13, deepB7, deepB1303, deepB163, deepB4194271, deepB131071, deepB2096893, deepB1048447, deepB8191]
    by_cases hc1303 : c = 1303
    · subst c
      rw [F3 1303 (by norm_num) (by decide) (by decide) p hp 166783 h166783 hd (by decide)]
      norm_num [deepWeight, weightWithout4194271, weight166783, omitWeight, weight, excluded, ratio, deepB13520383, deepB166783, deepB33554167, deepB343890451, deepB26407, deepB3301, deepB13, deepB7, deepB1303, deepB163, deepB4194271, deepB131071, deepB2096893, deepB1048447, deepB8191]
    by_cases hc166783 : c = 166783
    · subst c
      exact far_step (c := 166783) (N := 1121115325) (by decide) (hBound166 hCore p hp hd) hwp
        (by norm_num [deepWeight, weightWithout4194271, weight166783, omitWeight, weight, excluded, ratio, deepB13520383, deepB166783, deepB33554167, deepB343890451, deepB26407, deepB3301, deepB13, deepB7, deepB1303, deepB163, deepB4194271, deepB131071, deepB2096893, deepB1048447, deepB8191])
    by_cases hc3301 : c = 3301
    · subst c
      rw [F3 3301 (by decide) (by decide) (by decide) p hp 26407 h26407 hd (by decide)]
      norm_num [deepWeight, weightWithout4194271, weight166783, omitWeight, weight, excluded, ratio, deepB13520383, deepB166783, deepB33554167, deepB343890451, deepB26407, deepB3301, deepB13, deepB7, deepB1303, deepB163, deepB4194271, deepB131071, deepB2096893, deepB1048447, deepB8191]
    by_cases hc3361 : c = 3361
    · subst c
      exact far_step (c := 3361) (N := 141108223) (by decide)
        (supplier_bound hP hzP E hm4 hm he h127 h163 hn103 hn2131 h3361 h3301 h26407 hp hd) hwp
        (by norm_num [deepWeight, weightWithout4194271, weight166783, omitWeight, weight, excluded, ratio, deepB13520383, deepB166783, deepB33554167, deepB343890451, deepB26407, deepB3301, deepB13, deepB7, deepB1303, deepB163, deepB4194271, deepB131071, deepB2096893, deepB1048447, deepB8191, weight166783, omitWeight, weight, b3361, ratio])
    by_cases hc8191 : c = 8191
    · subst c
      rw [F3 8191 (hP _ hc).1 (by decide) (by decide) p hp 1048447 h1048447 hd (by decide)]
      norm_num [deepWeight, weightWithout4194271, weight166783, omitWeight, weight, excluded, ratio, deepB13520383, deepB166783, deepB33554167, deepB343890451, deepB26407, deepB3301, deepB13, deepB7, deepB1303, deepB163, deepB4194271, deepB131071, deepB2096893, deepB1048447, deepB8191]
    by_cases hc1048447 : c = 1048447
    · subst c
      rw [F3 1048447 (hP _ hc).1 (by decide) (by decide) p hp 2096893 h2096893 hd (by decide)]
      norm_num [deepWeight, weightWithout4194271, weight166783, omitWeight, weight, excluded, ratio, deepB13520383, deepB166783, deepB33554167, deepB343890451, deepB26407, deepB3301, deepB13, deepB7, deepB1303, deepB163, deepB4194271, deepB131071, deepB2096893, deepB1048447, deepB8191]
    by_cases hc131071 : c = 131071
    · subst c
      rw [F3 131071 (hP _ hc).1 (by decide) (by decide) p hp 4194271 h4194271 hd (by decide)]
      norm_num [deepWeight, weightWithout4194271, weight166783, omitWeight, weight, excluded, ratio, deepB13520383, deepB166783, deepB33554167, deepB343890451, deepB26407, deepB3301, deepB13, deepB7, deepB1303, deepB163, deepB4194271, deepB131071, deepB2096893, deepB1048447, deepB8191]
    by_cases hc2096893 : c = 2096893
    · subst c
      rcases hGap209 hCore p hp hd with rfl | hfar
      · norm_num [deepWeight, weightWithout4194271, weight166783, omitWeight, weight, excluded, ratio, deepB13520383, deepB166783, deepB33554167, deepB343890451, deepB26407, deepB3301, deepB13, deepB7, deepB1303, deepB163, deepB4194271, deepB131071, deepB2096893, deepB1048447, deepB8191]
      · exact far_step (c := 2096893) (N := 7049754265) (by decide) hfar hwp
          (by norm_num [deepWeight, weightWithout4194271, weight166783, omitWeight, weight, excluded, ratio, deepB13520383, deepB166783, deepB33554167, deepB343890451, deepB26407, deepB3301, deepB13, deepB7, deepB1303, deepB163, deepB4194271, deepB131071, deepB2096893, deepB1048447, deepB8191])
    by_cases hc671743 : c = 671743
    · subst c
      exact far_step (c := 671743) (N := 1762653631) (by decide)
        (supplier_bound_671743_with_131071 hP E hm4 hCore hp hd) hwp
        (by norm_num [deepWeight, weightWithout4194271, weight166783, omitWeight, weight, excluded, ratio, deepB13520383, deepB166783, deepB33554167, deepB343890451, deepB26407, deepB3301, deepB13, deepB7, deepB1303, deepB163, deepB4194271, deepB131071, deepB2096893, deepB1048447, deepB8191, b671743Without4194271, ratio])
    by_cases hc10747903 : c = 10747903
    · subst c
      exact far_step (c := 10747903) (N := 64487417) (by decide) (hbound107 p hp hd) hwp
        (by norm_num [deepWeight, weightWithout4194271, weight166783, omitWeight, weight, excluded, ratio, deepB13520383, deepB166783, deepB33554167, deepB343890451, deepB26407, deepB3301, deepB13, deepB7, deepB1303, deepB163, deepB4194271, deepB131071, deepB2096893, deepB1048447, deepB8191, b10747903, ratio])
    by_cases hc13770751 : c = 13770751
    · subst c
      exact far_step (c := 13770751) (N := 165249011) (by decide) (hbound137 p hp hd) hwp
        (by norm_num [deepWeight, weightWithout4194271, weight166783, omitWeight, weight, excluded, ratio, deepB13520383, deepB166783, deepB33554167, deepB343890451, deepB26407, deepB3301, deepB13, deepB7, deepB1303, deepB163, deepB4194271, deepB131071, deepB2096893, deepB1048447, deepB8191, b13770751, ratio])
    by_cases hc262111 : c = 262111
    · subst c
      exact (hn262111 hc).elim
    by_cases hc524287 : c = 524287
    · subst c
      exact (hn524287 hc).elim
    by_cases hc4194271 : c = 4194271
    · subst c
      rcases hGap419 hCore p hp hd with rfl | hfar
      · norm_num [deepWeight, weightWithout4194271, weight166783, omitWeight, weight, excluded, ratio, deepB13520383, deepB166783, deepB33554167, deepB343890451, deepB26407, deepB3301, deepB13, deepB7, deepB1303, deepB163, deepB4194271, deepB131071, deepB2096893, deepB1048447, deepB8191]
      · exact far_step (c := 4194271) (N := 11005767103) (by decide) hfar hwp
          (by norm_num [deepWeight, weightWithout4194271, weight166783, omitWeight, weight, excluded, ratio, deepB13520383, deepB166783, deepB33554167, deepB343890451, deepB26407, deepB3301, deepB13, deepB7, deepB1303, deepB163, deepB4194271, deepB131071, deepB2096893, deepB1048447, deepB8191])
    by_cases hc524221 : c = 524221
    · subst c
      have hn11 : 11 ∉ P := fun hp11 => (by decide : ¬ 57830 ≤ (11 : ℕ)) (hcut _ hp11 (by decide))
      exact far_step (c := 524221) (N := 28307933) (by decide)
        (supplier_bound_524221 hP E hm4 hn11 hp hd) hwp
        (by norm_num [deepWeight, weightWithout4194271, weight166783, omitWeight, weight, excluded, ratio, deepB13520383, deepB166783, deepB33554167, deepB343890451, deepB26407, deepB3301, deepB13, deepB7, deepB1303, deepB163, deepB4194271, deepB131071, deepB2096893, deepB1048447, deepB8191, weight166783, omitWeight, b524221, ratio])
    by_cases hc26407 : c = 26407
    · subst c
      rcases hGap264 hCore p hp hd with rfl | hfar
      · norm_num [deepWeight, weightWithout4194271, weight166783, omitWeight, weight, excluded, ratio, deepB13520383, deepB166783, deepB33554167, deepB343890451, deepB26407, deepB3301, deepB13, deepB7, deepB1303, deepB163, deepB4194271, deepB131071, deepB2096893, deepB1048447, deepB8191]
      · exact far_step (c := 26407) (N := 69291967) (by decide) hfar hwp
          (by norm_num [deepWeight, weightWithout4194271, weight166783, omitWeight, weight, excluded, ratio, deepB13520383, deepB166783, deepB33554167, deepB343890451, deepB26407, deepB3301, deepB13, deepB7, deepB1303, deepB163, deepB4194271, deepB131071, deepB2096893, deepB1048447, deepB8191])
    by_cases hc13520383 : c = 13520383
    · subst c
      exact far_step (c := 13520383) (N := 108163063) (by decide) (hBound135 p hp hd) hwp
        (by norm_num [deepWeight, weightWithout4194271, weight166783, omitWeight, weight, excluded, ratio, deepB13520383, deepB166783, deepB33554167, deepB343890451, deepB26407, deepB3301, deepB13, deepB7, deepB1303, deepB163, deepB4194271, deepB131071, deepB2096893, deepB1048447, deepB8191])
    by_cases hc33554167 : c = 33554167
    · subst c
      exact far_step (c := 33554167) (N := 1073733343) (by decide) (hBound335 hCore p hp hd) hwp
        (by norm_num [deepWeight, weightWithout4194271, weight166783, omitWeight, weight, excluded, ratio, deepB13520383, deepB166783, deepB33554167, deepB343890451, deepB26407, deepB3301, deepB13, deepB7, deepB1303, deepB163, deepB4194271, deepB131071, deepB2096893, deepB1048447, deepB8191])
    by_cases hc343890451 : c = 343890451
    · subst c
      exact far_step (c := 343890451) (N := 44017977727) (by decide) (hBound343 hCore p hp hd) hwp
        (by norm_num [deepWeight, weightWithout4194271, weight166783, omitWeight, weight, excluded, ratio, deepB13520383, deepB166783, deepB33554167, deepB343890451, deepB26407, deepB3301, deepB13, deepB7, deepB1303, deepB163, deepB4194271, deepB131071, deepB2096893, deepB1048447, deepB8191])
    have hex : c ∉ excluded := by
      simp only [excluded, Finset.mem_insert, Finset.mem_singleton]
      rintro (rfl | rfl | rfl | rfl)
      · exact hn31 hc
      · exact hn41983 hc
      · exact hn53791 hc
      · exact hc131071 rfl
    exact (hn (by simp [deepWeight, weightWithout4194271, weight166783, hskip c hc, hc131071, hc4194271,
      hc1048447, hc524287, hc671743, hc262111, hc524221, hc2096893, hc10747903, hc13770751,
      hc166783, hc163, hc1303, hc8191, weight, hc3, hc5, hc7, hc13, hc127, hc3361,
      hc3301, hc26407, hc13520383, hc33554167, hc343890451, hex])).elim
  obtain ⟨L, hLP, hLf, hmain⟩ := master_gen hP hK (by positivity) E (deepWeight) hBd hstep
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
  have hβ (x : ℕ) (hx : x ∈ L) : 1 ≤ deepWeight x ∧ deepWeight x ≤ ratio x := by
    obtain ⟨hl, hu⟩ := hBd x (hLP hx)
    exact ⟨by linarith [show (0 : ℚ) ≤ 1 / (x : ℚ) by positivity], hu⟩
  have hZ := deep_leaf_bound (T := L.filter fun x => 41 ∣ x + 1)
    (fun x hx => (hP x (hLP (Finset.mem_filter.mp hx).1)).1) hform
    (fun x hx => hβ x (Finset.mem_filter.mp hx).1)
  have hM : ∏ x ∈ L.filter (fun x => ¬ 41 ∣ x + 1), deepWeight x ≤ deepMersenneCap := by
    refine mersenne_product_sharp (deepWeight) (fun x hx => (hP x (hLP (Finset.mem_filter.mp hx).1)).1) ?_
      (fun x hx => hβ x (Finset.mem_filter.mp hx).1) ?_
    · intro x hx
      obtain ⟨hxl, hxn⟩ := Finset.mem_filter.mp hx
      exact two_pow_of_no_odd_prime (fun c hc hc2 hd => hxn ((Finset.mem_singleton.mp (hLf x hxl c hc hc2 hd)) ▸ hd))
    · intro x hx
      simp only [mersenneExceptions, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        norm_num [deepWeight, weightWithout4194271, weight166783, omitWeight, weight, excluded, ratio, deepB13520383, deepB166783, deepB33554167, deepB343890451, deepB26407, deepB3301, deepB13, deepB7, deepB1303, deepB163, deepB4194271, deepB131071, deepB2096893, deepB1048447, deepB8191, weight166783, omitWeight, weight, excluded, ratio, b131071WithSource, b131071WithBoundedSource, b4194271, b1048447Far, b8191With1048447, b7, b13, b3301, b26407, b8191Far, b8191VeryFar, b524287Far, b8191Near, b262111, b524221, b524287, b1048573, b671743, b2096893, b1048447With2096893, b8191With2096893, b131071Without4194271, b671743Without4194271, b10747903, b13770751]
  have hM0 : 0 ≤ deepMersenneCap := by
     norm_num [deepWeight, weightWithout4194271, weight166783, omitWeight, weight, excluded, ratio, deepB13520383, deepB166783, deepB33554167, deepB343890451, deepB26407, deepB3301, deepB13, deepB7, deepB1303, deepB163, deepB4194271, deepB131071, deepB2096893, deepB1048447, deepB8191, deepMersenneCap, mersenneExceptions, deepWeight, weight166783, omitWeight, weight, excluded, ratio, b131071WithSource, b131071WithBoundedSource, b4194271, b1048447Far, b8191With1048447, b7, b13, b3301, b26407, b8191Far, b8191VeryFar, b524287Far, b8191Near, b262111, b524221, b524287, b1048573, b2096893, b1048447With2096893, b8191With2096893, b131071Without4194271, b671743Without4194271, b10747903, b13770751,
      Finset.prod_insert, Finset.prod_singleton]
  have hZ0 : 0 ≤ deepLeafCap := by
     norm_num [deepWeight, weightWithout4194271, weight166783, omitWeight, weight, excluded, ratio, deepB13520383, deepB166783, deepB33554167, deepB343890451, deepB26407, deepB3301, deepB13, deepB7, deepB1303, deepB163, deepB4194271, deepB131071, deepB2096893, deepB1048447, deepB8191, deepLeafCap, leafTail, leafExceptions, deepWeight, weight166783, omitWeight, weight, excluded, ratio, b163Near, b1303Near, b166783, b3361, b671743, b2096893, b1048447With2096893, b8191With2096893, b131071Without4194271, b671743Without4194271, b10747903, b13770751,
      Finset.prod_insert, Finset.prod_singleton]
  have hX : ∏ x ∈ L, deepWeight x ≤ deepMersenneCap * deepLeafCap := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 41 ∣ x + 1), mul_comm]
    exact mul_le_mul hM hZ (Finset.prod_nonneg fun x hx => zero_le_one.trans (hβ x (Finset.mem_filter.mp hx).1).1) hM0
  have hm61 : 61 ≤ m := exponent_ge_61_with_131071 hP E hCore
  apply table_close hm61 ?_ (by positivity) (kk_le (by decide : 1 ≤ (41 : ℕ)) (le_refl 41) he)
    hM0 hZ0 (le_refl deepLeafCap) ?_
  · exact hmain.trans (mul_le_mul_of_nonneg_left hX (by positivity))
  · norm_num [deepMersenneCap, deepLeafCap, leafTail, mersenneExceptions, leafExceptions, deepWeight, weightWithout4194271, weight166783, omitWeight, weight, excluded, ratio, deepB13520383, deepB166783, deepB33554167, deepB343890451, deepB26407, deepB3301, deepB13, deepB7, deepB1303, deepB163, deepB4194271, deepB131071, deepB2096893, deepB1048447, deepB8191,
      b3361, b671743Without4194271, b10747903, b13770751, b524221, Finset.prod_insert, Finset.prod_singleton]


private def nearWeight (p : ℕ) : ℚ :=
  if p = 31 then 1 else
  if p = 41983 then 1 else
  if p = 53791 then 1 else
  if p = 671743 then 1 else
  if p = 3 then 8 / 5 else
  if p = 5 then 6 / 5 else
  if p = 7 then deepB7 else
  if p = 13 then deepB13 else
  if p = 127 then 128 / 127 else
  if p = 163 then deepB163 else
  if p = 1303 then deepB1303 else
  if p = 3301 then deepB3301 else
  if p = 3361 then b3361 else
  if p = 8191 then b8191VeryFar else
  if p = 26407 then deepB26407 else
  if p = 131071 then b131071Without4194271 else
  if p = 166783 then deepB166783 else
  if p = 524287 then b524287 else
  if p = 1048573 then b1048573 else
  if p = 13520383 then deepB13520383 else
  ratio p

private theorem nearWeight_bounds {p : ℕ} (hp : 2 ≤ p)
    (h31 : p ≠ 31) (hA : p ≠ 41983) (hB : p ≠ 53791) (hC : p ≠ 671743) :
    1 + 1 / (p : ℚ) ≤ nearWeight p ∧ nearWeight p ≤ ratio p := by
  rcases eq_or_ne p 3 with rfl | h3
  · norm_num [b1048573, b131071Without4194271, b3361, b524287, b8191VeryFar, deepB13, deepB1303, deepB13520383, deepB163, deepB166783, deepB26407, deepB3301, deepB7, nearWeight, ratio]
  rcases eq_or_ne p 5 with rfl | h5
  · norm_num [b1048573, b131071Without4194271, b3361, b524287, b8191VeryFar, deepB13, deepB1303, deepB13520383, deepB163, deepB166783, deepB26407, deepB3301, deepB7, nearWeight, ratio]
  rcases eq_or_ne p 7 with rfl | h7
  · norm_num [b1048573, b131071Without4194271, b3361, b524287, b8191VeryFar, deepB13, deepB1303, deepB13520383, deepB163, deepB166783, deepB26407, deepB3301, deepB7, nearWeight, ratio]
  rcases eq_or_ne p 13 with rfl | h13
  · norm_num [b1048573, b131071Without4194271, b3361, b524287, b8191VeryFar, deepB13, deepB1303, deepB13520383, deepB163, deepB166783, deepB26407, deepB3301, deepB7, nearWeight, ratio]
  rcases eq_or_ne p 127 with rfl | h127
  · norm_num [b1048573, b131071Without4194271, b3361, b524287, b8191VeryFar, deepB13, deepB1303, deepB13520383, deepB163, deepB166783, deepB26407, deepB3301, deepB7, nearWeight, ratio]
  rcases eq_or_ne p 163 with rfl | h163
  · norm_num [b1048573, b131071Without4194271, b3361, b524287, b8191VeryFar, deepB13, deepB1303, deepB13520383, deepB163, deepB166783, deepB26407, deepB3301, deepB7, nearWeight, ratio]
  rcases eq_or_ne p 1303 with rfl | h1303
  · norm_num [b1048573, b131071Without4194271, b3361, b524287, b8191VeryFar, deepB13, deepB1303, deepB13520383, deepB163, deepB166783, deepB26407, deepB3301, deepB7, nearWeight, ratio]
  rcases eq_or_ne p 3301 with rfl | h3301
  · norm_num [b1048573, b131071Without4194271, b3361, b524287, b8191VeryFar, deepB13, deepB1303, deepB13520383, deepB163, deepB166783, deepB26407, deepB3301, deepB7, nearWeight, ratio]
  rcases eq_or_ne p 3361 with rfl | h3361
  · norm_num [b1048573, b131071Without4194271, b3361, b524287, b8191VeryFar, deepB13, deepB1303, deepB13520383, deepB163, deepB166783, deepB26407, deepB3301, deepB7, nearWeight, ratio]
  rcases eq_or_ne p 8191 with rfl | h8191
  · norm_num [b1048573, b131071Without4194271, b3361, b524287, b8191VeryFar, deepB13, deepB1303, deepB13520383, deepB163, deepB166783, deepB26407, deepB3301, deepB7, nearWeight, ratio]
  rcases eq_or_ne p 26407 with rfl | h26407
  · norm_num [b1048573, b131071Without4194271, b3361, b524287, b8191VeryFar, deepB13, deepB1303, deepB13520383, deepB163, deepB166783, deepB26407, deepB3301, deepB7, nearWeight, ratio]
  rcases eq_or_ne p 131071 with rfl | h131071
  · norm_num [b1048573, b131071Without4194271, b3361, b524287, b8191VeryFar, deepB13, deepB1303, deepB13520383, deepB163, deepB166783, deepB26407, deepB3301, deepB7, nearWeight, ratio]
  rcases eq_or_ne p 166783 with rfl | h166783
  · norm_num [b1048573, b131071Without4194271, b3361, b524287, b8191VeryFar, deepB13, deepB1303, deepB13520383, deepB163, deepB166783, deepB26407, deepB3301, deepB7, nearWeight, ratio]
  rcases eq_or_ne p 524287 with rfl | h524287
  · norm_num [b1048573, b131071Without4194271, b3361, b524287, b8191VeryFar, deepB13, deepB1303, deepB13520383, deepB163, deepB166783, deepB26407, deepB3301, deepB7, nearWeight, ratio]
  rcases eq_or_ne p 1048573 with rfl | h1048573
  · norm_num [b1048573, b131071Without4194271, b3361, b524287, b8191VeryFar, deepB13, deepB1303, deepB13520383, deepB163, deepB166783, deepB26407, deepB3301, deepB7, nearWeight, ratio]
  rcases eq_or_ne p 13520383 with rfl | h13520383
  · norm_num [b1048573, b131071Without4194271, b3361, b524287, b8191VeryFar, deepB13, deepB1303, deepB13520383, deepB163, deepB166783, deepB26407, deepB3301, deepB7, nearWeight, ratio]
  simp only [nearWeight, h31, hA, hB, hC, h3, h5, h7, h13, h127, h163, h1303, h3301, h3361, h8191, h26407, h131071, h166783, h524287, h1048573, h13520383, if_false]
  exact ⟨one_add_le_B hp, le_rfl⟩

private def nearLeafCap : ℚ := (∏ p ∈ leafExceptions, nearWeight p) * leafTail
private def nearMersenneCap : ℚ :=
  (∏ p ∈ mersenneExceptions, nearWeight p) * (536870912 / 536870911)

private theorem near_leaf_bound {T : Finset ℕ} (hTp : ∀ p ∈ T, p.Prime)
    (hL : ∀ x ∈ T, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ x + 1 = 2 ^ k * 41 ^ j)
    (hβ : ∀ p ∈ T, 1 ≤ nearWeight p ∧ nearWeight p ≤ ratio p) :
    ∏ p ∈ T, nearWeight p ≤ nearLeafCap := by
  classical
  have hd : ∀ p ∈ leafExceptions, 1 ≤ nearWeight p := by
    intro p hp
    simp only [leafExceptions, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [b1048573, b131071Without4194271, b3361, b524287, b8191VeryFar, deepB13, deepB1303, deepB13520383, deepB163, deepB166783, deepB26407, deepB3301, deepB7, nearWeight, ratio]
  have hsplit := split_product nearWeight hβ hd
  have htail := leaf_tail_bound (R := T.filter (fun p => p ∉ leafExceptions))
    (fun p hp => hTp p (Finset.mem_filter.mp hp).1)
    (fun _ hp => (Finset.mem_filter.mp hp).2) (fun p hp => hL p (Finset.mem_filter.mp hp).1)
  exact hsplit.trans (mul_le_mul_of_nonneg_left htail
    (Finset.prod_nonneg fun p hp => zero_le_one.trans (hd p hp)))

set_option maxHeartbeats 8000000 in
/-- The branch containing 1048573 also contains 4194271. -/
theorem requires_4194271_with_1048573 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 41 ∉ P)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h163 : 163 ∈ P) (hn103 : 103 ∉ P) (hn2131 : 2131 ∉ P)
    (h3361 : 3361 ∈ P) (h3301 : 3301 ∈ P) (h26407 : 26407 ∈ P)
    (h166783 : 166783 ∈ P) (h131071 : 131071 ∈ P) (h524287 : 524287 ∈ P)
    (h1048573 : 1048573 ∈ P)
    (hGap264 : coreWith131071 ⊆ P → ∀ p ∈ P, 26407 ∣ p + 1 → p = 13520383 ∨ 69291967 ≤ p)
    (hBound166 : coreWith131071 ⊆ P → ∀ p ∈ P, 166783 ∣ p + 1 → 1121115325 ≤ p)
    (hBound135 : ∀ p ∈ P, 13520383 ∣ p + 1 → 108163063 ≤ p) :
    4194271 ∈ P := by
  by_contra hn4194271
  have hCore := core_with_131071_subset hP hzP E hm4 hm he h127 h163 hn103 hn2131
    h3361 h3301 h26407 h166783 h131071
  have hn671743 : 671743 ∉ P := fun hp =>
    (by decide : ¬ 3692799 ≤ (1048573 : ℕ))
      (additional_prime_bound_with_524287_and_671743 hP E hCore h524287 hp
        1048573 h1048573 (by decide))
  have hn1048447 := small_suppliers_are_incompatible hP E hCore h524287 h1048573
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
  have hBd (p : ℕ) (hp : p ∈ P) :=
    nearWeight_bounds (hP p hp).1.two_le
      (fun hp31 => hn31 (hp31 ▸ hp)) (fun hp41983 => hn41983 (hp41983 ▸ hp))
      (fun hp53791 => hn53791 (hp53791 ▸ hp)) (fun hp671743 => hn671743 (hp671743 ▸ hp))
  have hstep : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({41} : Finset ℕ) → q ∣ p + 1 → c ≤ q) →
      nearWeight c ≠ ratio c → (1 + 1 / (c : ℚ)) * nearWeight p ≤ nearWeight c := by
    intro p hp c hc hd hl hn
    have hwp := (hBd p hp).2
    by_cases hc3 : c = 3
    · subst c
      rw [h3src p hp hd]
      norm_num [b1048573, b131071Without4194271, b3361, b524287, b8191VeryFar, deepB13, deepB1303, deepB13520383, deepB163, deepB166783, deepB26407, deepB3301, deepB7, nearWeight, ratio]
    by_cases hc5 : c = 5
    · subst c
      exact (h5no p hp hd).elim
    by_cases hc7 : c = 7
    · subst c
      rw [F3 7 (hP _ hc).1 (by decide) (by decide) p hp 13 h13 hd (by decide)]
      norm_num [b1048573, b131071Without4194271, b3361, b524287, b8191VeryFar, deepB13, deepB1303, deepB13520383, deepB163, deepB166783, deepB26407, deepB3301, deepB7, nearWeight, ratio]
    by_cases hc13 : c = 13
    · subst c
      rw [F3 13 (hP _ hc).1 (by decide) (by decide) p hp 3301 h3301 hd (by decide)]
      norm_num [b1048573, b131071Without4194271, b3361, b524287, b8191VeryFar, deepB13, deepB1303, deepB13520383, deepB163, deepB166783, deepB26407, deepB3301, deepB7, nearWeight, ratio]
    by_cases hc163 : c = 163
    · subst c
      rw [F3 163 (hP _ hc).1 (by decide) (by decide) p hp 1303 h1303 hd (by decide)]
      norm_num [b1048573, b131071Without4194271, b3361, b524287, b8191VeryFar, deepB13, deepB1303, deepB13520383, deepB163, deepB166783, deepB26407, deepB3301, deepB7, nearWeight, ratio]
    by_cases hc1303 : c = 1303
    · subst c
      rw [F3 1303 (hP _ hc).1 (by decide) (by decide) p hp 166783 h166783 hd (by decide)]
      norm_num [b1048573, b131071Without4194271, b3361, b524287, b8191VeryFar, deepB13, deepB1303, deepB13520383, deepB163, deepB166783, deepB26407, deepB3301, deepB7, nearWeight, ratio]
    by_cases hc3301 : c = 3301
    · subst c
      rw [F3 3301 (hP _ hc).1 (by decide) (by decide) p hp 26407 h26407 hd (by decide)]
      norm_num [b1048573, b131071Without4194271, b3361, b524287, b8191VeryFar, deepB13, deepB1303, deepB13520383, deepB163, deepB166783, deepB26407, deepB3301, deepB7, nearWeight, ratio]
    by_cases hc524287 : c = 524287
    · subst c
      rw [F3 524287 (hP _ hc).1 (by decide) (by decide) p hp 1048573 h1048573 hd (by decide)]
      norm_num [b1048573, b131071Without4194271, b3361, b524287, b8191VeryFar, deepB13, deepB1303, deepB13520383, deepB163, deepB166783, deepB26407, deepB3301, deepB7, nearWeight, ratio]
    by_cases hc127 : c = 127
    · subst c
      have hEq := F3 127 (by decide) (by decide) (by decide) p hp 3301 h3301 hd (by decide)
      exact ((by decide : ¬ 127 ≤ (13 : ℕ)) (hl 13 (by decide) (by decide) (by decide)
        (hEq.symm ▸ (by decide : 13 ∣ 3301 + 1)))).elim
    by_cases hc3361 : c = 3361
    · subst c
      exact far_step (c := 3361) (N := 141108223) (by decide) (supplier_bound hP hzP E hm4 hm he h127 h163 hn103 hn2131 h3361 h3301 h26407 hp hd) hwp
        (by norm_num [b1048573, b131071Without4194271, b3361, b524287, b8191VeryFar, deepB13, deepB1303, deepB13520383, deepB163, deepB166783, deepB26407, deepB3301, deepB7, nearWeight, ratio])
    by_cases hc8191 : c = 8191
    · subst c
      exact far_step (c := 8191) (N := 27538141) (by decide) ((supplier_8191_bound_with_131071 hP E hm4 hCore hp hd).resolve_left (fun h => hn1048447 (h ▸ hp))) hwp
        (by norm_num [b1048573, b131071Without4194271, b3361, b524287, b8191VeryFar, deepB13, deepB1303, deepB13520383, deepB163, deepB166783, deepB26407, deepB3301, deepB7, nearWeight, ratio])
    by_cases hc131071 : c = 131071
    · subst c
      exact far_step (c := 131071) (N := 67108351) (by decide) ((supplier_bound_in_131071_branch hP E hm4 hCore hp hd).resolve_left (fun h => hn4194271 (h ▸ hp))) hwp
        (by norm_num [b1048573, b131071Without4194271, b3361, b524287, b8191VeryFar, deepB13, deepB1303, deepB13520383, deepB163, deepB166783, deepB26407, deepB3301, deepB7, nearWeight, ratio])
    by_cases hc166783 : c = 166783
    · subst c
      exact far_step (c := 166783) (N := 1121115325) (by decide) (hBound166 hCore p hp hd) hwp
        (by norm_num [b1048573, b131071Without4194271, b3361, b524287, b8191VeryFar, deepB13, deepB1303, deepB13520383, deepB163, deepB166783, deepB26407, deepB3301, deepB7, nearWeight, ratio])
    by_cases hc1048573 : c = 1048573
    · subst c
      exact far_step (c := 1048573) (N := 46137211) (by decide) (supplier_bound_1048573 hP E hm4 hp hd) hwp
        (by norm_num [b1048573, b131071Without4194271, b3361, b524287, b8191VeryFar, deepB13, deepB1303, deepB13520383, deepB163, deepB166783, deepB26407, deepB3301, deepB7, nearWeight, ratio])
    by_cases hc13520383 : c = 13520383
    · subst c
      exact far_step (c := 13520383) (N := 108163063) (by decide) (hBound135 p hp hd) hwp
        (by norm_num [b1048573, b131071Without4194271, b3361, b524287, b8191VeryFar, deepB13, deepB1303, deepB13520383, deepB163, deepB166783, deepB26407, deepB3301, deepB7, nearWeight, ratio])
    by_cases hc26407 : c = 26407
    · subst c
      rcases hGap264 hCore p hp hd with rfl | hfar
      · norm_num [b1048573, b131071Without4194271, b3361, b524287, b8191VeryFar, deepB13, deepB1303, deepB13520383, deepB163, deepB166783, deepB26407, deepB3301, deepB7, nearWeight, ratio]
      · exact far_step (c := 26407) (N := 69291967) (by decide) hfar hwp
          (by norm_num [b1048573, b131071Without4194271, b3361, b524287, b8191VeryFar, deepB13, deepB1303, deepB13520383, deepB163, deepB166783, deepB26407, deepB3301, deepB7, nearWeight, ratio])
    have hc31 : c ≠ 31 := fun h => hn31 (h ▸ hc)
    have hc41983 : c ≠ 41983 := fun h => hn41983 (h ▸ hc)
    have hc53791 : c ≠ 53791 := fun h => hn53791 (h ▸ hc)
    have hc671743 : c ≠ 671743 := fun h => hn671743 (h ▸ hc)
    exact (hn (by simp only [nearWeight, hc31, hc41983, hc53791, hc671743, hc3, hc5, hc7, hc13, hc127, hc163, hc1303, hc3301, hc3361, hc8191, hc26407, hc131071, hc166783, hc524287, hc1048573, hc13520383, if_false])).elim
  obtain ⟨L, hLP, hLf, hmain⟩ := master_gen hP hK (by positivity) E (nearWeight) hBd hstep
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
  have hβ (x : ℕ) (hx : x ∈ L) : 1 ≤ nearWeight x ∧ nearWeight x ≤ ratio x := by
    obtain ⟨hl, hu⟩ := hBd x (hLP hx)
    exact ⟨by linarith [show (0 : ℚ) ≤ 1 / (x : ℚ) by positivity], hu⟩
  have hZ := near_leaf_bound (T := L.filter fun x => 41 ∣ x + 1)
    (fun x hx => (hP x (hLP (Finset.mem_filter.mp hx).1)).1) hform
    (fun x hx => hβ x (Finset.mem_filter.mp hx).1)
  have hM : ∏ x ∈ L.filter (fun x => ¬ 41 ∣ x + 1), nearWeight x ≤ nearMersenneCap := by
    refine mersenne_product_sharp (nearWeight) (fun x hx => (hP x (hLP (Finset.mem_filter.mp hx).1)).1) ?_
      (fun x hx => hβ x (Finset.mem_filter.mp hx).1) ?_
    · intro x hx
      obtain ⟨hxl, hxn⟩ := Finset.mem_filter.mp hx
      exact two_pow_of_no_odd_prime (fun c hc hc2 hd => hxn ((Finset.mem_singleton.mp (hLf x hxl c hc hc2 hd)) ▸ hd))
    · intro x hx
      simp only [mersenneExceptions, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        norm_num [nearMersenneCap, nearLeafCap, leafTail, mersenneExceptions, leafExceptions, b1048573, b131071Without4194271, b3361, b524287, b8191VeryFar, deepB13, deepB1303, deepB13520383, deepB163, deepB166783, deepB26407, deepB3301, deepB7, nearWeight, ratio, Finset.prod_insert, Finset.prod_singleton]
  have hM0 : 0 ≤ nearMersenneCap := by
     norm_num [nearMersenneCap, nearLeafCap, leafTail, mersenneExceptions, leafExceptions, b1048573, b131071Without4194271, b3361, b524287, b8191VeryFar, deepB13, deepB1303, deepB13520383, deepB163, deepB166783, deepB26407, deepB3301, deepB7, nearWeight, ratio, Finset.prod_insert, Finset.prod_singleton]
  have hZ0 : 0 ≤ nearLeafCap := by
     norm_num [nearMersenneCap, nearLeafCap, leafTail, mersenneExceptions, leafExceptions, b1048573, b131071Without4194271, b3361, b524287, b8191VeryFar, deepB13, deepB1303, deepB13520383, deepB163, deepB166783, deepB26407, deepB3301, deepB7, nearWeight, ratio, Finset.prod_insert, Finset.prod_singleton]
  have hX : ∏ x ∈ L, nearWeight x ≤ nearMersenneCap * nearLeafCap := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 41 ∣ x + 1), mul_comm]
    exact mul_le_mul hM hZ (Finset.prod_nonneg fun x hx => zero_le_one.trans (hβ x (Finset.mem_filter.mp hx).1).1) hM0
  have hm61 : 61 ≤ m := exponent_ge_61_with_131071 hP E hCore
  apply table_close hm61 ?_ (by positivity) (kk_le (by decide : 1 ≤ (41 : ℕ)) (le_refl 41) he)
    hM0 hZ0 (le_refl nearLeafCap) ?_
  · exact hmain.trans (mul_le_mul_of_nonneg_left hX (by positivity))
  · norm_num [nearMersenneCap, nearLeafCap, leafTail, mersenneExceptions, leafExceptions, b1048573, b131071Without4194271, b3361, b524287, b8191VeryFar, deepB13, deepB1303, deepB13520383, deepB163, deepB166783, deepB26407, deepB3301, deepB7, nearWeight, ratio, Finset.prod_insert, Finset.prod_singleton]

end OMA.Erdos1052Z41With26407
