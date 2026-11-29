import Erdos1052H2Z41After4194271
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z41With26407

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts master_gen one_add_le_B two_pow_of_no_odd_prime two_pow_mul_pow_of_odd_primes_eq
    B_nonneg fiber_bound zleaf_bound kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1
  (setup5 kill_7_13_31 far_step table_close kk_le)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.Erdos1052Z23BothExtensions (mersenne_product_sharp mersenneExceptions)


open private ratio split_product leafExceptions leafTail leaf_tail_bound core_with_131071_subset deepB7 deepB13 deepB163 deepB1303 deepB3301 b3361 b8191VeryFar deepB26407 b131071Without4194271 b131071WithBoundedSource b4194271 deepB166783 b524287 b1048573 deepB13520383
  from Erdos1052H2Z41With26407Cap
private def nearWeight (has4194271 : Bool) (p : ℕ) : ℚ :=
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
  if p = 131071 then
    (if has4194271 then b131071WithBoundedSource else b131071Without4194271) else
  if p = 4194271 then b4194271 else
  if p = 10747903 then (if has4194271 then 1 else ratio p) else
  if p = 13770751 then (if has4194271 then 1 else ratio p) else
  if p = 166783 then deepB166783 else
  if p = 524287 then b524287 else
  if p = 1048573 then b1048573 else
  if p = 13520383 then deepB13520383 else
  ratio p

private theorem nearWeight_bounds (has4194271 : Bool) {p : ℕ} (hp : 2 ≤ p)
    (h31 : p ≠ 31) (hA : p ≠ 41983) (hB : p ≠ 53791) (hC : p ≠ 671743)
    (h107 : has4194271 = true → p ≠ 10747903)
    (h137 : has4194271 = true → p ≠ 13770751) :
    1 + 1 / (p : ℚ) ≤ nearWeight has4194271 p ∧ nearWeight has4194271 p ≤ ratio p := by
  rcases eq_or_ne p 3 with rfl | h3
  · norm_num [b4194271, b131071WithBoundedSource, b1048573, b131071Without4194271, b3361, b524287, b8191VeryFar, deepB13, deepB1303, deepB13520383, deepB163, deepB166783, deepB26407, deepB3301, deepB7, nearWeight, ratio]
  rcases eq_or_ne p 5 with rfl | h5
  · norm_num [b4194271, b131071WithBoundedSource, b1048573, b131071Without4194271, b3361, b524287, b8191VeryFar, deepB13, deepB1303, deepB13520383, deepB163, deepB166783, deepB26407, deepB3301, deepB7, nearWeight, ratio]
  rcases eq_or_ne p 7 with rfl | h7
  · norm_num [b4194271, b131071WithBoundedSource, b1048573, b131071Without4194271, b3361, b524287, b8191VeryFar, deepB13, deepB1303, deepB13520383, deepB163, deepB166783, deepB26407, deepB3301, deepB7, nearWeight, ratio]
  rcases eq_or_ne p 13 with rfl | h13
  · norm_num [b4194271, b131071WithBoundedSource, b1048573, b131071Without4194271, b3361, b524287, b8191VeryFar, deepB13, deepB1303, deepB13520383, deepB163, deepB166783, deepB26407, deepB3301, deepB7, nearWeight, ratio]
  rcases eq_or_ne p 127 with rfl | h127
  · norm_num [b4194271, b131071WithBoundedSource, b1048573, b131071Without4194271, b3361, b524287, b8191VeryFar, deepB13, deepB1303, deepB13520383, deepB163, deepB166783, deepB26407, deepB3301, deepB7, nearWeight, ratio]
  rcases eq_or_ne p 163 with rfl | h163
  · norm_num [b4194271, b131071WithBoundedSource, b1048573, b131071Without4194271, b3361, b524287, b8191VeryFar, deepB13, deepB1303, deepB13520383, deepB163, deepB166783, deepB26407, deepB3301, deepB7, nearWeight, ratio]
  rcases eq_or_ne p 1303 with rfl | h1303
  · norm_num [b4194271, b131071WithBoundedSource, b1048573, b131071Without4194271, b3361, b524287, b8191VeryFar, deepB13, deepB1303, deepB13520383, deepB163, deepB166783, deepB26407, deepB3301, deepB7, nearWeight, ratio]
  rcases eq_or_ne p 3301 with rfl | h3301
  · norm_num [b4194271, b131071WithBoundedSource, b1048573, b131071Without4194271, b3361, b524287, b8191VeryFar, deepB13, deepB1303, deepB13520383, deepB163, deepB166783, deepB26407, deepB3301, deepB7, nearWeight, ratio]
  rcases eq_or_ne p 3361 with rfl | h3361
  · norm_num [b4194271, b131071WithBoundedSource, b1048573, b131071Without4194271, b3361, b524287, b8191VeryFar, deepB13, deepB1303, deepB13520383, deepB163, deepB166783, deepB26407, deepB3301, deepB7, nearWeight, ratio]
  rcases eq_or_ne p 8191 with rfl | h8191
  · norm_num [b4194271, b131071WithBoundedSource, b1048573, b131071Without4194271, b3361, b524287, b8191VeryFar, deepB13, deepB1303, deepB13520383, deepB163, deepB166783, deepB26407, deepB3301, deepB7, nearWeight, ratio]
  rcases eq_or_ne p 26407 with rfl | h26407
  · norm_num [b4194271, b131071WithBoundedSource, b1048573, b131071Without4194271, b3361, b524287, b8191VeryFar, deepB13, deepB1303, deepB13520383, deepB163, deepB166783, deepB26407, deepB3301, deepB7, nearWeight, ratio]
  rcases eq_or_ne p 131071 with rfl | h131071
  · cases has4194271 <;> norm_num [b4194271, b131071WithBoundedSource, b1048573, b131071Without4194271, b3361, b524287, b8191VeryFar, deepB13, deepB1303, deepB13520383, deepB163, deepB166783, deepB26407, deepB3301, deepB7, nearWeight, ratio]
  rcases eq_or_ne p 166783 with rfl | h166783
  · norm_num [b4194271, b131071WithBoundedSource, b1048573, b131071Without4194271, b3361, b524287, b8191VeryFar, deepB13, deepB1303, deepB13520383, deepB163, deepB166783, deepB26407, deepB3301, deepB7, nearWeight, ratio]
  rcases eq_or_ne p 524287 with rfl | h524287
  · norm_num [b4194271, b131071WithBoundedSource, b1048573, b131071Without4194271, b3361, b524287, b8191VeryFar, deepB13, deepB1303, deepB13520383, deepB163, deepB166783, deepB26407, deepB3301, deepB7, nearWeight, ratio]
  rcases eq_or_ne p 1048573 with rfl | h1048573
  · norm_num [b4194271, b131071WithBoundedSource, b1048573, b131071Without4194271, b3361, b524287, b8191VeryFar, deepB13, deepB1303, deepB13520383, deepB163, deepB166783, deepB26407, deepB3301, deepB7, nearWeight, ratio]
  rcases eq_or_ne p 13520383 with rfl | h13520383
  · norm_num [b4194271, b131071WithBoundedSource, b1048573, b131071Without4194271, b3361, b524287, b8191VeryFar, deepB13, deepB1303, deepB13520383, deepB163, deepB166783, deepB26407, deepB3301, deepB7, nearWeight, ratio]
  rcases eq_or_ne p 4194271 with rfl | h4194271
  · norm_num [b4194271, b131071WithBoundedSource, b1048573, b131071Without4194271, b3361, b524287, b8191VeryFar, deepB13, deepB1303, deepB13520383, deepB163, deepB166783, deepB26407, deepB3301, deepB7, nearWeight, ratio]
  rcases eq_or_ne p 10747903 with rfl | h10747903
  · cases has4194271 with
    | false => norm_num [b4194271, b131071WithBoundedSource, b1048573, b131071Without4194271, b3361, b524287, b8191VeryFar, deepB13, deepB1303, deepB13520383, deepB163, deepB166783, deepB26407, deepB3301, deepB7, nearWeight, ratio]
    | true => exact (h107 rfl rfl).elim
  rcases eq_or_ne p 13770751 with rfl | h13770751
  · cases has4194271 with
    | false => norm_num [b4194271, b131071WithBoundedSource, b1048573, b131071Without4194271, b3361, b524287, b8191VeryFar, deepB13, deepB1303, deepB13520383, deepB163, deepB166783, deepB26407, deepB3301, deepB7, nearWeight, ratio]
    | true => exact (h137 rfl rfl).elim
  simp only [nearWeight, h4194271, h10747903, h13770751, h31, hA, hB, hC, h3, h5, h7, h13, h127, h163, h1303, h3301, h3361, h8191, h26407, h131071, h166783, h524287, h1048573, h13520383, if_false]
  exact ⟨one_add_le_B hp, le_rfl⟩

private def nearLeafCap (has4194271 : Bool) : ℚ :=
  (∏ p ∈ leafExceptions, nearWeight has4194271 p) * leafTail
private def nearMersenneCap (has4194271 : Bool) : ℚ :=
  (∏ p ∈ mersenneExceptions, nearWeight has4194271 p) * (536870912 / 536870911)

private theorem near_leaf_bound (has4194271 : Bool) {T : Finset ℕ} (hTp : ∀ p ∈ T, p.Prime)
    (hL : ∀ x ∈ T, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ x + 1 = 2 ^ k * 41 ^ j)
    (hβ : ∀ p ∈ T, 1 ≤ nearWeight has4194271 p ∧ nearWeight has4194271 p ≤ ratio p) :
    ∏ p ∈ T, nearWeight has4194271 p ≤ nearLeafCap has4194271 := by
  classical
  have hd : ∀ p ∈ leafExceptions, 1 ≤ nearWeight has4194271 p := by
    intro p hp
    simp only [leafExceptions, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases has4194271 <;>
      norm_num [b4194271, b131071WithBoundedSource, b1048573, b131071Without4194271, b3361, b524287, b8191VeryFar, deepB13, deepB1303, deepB13520383, deepB163, deepB166783, deepB26407, deepB3301, deepB7, nearWeight, ratio]
  have hsplit := split_product (nearWeight has4194271) hβ hd
  have htail := leaf_tail_bound (R := T.filter (fun p => p ∉ leafExceptions))
    (fun p hp => hTp p (Finset.mem_filter.mp hp).1)
    (fun _ hp => (Finset.mem_filter.mp hp).2) (fun p hp => hL p (Finset.mem_filter.mp hp).1)
  exact hsplit.trans (mul_le_mul_of_nonneg_left htail
    (Finset.prod_nonneg fun p hp => zero_le_one.trans (hd p hp)))

set_option maxHeartbeats 8000000 in
private theorem contradiction_with_1048573 (has4194271 : Bool) {m e : ℕ} {P : Finset ℕ}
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
    (hBound135 : ∀ p ∈ P, 13520383 ∣ p + 1 → 108163063 ≤ p)
    (h419 : has4194271 = true ↔ 4194271 ∈ P)
    (hnLeaves : 4194271 ∈ P → 10747903 ∉ P ∧ 13770751 ∉ P) : False := by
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
    nearWeight_bounds has4194271 (hP p hp).1.two_le
      (fun hp31 => hn31 (hp31 ▸ hp)) (fun hp41983 => hn41983 (hp41983 ▸ hp))
      (fun hp53791 => hn53791 (hp53791 ▸ hp)) (fun hp671743 => hn671743 (hp671743 ▸ hp))
      (fun hcase eq => (hnLeaves (h419.mp hcase)).1 (eq ▸ hp))
      (fun hcase eq => (hnLeaves (h419.mp hcase)).2 (eq ▸ hp))
  have hstep : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({41} : Finset ℕ) → q ∣ p + 1 → c ≤ q) →
      nearWeight has4194271 c ≠ ratio c → (1 + 1 / (c : ℚ)) * nearWeight has4194271 p ≤ nearWeight has4194271 c := by
    intro p hp c hc hd hl hn
    have hwp := (hBd p hp).2
    by_cases hc3 : c = 3
    · subst c
      rw [h3src p hp hd]
      norm_num [b4194271, b131071WithBoundedSource, b1048573, b131071Without4194271, b3361, b524287, b8191VeryFar, deepB13, deepB1303, deepB13520383, deepB163, deepB166783, deepB26407, deepB3301, deepB7, nearWeight, ratio]
    by_cases hc5 : c = 5
    · subst c
      exact (h5no p hp hd).elim
    by_cases hc7 : c = 7
    · subst c
      rw [F3 7 (hP _ hc).1 (by decide) (by decide) p hp 13 h13 hd (by decide)]
      norm_num [b4194271, b131071WithBoundedSource, b1048573, b131071Without4194271, b3361, b524287, b8191VeryFar, deepB13, deepB1303, deepB13520383, deepB163, deepB166783, deepB26407, deepB3301, deepB7, nearWeight, ratio]
    by_cases hc13 : c = 13
    · subst c
      rw [F3 13 (hP _ hc).1 (by decide) (by decide) p hp 3301 h3301 hd (by decide)]
      norm_num [b4194271, b131071WithBoundedSource, b1048573, b131071Without4194271, b3361, b524287, b8191VeryFar, deepB13, deepB1303, deepB13520383, deepB163, deepB166783, deepB26407, deepB3301, deepB7, nearWeight, ratio]
    by_cases hc163 : c = 163
    · subst c
      rw [F3 163 (hP _ hc).1 (by decide) (by decide) p hp 1303 h1303 hd (by decide)]
      norm_num [b4194271, b131071WithBoundedSource, b1048573, b131071Without4194271, b3361, b524287, b8191VeryFar, deepB13, deepB1303, deepB13520383, deepB163, deepB166783, deepB26407, deepB3301, deepB7, nearWeight, ratio]
    by_cases hc1303 : c = 1303
    · subst c
      rw [F3 1303 (hP _ hc).1 (by decide) (by decide) p hp 166783 h166783 hd (by decide)]
      norm_num [b4194271, b131071WithBoundedSource, b1048573, b131071Without4194271, b3361, b524287, b8191VeryFar, deepB13, deepB1303, deepB13520383, deepB163, deepB166783, deepB26407, deepB3301, deepB7, nearWeight, ratio]
    by_cases hc3301 : c = 3301
    · subst c
      rw [F3 3301 (hP _ hc).1 (by decide) (by decide) p hp 26407 h26407 hd (by decide)]
      norm_num [b4194271, b131071WithBoundedSource, b1048573, b131071Without4194271, b3361, b524287, b8191VeryFar, deepB13, deepB1303, deepB13520383, deepB163, deepB166783, deepB26407, deepB3301, deepB7, nearWeight, ratio]
    by_cases hc524287 : c = 524287
    · subst c
      rw [F3 524287 (hP _ hc).1 (by decide) (by decide) p hp 1048573 h1048573 hd (by decide)]
      norm_num [b4194271, b131071WithBoundedSource, b1048573, b131071Without4194271, b3361, b524287, b8191VeryFar, deepB13, deepB1303, deepB13520383, deepB163, deepB166783, deepB26407, deepB3301, deepB7, nearWeight, ratio]
    by_cases hc127 : c = 127
    · subst c
      have hEq := F3 127 (by decide) (by decide) (by decide) p hp 3301 h3301 hd (by decide)
      exact ((by decide : ¬ 127 ≤ (13 : ℕ)) (hl 13 (by decide) (by decide) (by decide)
        (hEq.symm ▸ (by decide : 13 ∣ 3301 + 1)))).elim
    by_cases hc3361 : c = 3361
    · subst c
      exact far_step (c := 3361) (N := 141108223) (by decide) (supplier_bound hP hzP E hm4 hm he h127 h163 hn103 hn2131 h3361 h3301 h26407 hp hd) hwp
        (by norm_num [b4194271, b131071WithBoundedSource, b1048573, b131071Without4194271, b3361, b524287, b8191VeryFar, deepB13, deepB1303, deepB13520383, deepB163, deepB166783, deepB26407, deepB3301, deepB7, nearWeight, ratio])
    by_cases hc8191 : c = 8191
    · subst c
      exact far_step (c := 8191) (N := 27538141) (by decide) ((supplier_8191_bound_with_131071 hP E hm4 hCore hp hd).resolve_left (fun h => hn1048447 (h ▸ hp))) hwp
        (by norm_num [b4194271, b131071WithBoundedSource, b1048573, b131071Without4194271, b3361, b524287, b8191VeryFar, deepB13, deepB1303, deepB13520383, deepB163, deepB166783, deepB26407, deepB3301, deepB7, nearWeight, ratio])
    by_cases hc131071 : c = 131071
    · subst c
      cases has4194271 with
      | false =>
        have hn4194271 : 4194271 ∉ P := fun hp419 => Bool.false_ne_true (h419.mpr hp419)
        have hfar := (supplier_bound_in_131071_branch hP E hm4 hCore hp hd).resolve_left
          (fun heq => hn4194271 (heq ▸ hp))
        exact far_step (c := 131071) (N := 67108351) (by decide) hfar hwp
          (by norm_num [b4194271, b131071WithBoundedSource, b1048573, b131071Without4194271, b3361, b524287, b8191VeryFar, deepB13, deepB1303, deepB13520383, deepB163, deepB166783, deepB26407, deepB3301, deepB7, nearWeight, ratio])
      | true =>
        rw [F3 131071 (hP _ hc).1 (by decide) (by decide) p hp 4194271 (h419.mp rfl) hd (by decide)]
        norm_num [b4194271, b131071WithBoundedSource, b1048573, b131071Without4194271, b3361, b524287, b8191VeryFar, deepB13, deepB1303, deepB13520383, deepB163, deepB166783, deepB26407, deepB3301, deepB7, nearWeight, ratio]
    by_cases hc4194271 : c = 4194271
    · subst c
      exact far_step (c := 4194271) (N := 33554167) (by decide)
        (supplier_bound_4194271 (hP p hp).1 (hP p hp).2 hd) hwp (by norm_num [b4194271, b131071WithBoundedSource, b1048573, b131071Without4194271, b3361, b524287, b8191VeryFar, deepB13, deepB1303, deepB13520383, deepB163, deepB166783, deepB26407, deepB3301, deepB7, nearWeight, ratio])
    by_cases hc10747903 : c = 10747903
    · subst c
      cases has4194271 with
      | false => exact (hn (by norm_num [nearWeight])).elim
      | true => exact ((hnLeaves (h419.mp rfl)).1 hc).elim
    by_cases hc13770751 : c = 13770751
    · subst c
      cases has4194271 with
      | false => exact (hn (by norm_num [nearWeight])).elim
      | true => exact ((hnLeaves (h419.mp rfl)).2 hc).elim
    by_cases hc166783 : c = 166783
    · subst c
      exact far_step (c := 166783) (N := 1121115325) (by decide) (hBound166 hCore p hp hd) hwp
        (by norm_num [b4194271, b131071WithBoundedSource, b1048573, b131071Without4194271, b3361, b524287, b8191VeryFar, deepB13, deepB1303, deepB13520383, deepB163, deepB166783, deepB26407, deepB3301, deepB7, nearWeight, ratio])
    by_cases hc1048573 : c = 1048573
    · subst c
      exact far_step (c := 1048573) (N := 46137211) (by decide) (supplier_bound_1048573 hP E hm4 hp hd) hwp
        (by norm_num [b4194271, b131071WithBoundedSource, b1048573, b131071Without4194271, b3361, b524287, b8191VeryFar, deepB13, deepB1303, deepB13520383, deepB163, deepB166783, deepB26407, deepB3301, deepB7, nearWeight, ratio])
    by_cases hc13520383 : c = 13520383
    · subst c
      exact far_step (c := 13520383) (N := 108163063) (by decide) (hBound135 p hp hd) hwp
        (by norm_num [b4194271, b131071WithBoundedSource, b1048573, b131071Without4194271, b3361, b524287, b8191VeryFar, deepB13, deepB1303, deepB13520383, deepB163, deepB166783, deepB26407, deepB3301, deepB7, nearWeight, ratio])
    by_cases hc26407 : c = 26407
    · subst c
      rcases hGap264 hCore p hp hd with rfl | hfar
      · norm_num [b4194271, b131071WithBoundedSource, b1048573, b131071Without4194271, b3361, b524287, b8191VeryFar, deepB13, deepB1303, deepB13520383, deepB163, deepB166783, deepB26407, deepB3301, deepB7, nearWeight, ratio]
      · exact far_step (c := 26407) (N := 69291967) (by decide) hfar hwp
          (by norm_num [b4194271, b131071WithBoundedSource, b1048573, b131071Without4194271, b3361, b524287, b8191VeryFar, deepB13, deepB1303, deepB13520383, deepB163, deepB166783, deepB26407, deepB3301, deepB7, nearWeight, ratio])
    have hc31 : c ≠ 31 := fun h => hn31 (h ▸ hc)
    have hc41983 : c ≠ 41983 := fun h => hn41983 (h ▸ hc)
    have hc53791 : c ≠ 53791 := fun h => hn53791 (h ▸ hc)
    have hc671743 : c ≠ 671743 := fun h => hn671743 (h ▸ hc)
    exact (hn (by simp only [nearWeight, hc4194271, hc10747903, hc13770751, hc31, hc41983, hc53791, hc671743, hc3, hc5, hc7, hc13, hc127, hc163, hc1303, hc3301, hc3361, hc8191, hc26407, hc131071, hc166783, hc524287, hc1048573, hc13520383, if_false])).elim
  obtain ⟨L, hLP, hLf, hmain⟩ := master_gen hP hK (by positivity) E (nearWeight has4194271) hBd hstep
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
  have hβ (x : ℕ) (hx : x ∈ L) : 1 ≤ nearWeight has4194271 x ∧ nearWeight has4194271 x ≤ ratio x := by
    obtain ⟨hl, hu⟩ := hBd x (hLP hx)
    exact ⟨by linarith [show (0 : ℚ) ≤ 1 / (x : ℚ) by positivity], hu⟩
  have hZ := near_leaf_bound has4194271 (T := L.filter fun x => 41 ∣ x + 1)
    (fun x hx => (hP x (hLP (Finset.mem_filter.mp hx).1)).1) hform
    (fun x hx => hβ x (Finset.mem_filter.mp hx).1)
  have hM : ∏ x ∈ L.filter (fun x => ¬ 41 ∣ x + 1), nearWeight has4194271 x ≤ nearMersenneCap has4194271 := by
    refine mersenne_product_sharp (nearWeight has4194271) (fun x hx => (hP x (hLP (Finset.mem_filter.mp hx).1)).1) ?_
      (fun x hx => hβ x (Finset.mem_filter.mp hx).1) ?_
    · intro x hx
      obtain ⟨hxl, hxn⟩ := Finset.mem_filter.mp hx
      exact two_pow_of_no_odd_prime (fun c hc hc2 hd => hxn ((Finset.mem_singleton.mp (hLf x hxl c hc hc2 hd)) ▸ hd))
    · intro x hx
      simp only [mersenneExceptions, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases has4194271 <;>
        norm_num [nearMersenneCap, nearLeafCap, leafTail, mersenneExceptions, leafExceptions, b4194271, b131071WithBoundedSource, b1048573, b131071Without4194271, b3361, b524287, b8191VeryFar, deepB13, deepB1303, deepB13520383, deepB163, deepB166783, deepB26407, deepB3301, deepB7, nearWeight, ratio, Finset.prod_insert, Finset.prod_singleton]
  have hM0 : 0 ≤ nearMersenneCap has4194271 := by
    cases has4194271 <;> norm_num [nearMersenneCap, nearLeafCap, leafTail, mersenneExceptions, leafExceptions, b4194271, b131071WithBoundedSource, b1048573, b131071Without4194271, b3361, b524287, b8191VeryFar, deepB13, deepB1303, deepB13520383, deepB163, deepB166783, deepB26407, deepB3301, deepB7, nearWeight, ratio, Finset.prod_insert, Finset.prod_singleton]
  have hZ0 : 0 ≤ nearLeafCap has4194271 := by
    cases has4194271 <;> norm_num [nearMersenneCap, nearLeafCap, leafTail, mersenneExceptions, leafExceptions, b4194271, b131071WithBoundedSource, b1048573, b131071Without4194271, b3361, b524287, b8191VeryFar, deepB13, deepB1303, deepB13520383, deepB163, deepB166783, deepB26407, deepB3301, deepB7, nearWeight, ratio, Finset.prod_insert, Finset.prod_singleton]
  have hX : ∏ x ∈ L, nearWeight has4194271 x ≤ nearMersenneCap has4194271 * nearLeafCap has4194271 := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 41 ∣ x + 1), mul_comm]
    exact mul_le_mul hM hZ (Finset.prod_nonneg fun x hx => zero_le_one.trans (hβ x (Finset.mem_filter.mp hx).1).1) hM0
  have hm61 : 61 ≤ m := exponent_ge_61_with_131071 hP E hCore
  apply table_close hm61 ?_ (by positivity) (kk_le (by decide : 1 ≤ (41 : ℕ)) (le_refl 41) he)
    hM0 hZ0 (le_refl (nearLeafCap has4194271)) ?_
  · exact hmain.trans (mul_le_mul_of_nonneg_left hX (by positivity))
  · cases has4194271 <;> norm_num [nearMersenneCap, nearLeafCap, leafTail, mersenneExceptions, leafExceptions, b4194271, b131071WithBoundedSource, b1048573, b131071Without4194271, b3361, b524287, b8191VeryFar, deepB13, deepB1303, deepB13520383, deepB163, deepB166783, deepB26407, deepB3301, deepB7, nearWeight, ratio, Finset.prod_insert, Finset.prod_singleton]

/-- With 1048573 and its forced core, at least one of the two additional leaves occurs. -/
theorem requires_10747903_or_13770751_with_1048573 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 41 ∉ P)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h163 : 163 ∈ P) (hn103 : 103 ∉ P) (hn2131 : 2131 ∉ P)
    (h3361 : 3361 ∈ P) (h3301 : 3301 ∈ P) (h26407 : 26407 ∈ P)
    (h166783 : 166783 ∈ P) (h131071 : 131071 ∈ P) (h524287 : 524287 ∈ P)
    (h1048573 : 1048573 ∈ P) (h4194271 : 4194271 ∈ P)
    (hGap264 : coreWith131071 ⊆ P → ∀ p ∈ P, 26407 ∣ p + 1 → p = 13520383 ∨ 69291967 ≤ p)
    (hBound166 : coreWith131071 ⊆ P → ∀ p ∈ P, 166783 ∣ p + 1 → 1121115325 ≤ p)
    (hBound135 : ∀ p ∈ P, 13520383 ∣ p + 1 → 108163063 ≤ p) :
    10747903 ∈ P ∨ 13770751 ∈ P := by
  by_contra! hn
  apply contradiction_with_1048573 true hP hzP E hm4 hm he h127 h163 hn103 hn2131
    h3361 h3301 h26407 h166783 h131071 h524287 h1048573 hGap264 hBound166 hBound135
  · exact ⟨fun _ => h4194271, fun _ => rfl⟩
  · exact fun _ => hn


private theorem divisors_with_1048573_of_large_h2 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 41)
    (he : n.factorization 41 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) (hn2131 : ¬ 2131 ∣ n) (hd3361 : 3361 ∣ n) (hd26407 : 26407 ∣ n)
    (hd166783 : 166783 ∣ n) (hd1048573 : 1048573 ∣ n) :
    4194271 ∣ n ∧ (10747903 ∣ n ∨ 13770751 ∣ n) := by
  have hd524287 := requires_524287_of_166783_of_large_h2 h hS he h4 ha hn2131 hd3361 hd26407 hd166783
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
  have h524287 := mem_of_dvd 524287 (by norm_num) (by decide) (by decide) hd524287
  have h1048573 := mem_of_dvd 1048573 (by norm_num) (by decide) (by decide) hd1048573
  have hGap (hCore : coreWith131071 ⊆ P) : ∀ p ∈ P, 26407 ∣ p + 1 →
      p = 13520383 ∨ 69291967 ≤ p :=
    fun _ hp hd => deep_supplier_gap_26407 hP E h4 hCore hp hd
  have hBound (hCore : coreWith131071 ⊆ P) : ∀ p ∈ P, 166783 ∣ p + 1 →
      1121115325 ≤ p :=
    fun _ hp hd => deep_supplier_bound_166783 hP E h4 hCore hp hd
  have h135 : ∀ p ∈ P, 13520383 ∣ p + 1 → 108163063 ≤ p :=
    fun p hp hd => deep_supplier_bound_13520383 (hP p hp).1 (hP p hp).2 hd
  have h4194271 := requires_4194271_with_1048573 hP hzP E h4 (Nat.succ_le_of_lt ha) he32
    h127 h163 hn103 hn2131' h3361 h3301 h26407 h166783 h131071 h524287 h1048573
    hGap hBound h135
  refine ⟨dvd_of_mem _ h4194271, Or.imp (dvd_of_mem _) (dvd_of_mem _) ?_⟩
  exact requires_10747903_or_13770751_with_1048573 hP hzP E h4 (Nat.succ_le_of_lt ha) he32
    h127 h163 hn103 hn2131' h3361 h3301 h26407 h166783 h131071 h524287 h1048573 h4194271
    hGap hBound h135

/-- The large branch with 1048573 requires 10747903 or 13770751. -/
theorem divisor_10747903_or_13770751_with_1048573_of_large_h2 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 41)
    (he : n.factorization 41 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) (hn2131 : ¬ 2131 ∣ n) (hd3361 : 3361 ∣ n) (hd26407 : 26407 ∣ n)
    (hd166783 : 166783 ∣ n) (hd1048573 : 1048573 ∣ n) :
    10747903 ∣ n ∨ 13770751 ∣ n :=
  (divisors_with_1048573_of_large_h2 h hS he h4 ha hn2131 hd3361 hd26407 hd166783 hd1048573).2

end OMA.Erdos1052Z41With26407
