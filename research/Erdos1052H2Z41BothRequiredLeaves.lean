import Erdos1052H2Z41RequiredLeaves
import Erdos1052H2Z41LeafSources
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


open private ratio split_product leafExceptions shifted_fiber_bound core_with_131071_subset deepB7 deepB13 deepB163 deepB1303 deepB3301 b3361 b8191VeryFar deepB26407 b131071Without4194271 b131071WithBoundedSource b4194271 deepB166783 b524287 b1048573 deepB13520383 deepB33554167
  from Erdos1052H2Z41With26407Cap
open private nearWeight nearWeight_bounds from Erdos1052H2Z41RequiredLeaves

private inductive BalanceCase
  | leaf10747903
  | leaf13770751
  | source33554167
  | fullyPresent

private def BalanceCase.value : BalanceCase → ℕ
  | .leaf10747903 => 10747903
  | .leaf13770751 => 13770751
  | .source33554167 => 33554167
  | .fullyPresent => 0

private def BalanceCase.supplierWeight : BalanceCase → ℚ
  | .source33554167 => ratio 11005767103
  | .fullyPresent => deepB33554167
  | _ => ratio 33554167

private def weightWithOmission (omitted : BalanceCase) (p : ℕ) : ℚ :=
  if p = 10747903 then
    match omitted with
    | .leaf10747903 => 1
    | _ => (1 + 1 / 10747903) * ratio 144537799543
  else if p = 13770751 then
    match omitted with
    | .leaf13770751 => 1
    | _ => (1 + 1 / 13770751) * ratio 2258403163
  else if p = 131071 then (1 + 1 / 131071) * ((1 + 1 / 4194271) * omitted.supplierWeight)
  else if p = 4194271 then (1 + 1 / 4194271) * omitted.supplierWeight
  else if p = 33554167 then deepB33554167
  else nearWeight true p

private theorem weightWithOmission_bounds (omitted : BalanceCase) {p : ℕ} (hp : 2 ≤ p)
    (h31 : p ≠ 31) (hA : p ≠ 41983) (hB : p ≠ 53791) (hC : p ≠ 671743)
    (hOmitted : p ≠ omitted.value) :
    1 + 1 / (p : ℚ) ≤ weightWithOmission omitted p ∧ weightWithOmission omitted p ≤ ratio p := by
  by_cases hLeft : p = 10747903
  · subst p
    cases omitted <;> norm_num [BalanceCase.value] at hOmitted <;>
      norm_num [weightWithOmission, ratio]
  by_cases hRight : p = 13770751
  · subst p
    cases omitted <;> norm_num [BalanceCase.value] at hOmitted <;>
      norm_num [weightWithOmission, ratio]
  by_cases h419 : p = 4194271
  · subst p
    cases omitted <;> norm_num [weightWithOmission, BalanceCase.value, BalanceCase.supplierWeight, deepB33554167, ratio]
  by_cases h131 : p = 131071
  · subst p
    cases omitted <;> norm_num [weightWithOmission, BalanceCase.supplierWeight, deepB33554167, ratio]
  by_cases h335 : p = 33554167
  · subst p
    norm_num [weightWithOmission, deepB33554167, ratio]
  simpa only [weightWithOmission, hLeft, hRight, h131, h419, h335, if_false] using
    nearWeight_bounds true hp h31 hA hB hC (fun _ => hLeft) (fun _ => hRight)

private def tighterLeafTail : ℚ :=
(171966464 / 171966462) *
  (55083008 / 55083006) *
  (70575104 / 70575102) *
  (180848704 / 180848702) *
  (115856201 / 115856198)
private theorem tighter_leaf_tail_bound {R : Finset ℕ}
    (hRp : ∀ x ∈ R, x.Prime) (hRex : ∀ x ∈ R, x ∉ leafExceptions)
    (hform : ∀ x ∈ R, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ x + 1 = 2 ^ k * 41 ^ j) :
    ∏ x ∈ R, ratio x ≤ tighterLeafTail := by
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
  have h1 := hL (j := 1) (s := 22) (by decide) (by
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
    · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 3 ∣ 85983231) (by norm_num) (by norm_num) hp).elim
    · exact (Nat.not_prime_of_dvd_of_lt (by norm_num : 11933 ∣ 171966463) (by norm_num) (by norm_num) hp).elim) (by decide)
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
  norm_num [tighterLeafTail] at h ⊢
  simpa [mul_assoc] using h

private def omissionLeafCap (omitted : BalanceCase) : ℚ :=
  (∏ p ∈ leafExceptions, weightWithOmission omitted p) * tighterLeafTail
private def omissionMersenneCap (omitted : BalanceCase) : ℚ :=
  (∏ p ∈ mersenneExceptions, weightWithOmission omitted p) * (536870912 / 536870911)

private theorem omission_leaf_bound (omitted : BalanceCase) {T : Finset ℕ} (hTp : ∀ p ∈ T, p.Prime)
    (hL : ∀ x ∈ T, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ x + 1 = 2 ^ k * 41 ^ j)
    (hβ : ∀ p ∈ T, 1 ≤ weightWithOmission omitted p ∧ weightWithOmission omitted p ≤ ratio p) :
    ∏ p ∈ T, weightWithOmission omitted p ≤ omissionLeafCap omitted := by
  classical
  have hd : ∀ p ∈ leafExceptions, 1 ≤ weightWithOmission omitted p := by
    intro p hp
    simp only [leafExceptions, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases omitted <;>
      norm_num [BalanceCase.value, BalanceCase.supplierWeight, deepB33554167, b4194271, b131071WithBoundedSource, b1048573, b131071Without4194271, b3361, b524287, b8191VeryFar, deepB13, deepB1303, deepB13520383, deepB163, deepB166783, deepB26407, deepB3301, deepB7, weightWithOmission, nearWeight, ratio]
  have hsplit := split_product (weightWithOmission omitted) hβ hd
  have htail := tighter_leaf_tail_bound (R := T.filter (fun p => p ∉ leafExceptions))
    (fun p hp => hTp p (Finset.mem_filter.mp hp).1)
    (fun _ hp => (Finset.mem_filter.mp hp).2) (fun p hp => hL p (Finset.mem_filter.mp hp).1)
  exact hsplit.trans (mul_le_mul_of_nonneg_left htail
    (Finset.prod_nonneg fun p hp => zero_le_one.trans (hd p hp)))

set_option maxHeartbeats 8000000 in
private theorem contradiction_with_omission (omitted : BalanceCase) {m e : ℕ} {P : Finset ℕ}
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
    (h4194271 : 4194271 ∈ P)
    (hOmitted : omitted.value ∉ P)
    (h335Present : omitted = .fullyPresent → 33554167 ∈ P) : False := by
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
    weightWithOmission_bounds omitted (hP p hp).1.two_le
      (fun hp31 => hn31 (hp31 ▸ hp)) (fun hp41983 => hn41983 (hp41983 ▸ hp))
      (fun hp53791 => hn53791 (hp53791 ▸ hp)) (fun hp671743 => hn671743 (hp671743 ▸ hp))
      (fun eq => hOmitted (eq ▸ hp))
  have hstep : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({41} : Finset ℕ) → q ∣ p + 1 → c ≤ q) →
      weightWithOmission omitted c ≠ ratio c → (1 + 1 / (c : ℚ)) * weightWithOmission omitted p ≤ weightWithOmission omitted c := by
    intro p hp c hc hd hl hn
    have hwp := (hBd p hp).2
    by_cases hc3 : c = 3
    · subst c
      rw [h3src p hp hd]
      norm_num [BalanceCase.value, BalanceCase.supplierWeight, deepB33554167, b4194271, b131071WithBoundedSource, b1048573, b131071Without4194271, b3361, b524287, b8191VeryFar, deepB13, deepB1303, deepB13520383, deepB163, deepB166783, deepB26407, deepB3301, deepB7, weightWithOmission, nearWeight, ratio]
    by_cases hc5 : c = 5
    · subst c
      exact (h5no p hp hd).elim
    by_cases hc7 : c = 7
    · subst c
      rw [F3 7 (hP _ hc).1 (by decide) (by decide) p hp 13 h13 hd (by decide)]
      norm_num [BalanceCase.value, BalanceCase.supplierWeight, deepB33554167, b4194271, b131071WithBoundedSource, b1048573, b131071Without4194271, b3361, b524287, b8191VeryFar, deepB13, deepB1303, deepB13520383, deepB163, deepB166783, deepB26407, deepB3301, deepB7, weightWithOmission, nearWeight, ratio]
    by_cases hc13 : c = 13
    · subst c
      rw [F3 13 (hP _ hc).1 (by decide) (by decide) p hp 3301 h3301 hd (by decide)]
      norm_num [BalanceCase.value, BalanceCase.supplierWeight, deepB33554167, b4194271, b131071WithBoundedSource, b1048573, b131071Without4194271, b3361, b524287, b8191VeryFar, deepB13, deepB1303, deepB13520383, deepB163, deepB166783, deepB26407, deepB3301, deepB7, weightWithOmission, nearWeight, ratio]
    by_cases hc163 : c = 163
    · subst c
      rw [F3 163 (hP _ hc).1 (by decide) (by decide) p hp 1303 h1303 hd (by decide)]
      norm_num [BalanceCase.value, BalanceCase.supplierWeight, deepB33554167, b4194271, b131071WithBoundedSource, b1048573, b131071Without4194271, b3361, b524287, b8191VeryFar, deepB13, deepB1303, deepB13520383, deepB163, deepB166783, deepB26407, deepB3301, deepB7, weightWithOmission, nearWeight, ratio]
    by_cases hc1303 : c = 1303
    · subst c
      rw [F3 1303 (hP _ hc).1 (by decide) (by decide) p hp 166783 h166783 hd (by decide)]
      norm_num [BalanceCase.value, BalanceCase.supplierWeight, deepB33554167, b4194271, b131071WithBoundedSource, b1048573, b131071Without4194271, b3361, b524287, b8191VeryFar, deepB13, deepB1303, deepB13520383, deepB163, deepB166783, deepB26407, deepB3301, deepB7, weightWithOmission, nearWeight, ratio]
    by_cases hc3301 : c = 3301
    · subst c
      rw [F3 3301 (hP _ hc).1 (by decide) (by decide) p hp 26407 h26407 hd (by decide)]
      norm_num [BalanceCase.value, BalanceCase.supplierWeight, deepB33554167, b4194271, b131071WithBoundedSource, b1048573, b131071Without4194271, b3361, b524287, b8191VeryFar, deepB13, deepB1303, deepB13520383, deepB163, deepB166783, deepB26407, deepB3301, deepB7, weightWithOmission, nearWeight, ratio]
    by_cases hc524287 : c = 524287
    · subst c
      rw [F3 524287 (hP _ hc).1 (by decide) (by decide) p hp 1048573 h1048573 hd (by decide)]
      norm_num [BalanceCase.value, BalanceCase.supplierWeight, deepB33554167, b4194271, b131071WithBoundedSource, b1048573, b131071Without4194271, b3361, b524287, b8191VeryFar, deepB13, deepB1303, deepB13520383, deepB163, deepB166783, deepB26407, deepB3301, deepB7, weightWithOmission, nearWeight, ratio]
    by_cases hc127 : c = 127
    · subst c
      have hEq := F3 127 (by decide) (by decide) (by decide) p hp 3301 h3301 hd (by decide)
      exact ((by decide : ¬ 127 ≤ (13 : ℕ)) (hl 13 (by decide) (by decide) (by decide)
        (hEq.symm ▸ (by decide : 13 ∣ 3301 + 1)))).elim
    by_cases hc3361 : c = 3361
    · subst c
      exact far_step (c := 3361) (N := 141108223) (by decide) (supplier_bound hP hzP E hm4 hm he h127 h163 hn103 hn2131 h3361 h3301 h26407 hp hd) hwp
        (by norm_num [BalanceCase.value, BalanceCase.supplierWeight, deepB33554167, b4194271, b131071WithBoundedSource, b1048573, b131071Without4194271, b3361, b524287, b8191VeryFar, deepB13, deepB1303, deepB13520383, deepB163, deepB166783, deepB26407, deepB3301, deepB7, weightWithOmission, nearWeight, ratio])
    by_cases hc8191 : c = 8191
    · subst c
      exact far_step (c := 8191) (N := 27538141) (by decide) ((supplier_8191_bound_with_131071 hP E hm4 hCore hp hd).resolve_left (fun h => hn1048447 (h ▸ hp))) hwp
        (by norm_num [BalanceCase.value, BalanceCase.supplierWeight, deepB33554167, b4194271, b131071WithBoundedSource, b1048573, b131071Without4194271, b3361, b524287, b8191VeryFar, deepB13, deepB1303, deepB13520383, deepB163, deepB166783, deepB26407, deepB3301, deepB7, weightWithOmission, nearWeight, ratio])
    by_cases hc131071 : c = 131071
    · subst c
      rw [F3 131071 (hP _ hc).1 (by decide) (by decide) p hp 4194271 h4194271 hd (by decide)]
      cases omitted <;> norm_num [BalanceCase.value, BalanceCase.supplierWeight, deepB33554167, b4194271, b131071WithBoundedSource, b1048573, b131071Without4194271, b3361, b524287, b8191VeryFar, deepB13, deepB1303, deepB13520383, deepB163, deepB166783, deepB26407, deepB3301, deepB7, weightWithOmission, nearWeight, ratio]
    by_cases hc4194271 : c = 4194271
    · subst c
      cases omitted with
      | source33554167 =>
        have hsource := (supplier_gap_4194271 hP E hm4 hCore hp hd).resolve_left (fun heq =>
          hOmitted (by change 33554167 ∈ P; simpa only [← heq] using hp))
        exact far_step (c := 4194271) (N := 11005767103) (by decide) hsource hwp
          (by norm_num [weightWithOmission, BalanceCase.supplierWeight, ratio])
      | leaf10747903 =>
        exact far_step (c := 4194271) (N := 33554167) (by decide)
          (supplier_bound_4194271 (hP p hp).1 (hP p hp).2 hd) hwp
          (by norm_num [weightWithOmission, BalanceCase.supplierWeight, ratio])
      | leaf13770751 =>
        exact far_step (c := 4194271) (N := 33554167) (by decide)
          (supplier_bound_4194271 (hP p hp).1 (hP p hp).2 hd) hwp
          (by norm_num [weightWithOmission, BalanceCase.supplierWeight, ratio])
      | fullyPresent =>
        have h335 := h335Present rfl
        rw [F3 4194271 (hP _ hc).1 (by decide) (by decide) p hp 33554167 h335 hd (by decide)]
        norm_num [weightWithOmission, BalanceCase.supplierWeight, deepB33554167, ratio]
    by_cases hc33554167 : c = 33554167
    · subst c
      exact far_step (c := 33554167) (N := 1073733343) (by decide)
        (deep_supplier_bound_33554167 hP E hm4 hCore hp hd) hwp
        (by norm_num [weightWithOmission, deepB33554167, ratio])
    by_cases hc10747903 : c = 10747903
    · subst c
      cases omitted with
      | leaf10747903 => exact (hOmitted hc).elim
      | leaf13770751 =>
        exact far_step (c := 10747903) (N := 144537799543) (by decide)
          (leaf_supplier_bound_10747903_with_131071 hP E hm4 hCore hp hd) hwp
          (by norm_num [weightWithOmission, ratio])
      | source33554167 =>
        exact far_step (c := 10747903) (N := 144537799543) (by decide)
          (leaf_supplier_bound_10747903_with_131071 hP E hm4 hCore hp hd) hwp
          (by norm_num [weightWithOmission, ratio])
      | fullyPresent =>
        exact far_step (c := 10747903) (N := 144537799543) (by decide)
          (leaf_supplier_bound_10747903_with_131071 hP E hm4 hCore hp hd) hwp
          (by norm_num [weightWithOmission, ratio])
    by_cases hc13770751 : c = 13770751
    · subst c
      cases omitted with
      | leaf13770751 => exact (hOmitted hc).elim
      | leaf10747903 =>
        exact far_step (c := 13770751) (N := 2258403163) (by decide)
          (leaf_supplier_bound_13770751_with_131071 hP E hm4 hCore hp hd) hwp
          (by norm_num [weightWithOmission, ratio])
      | source33554167 =>
        exact far_step (c := 13770751) (N := 2258403163) (by decide)
          (leaf_supplier_bound_13770751_with_131071 hP E hm4 hCore hp hd) hwp
          (by norm_num [weightWithOmission, ratio])
      | fullyPresent =>
        exact far_step (c := 13770751) (N := 2258403163) (by decide)
          (leaf_supplier_bound_13770751_with_131071 hP E hm4 hCore hp hd) hwp
          (by norm_num [weightWithOmission, ratio])
    by_cases hc166783 : c = 166783
    · subst c
      exact far_step (c := 166783) (N := 1121115325) (by decide) (hBound166 hCore p hp hd) hwp
        (by norm_num [BalanceCase.value, BalanceCase.supplierWeight, deepB33554167, b4194271, b131071WithBoundedSource, b1048573, b131071Without4194271, b3361, b524287, b8191VeryFar, deepB13, deepB1303, deepB13520383, deepB163, deepB166783, deepB26407, deepB3301, deepB7, weightWithOmission, nearWeight, ratio])
    by_cases hc1048573 : c = 1048573
    · subst c
      exact far_step (c := 1048573) (N := 46137211) (by decide) (supplier_bound_1048573 hP E hm4 hp hd) hwp
        (by norm_num [BalanceCase.value, BalanceCase.supplierWeight, deepB33554167, b4194271, b131071WithBoundedSource, b1048573, b131071Without4194271, b3361, b524287, b8191VeryFar, deepB13, deepB1303, deepB13520383, deepB163, deepB166783, deepB26407, deepB3301, deepB7, weightWithOmission, nearWeight, ratio])
    by_cases hc13520383 : c = 13520383
    · subst c
      exact far_step (c := 13520383) (N := 108163063) (by decide) (hBound135 p hp hd) hwp
        (by norm_num [BalanceCase.value, BalanceCase.supplierWeight, deepB33554167, b4194271, b131071WithBoundedSource, b1048573, b131071Without4194271, b3361, b524287, b8191VeryFar, deepB13, deepB1303, deepB13520383, deepB163, deepB166783, deepB26407, deepB3301, deepB7, weightWithOmission, nearWeight, ratio])
    by_cases hc26407 : c = 26407
    · subst c
      rcases hGap264 hCore p hp hd with rfl | hfar
      · norm_num [BalanceCase.value, BalanceCase.supplierWeight, deepB33554167, b4194271, b131071WithBoundedSource, b1048573, b131071Without4194271, b3361, b524287, b8191VeryFar, deepB13, deepB1303, deepB13520383, deepB163, deepB166783, deepB26407, deepB3301, deepB7, weightWithOmission, nearWeight, ratio]
      · exact far_step (c := 26407) (N := 69291967) (by decide) hfar hwp
          (by norm_num [BalanceCase.value, BalanceCase.supplierWeight, deepB33554167, b4194271, b131071WithBoundedSource, b1048573, b131071Without4194271, b3361, b524287, b8191VeryFar, deepB13, deepB1303, deepB13520383, deepB163, deepB166783, deepB26407, deepB3301, deepB7, weightWithOmission, nearWeight, ratio])
    have hc31 : c ≠ 31 := fun h => hn31 (h ▸ hc)
    have hc41983 : c ≠ 41983 := fun h => hn41983 (h ▸ hc)
    have hc53791 : c ≠ 53791 := fun h => hn53791 (h ▸ hc)
    have hc671743 : c ≠ 671743 := fun h => hn671743 (h ▸ hc)
    exact (hn (by simp only [weightWithOmission, nearWeight, hc4194271, hc33554167, hc10747903, hc13770751, hc31, hc41983, hc53791, hc671743, hc3, hc5, hc7, hc13, hc127, hc163, hc1303, hc3301, hc3361, hc8191, hc26407, hc131071, hc166783, hc524287, hc1048573, hc13520383, if_false])).elim
  obtain ⟨L, hLP, hLf, hmain⟩ := master_gen hP hK (by positivity) E (weightWithOmission omitted) hBd hstep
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
  have hβ (x : ℕ) (hx : x ∈ L) : 1 ≤ weightWithOmission omitted x ∧ weightWithOmission omitted x ≤ ratio x := by
    obtain ⟨hl, hu⟩ := hBd x (hLP hx)
    exact ⟨by linarith [show (0 : ℚ) ≤ 1 / (x : ℚ) by positivity], hu⟩
  have hZ := omission_leaf_bound omitted (T := L.filter fun x => 41 ∣ x + 1)
    (fun x hx => (hP x (hLP (Finset.mem_filter.mp hx).1)).1) hform
    (fun x hx => hβ x (Finset.mem_filter.mp hx).1)
  have hM : ∏ x ∈ L.filter (fun x => ¬ 41 ∣ x + 1), weightWithOmission omitted x ≤ omissionMersenneCap omitted := by
    refine mersenne_product_sharp (weightWithOmission omitted) (fun x hx => (hP x (hLP (Finset.mem_filter.mp hx).1)).1) ?_
      (fun x hx => hβ x (Finset.mem_filter.mp hx).1) ?_
    · intro x hx
      obtain ⟨hxl, hxn⟩ := Finset.mem_filter.mp hx
      exact two_pow_of_no_odd_prime (fun c hc hc2 hd => hxn ((Finset.mem_singleton.mp (hLf x hxl c hc hc2 hd)) ▸ hd))
    · intro x hx
      simp only [mersenneExceptions, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases omitted <;>
        norm_num [BalanceCase.value, BalanceCase.supplierWeight, deepB33554167, omissionMersenneCap, omissionLeafCap, tighterLeafTail, mersenneExceptions, leafExceptions, b4194271, b131071WithBoundedSource, b1048573, b131071Without4194271, b3361, b524287, b8191VeryFar, deepB13, deepB1303, deepB13520383, deepB163, deepB166783, deepB26407, deepB3301, deepB7, weightWithOmission, nearWeight, ratio, Finset.prod_insert, Finset.prod_singleton]
  have hM0 : 0 ≤ omissionMersenneCap omitted := by
    cases omitted <;> norm_num [BalanceCase.value, BalanceCase.supplierWeight, deepB33554167, omissionMersenneCap, omissionLeafCap, tighterLeafTail, mersenneExceptions, leafExceptions, b4194271, b131071WithBoundedSource, b1048573, b131071Without4194271, b3361, b524287, b8191VeryFar, deepB13, deepB1303, deepB13520383, deepB163, deepB166783, deepB26407, deepB3301, deepB7, weightWithOmission, nearWeight, ratio, Finset.prod_insert, Finset.prod_singleton]
  have hZ0 : 0 ≤ omissionLeafCap omitted := by
    cases omitted <;> norm_num [BalanceCase.value, BalanceCase.supplierWeight, deepB33554167, omissionMersenneCap, omissionLeafCap, tighterLeafTail, mersenneExceptions, leafExceptions, b4194271, b131071WithBoundedSource, b1048573, b131071Without4194271, b3361, b524287, b8191VeryFar, deepB13, deepB1303, deepB13520383, deepB163, deepB166783, deepB26407, deepB3301, deepB7, weightWithOmission, nearWeight, ratio, Finset.prod_insert, Finset.prod_singleton]
  have hX : ∏ x ∈ L, weightWithOmission omitted x ≤ omissionMersenneCap omitted * omissionLeafCap omitted := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 41 ∣ x + 1), mul_comm]
    exact mul_le_mul hM hZ (Finset.prod_nonneg fun x hx => zero_le_one.trans (hβ x (Finset.mem_filter.mp hx).1).1) hM0
  have hm61 : 61 ≤ m := exponent_ge_61_with_131071 hP E hCore
  apply table_close hm61 ?_ (by positivity) (kk_le (by decide : 1 ≤ (41 : ℕ)) (le_refl 41) he)
    hM0 hZ0 (le_refl (omissionLeafCap omitted)) ?_
  · exact hmain.trans (mul_le_mul_of_nonneg_left hX (by positivity))
  · cases omitted <;> norm_num [BalanceCase.value, BalanceCase.supplierWeight, deepB33554167, omissionMersenneCap, omissionLeafCap, tighterLeafTail, mersenneExceptions, leafExceptions, b4194271, b131071WithBoundedSource, b1048573, b131071Without4194271, b3361, b524287, b8191VeryFar, deepB13, deepB1303, deepB13520383, deepB163, deepB166783, deepB26407, deepB3301, deepB7, weightWithOmission, nearWeight, ratio, Finset.prod_insert, Finset.prod_singleton]

private theorem all_required_primes_with_1048573 {m e : ℕ} {P : Finset ℕ}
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
    10747903 ∈ P ∧ 13770751 ∈ P ∧ 33554167 ∈ P ∧ False := by
  have hA : 10747903 ∈ P := by
    by_contra hn
    exact contradiction_with_omission .leaf10747903 hP hzP E hm4 hm he h127 h163 hn103 hn2131
      h3361 h3301 h26407 h166783 h131071 h524287 h1048573 hGap264 hBound166 hBound135 h4194271 hn (fun h => BalanceCase.noConfusion h)
  have hB : 13770751 ∈ P := by
    by_contra hn
    exact contradiction_with_omission .leaf13770751 hP hzP E hm4 hm he h127 h163 hn103 hn2131
      h3361 h3301 h26407 h166783 h131071 h524287 h1048573 hGap264 hBound166 hBound135 h4194271 hn (fun h => BalanceCase.noConfusion h)
  have hC : 33554167 ∈ P := by
    by_contra hn
    exact contradiction_with_omission .source33554167 hP hzP E hm4 hm he h127 h163 hn103 hn2131
      h3361 h3301 h26407 h166783 h131071 h524287 h1048573 hGap264 hBound166 hBound135 h4194271 hn (fun h => BalanceCase.noConfusion h)
  have h0 : BalanceCase.fullyPresent.value ∉ P := fun h => by
    have := (hP _ h).1.two_le
    exact (by decide : ¬ 2 ≤ BalanceCase.fullyPresent.value) this
  exact ⟨hA, hB, hC, contradiction_with_omission .fullyPresent hP hzP E hm4 hm he
    h127 h163 hn103 hn2131 h3361 h3301 h26407 h166783 h131071 h524287 h1048573
    hGap264 hBound166 hBound135 h4194271 h0 (fun _ => hC)⟩

/-- With 1048573 and its forced core, both additional leaves occur. -/
theorem requires_10747903_and_13770751_with_1048573 {m e : ℕ} {P : Finset ℕ}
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
    10747903 ∈ P ∧ 13770751 ∈ P := by
  obtain ⟨hA, hB, _⟩ := all_required_primes_with_1048573 hP hzP E hm4 hm he h127 h163 hn103 hn2131
    h3361 h3301 h26407 h166783 h131071 h524287 h1048573 h4194271 hGap264 hBound166 hBound135
  exact ⟨hA, hB⟩

private theorem all_required_divisors_with_1048573_of_large_h2 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 41)
    (he : n.factorization 41 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) (hn2131 : ¬ 2131 ∣ n) (hd3361 : 3361 ∣ n) (hd26407 : 26407 ∣ n)
    (hd166783 : 166783 ∣ n) (hd1048573 : 1048573 ∣ n) :
    10747903 ∣ n ∧ 13770751 ∣ n ∧ 33554167 ∣ n ∧ False := by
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
  have hd4194271 := divisor_4194271_with_1048573_of_large_h2 h hS he h4 ha hn2131
    hd3361 hd26407 hd166783 hd1048573
  have h4194271 := mem_of_dvd 4194271 (by norm_num) (by decide) (by decide) hd4194271
  obtain ⟨hA, hB, hC, hF⟩ :=
    all_required_primes_with_1048573 hP hzP E h4 (Nat.succ_le_of_lt ha) he32
      h127 h163 hn103 hn2131' h3361 h3301 h26407 h166783 h131071 h524287 h1048573 h4194271
      hGap hBound h135
  exact ⟨dvd_of_mem _ hA, dvd_of_mem _ hB, dvd_of_mem _ hC, hF⟩

/-- The large branch with 1048573 requires both 10747903 and 13770751. -/
theorem divisor_10747903_and_13770751_with_1048573_of_large_h2 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 41)
    (he : n.factorization 41 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) (hn2131 : ¬ 2131 ∣ n) (hd3361 : 3361 ∣ n) (hd26407 : 26407 ∣ n)
    (hd166783 : 166783 ∣ n) (hd1048573 : 1048573 ∣ n) :
    10747903 ∣ n ∧ 13770751 ∣ n := by
  obtain ⟨hA, hB, _⟩ := all_required_divisors_with_1048573_of_large_h2 h hS he h4 ha hn2131
    hd3361 hd26407 hd166783 hd1048573
  exact ⟨hA, hB⟩

/-- The large branch with 1048573 requires the small supplier of 4194271. -/
theorem divisor_33554167_with_1048573_of_large_h2 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 41)
    (he : n.factorization 41 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) (hn2131 : ¬ 2131 ∣ n) (hd3361 : 3361 ∣ n) (hd26407 : 26407 ∣ n)
    (hd166783 : 166783 ∣ n) (hd1048573 : 1048573 ∣ n) :
    33554167 ∣ n := by
  exact (all_required_divisors_with_1048573_of_large_h2 h hS he h4 ha hn2131
    hd3361 hd26407 hd166783 hd1048573).2.2.1

/-- The large z = 41 branch with 3361, 26407 and 166783 present and 2131 absent
cannot contain 1048573. -/
theorem not_dvd_1048573_of_166783_of_large_h2 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 41)
    (he : n.factorization 41 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) (hn2131 : ¬ 2131 ∣ n) (hd3361 : 3361 ∣ n) (hd26407 : 26407 ∣ n)
    (hd166783 : 166783 ∣ n) : ¬ 1048573 ∣ n := by
  intro hd1048573
  exact (all_required_divisors_with_1048573_of_large_h2 h hS he h4 ha hn2131
    hd3361 hd26407 hd166783 hd1048573).2.2.2

/-- In the large branch with 166783, the absence of 671743 then forces 1048447. -/
theorem divisor_1048447_without_671743_of_large_h2 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 41)
    (he : n.factorization 41 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) (hn2131 : ¬ 2131 ∣ n) (hd3361 : 3361 ∣ n) (hd26407 : 26407 ∣ n)
    (hd166783 : 166783 ∣ n) (hn671743 : ¬ 671743 ∣ n) :
    524287 ∣ n ∧ 1048447 ∣ n := by
  have hn1048573 := not_dvd_1048573_of_166783_of_large_h2 h hS he h4 ha hn2131
    hd3361 hd26407 hd166783
  obtain ⟨h524287, hSuppliers⟩ :=
    (further_patterns_of_166783_of_large_h2 h hS he h4 ha hn2131 hd3361 hd26407 hd166783).2 hn671743
  exact ⟨h524287, (hSuppliers.resolve_left fun hPair => hn1048573 hPair.1).1⟩

end OMA.Erdos1052Z41With26407
