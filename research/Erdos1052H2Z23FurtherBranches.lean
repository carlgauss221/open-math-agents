import Erdos1052H2Z23SingleExtensions

/-!
# Further restrictions in the large H2 cases with 16381 or 16921

The product bound uses the larger simple suppliers of 1083007 and 8461.
The branch with 16921 has separate bounds for its simple suppliers.
-/

namespace OMA.Erdos1052Z23SupplierCutoffs

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1
  (kept_parent_form)

private theorem supplier_775513_minimum {p : ℕ}
    (hpp : p.Prime) (hp2 : p ≠ 2) (hd : 775513 ∣ p + 1) : 6204103 ≤ p := by
  by_contra! h
  obtain ⟨k, hk⟩ := hd
  have hodd := hpp.eq_two_or_odd.resolve_left hp2
  have hEven : 2 ∣ p + 1 := by clear * - hodd; omega
  have hkEven := (Nat.prime_two.dvd_mul.mp (hk ▸ hEven)).resolve_left (by decide)
  have hkpos : 0 < k := by
    by_contra! hn
    simp [Nat.eq_zero_of_le_zero hn] at hk
  have hmul : 775513 * k < 775513 * 8 := by
    rw [← hk]
    exact Nat.succ_lt_succ h
  have hklt := Nat.lt_of_mul_lt_mul_left hmul
  have hs : k = 2 ∨ k = 4 ∨ k = 6 := by clear * - hkEven hklt hkpos; omega
  rcases hs with rfl | rfl | rfl
  · have hp : p = 1551025 := Nat.succ.inj hk
    subst p
    norm_num at hpp
  · have hp : p = 3102051 := Nat.succ.inj hk
    subst p
    norm_num at hpp
  · have hp : p = 4653077 := Nat.succ.inj hk
    subst p
    norm_num at hpp

private theorem not_prime_of_factor {p d : ℕ}
    (hd1 : 1 < d) (hdp : d < p) (hd : d ∣ p) : ¬ p.Prime := by
  intro hp
  rcases (Nat.dvd_prime hp).mp hd with h | h
  · exact (ne_of_gt hd1) h
  · exact (ne_of_lt hdp) h

private theorem numeric_733 {i j : ℕ} (hi : 1 ≤ i) (hi11 : i < 11) (hj3 : j < 3)
    (hk : 2 ^ i * 23 ^ j < 1468) (hp : (733 * (2 ^ i * 23 ^ j) - 1).Prime) :
    2 ^ i * 23 ^ j = 1058 := by
  interval_cases j <;> interval_cases i
  · exact (not_prime_of_factor (d := 5) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 11) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 5) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 17) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 5) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 5) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 19) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (by decide : ¬ 1472 < 1468) hk |>.elim
  · exact (by decide : ¬ 2944 < 1468) hk |>.elim
  · exact (by decide : ¬ 5888 < 1468) hk |>.elim
  · exact (by decide : ¬ 11776 < 1468) hk |>.elim
  · exact (by decide : ¬ 23552 < 1468) hk |>.elim
  · decide
  · exact (by decide : ¬ 2116 < 1468) hk |>.elim
  · exact (by decide : ¬ 4232 < 1468) hk |>.elim
  · exact (by decide : ¬ 8464 < 1468) hk |>.elim
  · exact (by decide : ¬ 16928 < 1468) hk |>.elim
  · exact (by decide : ¬ 33856 < 1468) hk |>.elim
  · exact (by decide : ¬ 67712 < 1468) hk |>.elim
  · exact (by decide : ¬ 135424 < 1468) hk |>.elim
  · exact (by decide : ¬ 270848 < 1468) hk |>.elim
  · exact (by decide : ¬ 541696 < 1468) hk |>.elim

private theorem smallest_733_supplier {p : ℕ} (hpp : p.Prime) (hp2 : p ≠ 2)
    (hd : 733 ∣ p + 1) (hsq : ¬ 733 * 733 ∣ p + 1)
    (hmin : ∀ q, q.Prime → q ≠ 2 → q ∉ ({23} : Finset ℕ) → q ∣ p + 1 → 733 ≤ q) :
    p = 775513 ∨ 1076043 ≤ p := by
  by_cases hb : 1076043 ≤ p
  · exact Or.inr hb
  have hodd := hpp.eq_two_or_odd.resolve_left hp2
  rcases kept_parent_form (z := 23) (c := 733) (by norm_num) (by decide) hd hsq hodd hmin with
    ⟨i, j, he⟩ | hfar
  · have hmul : 733 * (2 ^ i * 23 ^ j) < 733 * 1468 := by
      rw [← he]
      exact Nat.succ_lt_succ (lt_of_not_ge hb)
    have hklt := Nat.lt_of_mul_lt_mul_left hmul
    have hi1 : 1 ≤ i := by
      by_contra! hn
      have hi0 : i = 0 := by omega
      rw [hi0, pow_zero, one_mul] at he
      have h23odd : (23 ^ j : ℕ) % 2 = 1 := by rw [Nat.pow_mod]; norm_num
      have hm := congrArg (fun x : ℕ => x % 2) he
      have hpEven : (p + 1) % 2 = 0 := by clear * - hodd; omega
      rw [hpEven, Nat.mul_mod] at hm
      norm_num [h23odd] at hm
    have h2pos : 1 ≤ (2 : ℕ) ^ i := Nat.succ_le_of_lt (pow_pos (by decide) _)
    have h23pos : 1 ≤ (23 : ℕ) ^ j := Nat.succ_le_of_lt (pow_pos (by decide) _)
    have hi11 : i < 11 := by
      by_contra! h
      have hh := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) h) h23pos
      norm_num at hh
      clear * - hh hklt
      omega
    have hj3 : j < 3 := by
      by_contra! h
      have hh := Nat.mul_le_mul h2pos (Nat.pow_le_pow_right (by decide : 0 < (23 : ℕ)) h)
      norm_num at hh
      clear * - hh hklt
      omega
    have hpp' : (733 * (2 ^ i * 23 ^ j) - 1).Prime := by simpa [← he] using hpp
    have hs := numeric_733 hi1 hi11 hj3 hklt hpp'
    rw [hs] at he
    exact Or.inl (Nat.succ.inj he)
  · exact Or.inr (by omega)

end OMA.Erdos1052Z23SupplierCutoffs

namespace OMA.Erdos1052Z23With16381

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts master_gen two_pow_of_no_odd_prime one_add_le_B)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5 far_step table_close kk_le)
open OMA.Erdos1052Z23Requires4231 (largeCasePrimes)
open OMA.Erdos1052Z23Suppliers
  (next_supplier_lower_bounds supplier_8461_sharp_cases supplier_3113647_lower
    supplier_1083007_lower supplier_524287_cases supplier_823_cases supplier_1685503_lower
    supplier_1048573_lower supplier_733_cases supplier_733_without_775513
    supplier_1083391_sharp supplier_1685503_sharp)
open OMA.Erdos1052Z23SupplierCutoffs (supplier_775513_minimum not_prime_of_factor)
open OMA.Erdos1052Z23BothExtensions
  (additional_prime_bounds_after_branches mersenneExceptions leafExceptions leafTailThroughFive
    mersenne_product_sharp zleaf_product_through_five)

private inductive WeightTable
  | without524287
  | without1048573
  | without775513
  | without1048573And775513
  | without1083007And775513
  | without1083391
  | without1048573With775513
  | only775513OfTriple
  | only1048573OfTriple
  | only1083391OfTriple

private def b775513 : ℚ := (775514 / 775513) * (6204104 / 6204102)
private def b733 (table : WeightTable) : ℚ :=
  (734 / 733) * (match table with
    | .without775513 | .without1048573And775513 | .without1083007And775513
    | .only1048573OfTriple | .only1083391OfTriple => 4315904 / 4315902
    | _ => b775513)
private def b1083391 : ℚ := (1083392 / 1083391) * (34668512 / 34668510)
private def b1685503 : ℚ := (1685504 / 1685503) * (862977536 / 862977534)
private def b823 : ℚ := (824 / 823) * b1685503
private def b103 : ℚ := (104 / 103) * b823
private def b13 : ℚ := (14 / 13) * b103
private def b7 : ℚ := (8 / 7) * b13
private def b367 (table : WeightTable) : ℚ := (368 / 367) * b733 table
private def b16381 : ℚ := (16382 / 16381) * (33548288 / 33548286)
private def b8191 : ℚ := (8192 / 8191) * b16381
private def b1083007 : ℚ := (1083008 / 1083007) * (19494126 / 19494124)
private def b3113647 : ℚ := (3113648 / 3113647) * (286455524 / 286455522)
private def b8461 (table : WeightTable) : ℚ :=
  (8462 / 8461) * (match table with
    | .without524287 | .only775513OfTriple | .only1048573OfTriple | .only1083391OfTriple => b1083007
    | _ => b3113647)
private def b4231 (table : WeightTable) : ℚ := (4232 / 4231) * b8461 table
private def b1048573 : ℚ := (1048574 / 1048573) * (2147477504 / 2147477502)
private def b524287 (table : WeightTable) : ℚ :=
  (524288 / 524287) * (match table with
    | .without775513 | .without1083007And775513 | .without1083391 | .only1048573OfTriple => b1048573
    | _ => 16777184 / 16777182)

private def baseExcluded : Finset ℕ := {31, 127, 1471, 16921, 16927, 94207, 131071, 194671}

private def excluded : WeightTable → Finset ℕ
  | .without524287 => insert 524287 baseExcluded
  | .without1048573 => insert 1083391 (insert 1048573 (insert 1083007 baseExcluded))
  | .without775513 => insert 1083391 (insert 775513 (insert 1083007 baseExcluded))
  | .without1048573And775513 => insert 1048573 (insert 775513 (insert 1083007 baseExcluded))
  | .without1083007And775513 => insert 775513 (insert 1083007 baseExcluded)
  | .without1083391 => insert 1083391 (insert 1083007 baseExcluded)
  | .without1048573With775513 => insert 1048573 (insert 1083007 baseExcluded)
  | .only775513OfTriple => insert 1083391 (insert 1048573 baseExcluded)
  | .only1048573OfTriple => insert 1083391 (insert 775513 baseExcluded)
  | .only1083391OfTriple => insert 1048573 (insert 775513 baseExcluded)

private def weight (table : WeightTable) (p : ℕ) : ℚ :=
  if p ∈ excluded table then 1 else if p = 3 then 8 / 5 else if p = 5 then 6 / 5 else
  if p = 7 then b7 else if p = 13 then b13 else if p = 103 then b103 else
  if p = 367 then b367 table else if p = 733 then b733 table else if p = 823 then b823 else
  if p = 4231 then b4231 table else if p = 8461 then b8461 table else if p = 8191 then b8191 else
  if p = 16381 then b16381 else if p = 1083007 then b1083007 else
  if p = 775513 then b775513 else if p = 1083391 then b1083391 else
  if p = 1685503 then b1685503 else if p = 524287 then b524287 table else
  if p = 1048573 then b1048573 else if p = 3113647 then b3113647 else
    ((p : ℚ) + 1) / ((p : ℚ) - 1)

set_option maxHeartbeats 2000000 in
private theorem weight_bounds (table : WeightTable) {p : ℕ} (hp : 2 ≤ p) (he : p ∉ excluded table) :
    1 + 1 / (p : ℚ) ≤ weight table p ∧ weight table p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  let special : Finset ℕ :=
    {3, 5, 7, 13, 103, 367, 733, 823, 4231, 8461, 8191, 16381, 1083007, 775513, 1083391, 1685503, 524287, 1048573, 3113647}
  by_cases hs : p ∈ special
  · simp only [special, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl <;> cases table <;>
      first
      | exact (he (by decide)).elim
      | norm_num [weight, excluded, baseExcluded, b7, b13, b103, b367, b733, b823, b1685503,
          b4231, b8461, b3113647, b8191, b16381, b1083007, b1083391, b775513, b524287, b1048573]
  simp only [special, Finset.mem_insert, Finset.mem_singleton, not_or] at hs
  rcases hs with ⟨h3, h5, h7, h13, h103, h367, h733, h823, h4231, h8461, h8191, h16381,
    h1083007, h775513, h1083391, h1685503, h524287, h1048573, h3113647⟩
  simp only [weight, if_neg he, if_neg h3, if_neg h5, if_neg h7, if_neg h13, if_neg h103,
    if_neg h367, if_neg h733, if_neg h823, if_neg h4231, if_neg h8461, if_neg h8191, if_neg h16381,
    if_neg h1083007, if_neg h775513, if_neg h1083391, if_neg h1685503, if_neg h524287, if_neg h1048573, if_neg h3113647]
  exact ⟨one_add_le_B hp, le_rfl⟩

private def mersenneCap (table : WeightTable) : ℚ :=
  (∏ p ∈ mersenneExceptions, weight table p) * (536870912 / 536870911)
private def leafCap (table : WeightTable) : ℚ :=
  (∏ p ∈ leafExceptions, weight table p) * leafTailThroughFive

private theorem cap_certificate (table : WeightTable) :
    (1 + 1 / (2 : ℚ) ^ 26) * (((1 + 23 ^ 32 : ℕ) : ℚ) / ((23 ^ 32 : ℕ) : ℚ)) *
      (mersenneCap table * leafCap table) < 2 := by
  cases table <;>
    norm_num [mersenneCap, leafCap, mersenneExceptions, leafExceptions, Finset.prod_insert,
      Finset.prod_singleton, leafTailThroughFive, weight, excluded, baseExcluded, b7, b13, b103, b823, b1685503,
      b367, b733, b775513, b4231, b8461, b3113647, b8191, b16381, b1083007, b1083391, b524287, b1048573]

/-- Every odd prime supplying 1083391 is at least 13000691. -/
theorem supplier_1083391_lower {p : ℕ} (hpp : p.Prime) (hp2 : p ≠ 2)
    (hd : 1083391 ∣ p + 1) : 13000691 ≤ p := by
  by_contra! hlt
  obtain ⟨k, hk⟩ := hd
  have hpodd := hpp.eq_two_or_odd.resolve_left hp2
  have hpEven : 2 ∣ p + 1 := by clear * - hpodd; omega
  have hkEven := (Nat.prime_two.dvd_mul.mp (hk ▸ hpEven)).resolve_left (by decide)
  have hkpos : 0 < k := by
    by_contra! h0
    simp [Nat.eq_zero_of_le_zero h0] at hk
  have hmul : 1083391 * k < 1083391 * 12 := by
    rw [← hk]
    exact Nat.succ_lt_succ hlt
  have hklt := Nat.lt_of_mul_lt_mul_left hmul
  have hkcases : k = 2 ∨ k = 4 ∨ k = 6 ∨ k = 8 ∨ k = 10 := by
    clear * - hkEven hkpos hklt
    omega
  have hpp' : (1083391 * k - 1).Prime := by simpa [← hk] using hpp
  rcases hkcases with rfl | rfl | rfl | rfl | rfl
  · exact not_prime_of_factor (d := 61) (by decide) (by decide) (by decide) hpp'
  · exact not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hpp'
  · exact not_prime_of_factor (d := 5) (by decide) (by decide) (by decide) hpp'
  · exact not_prime_of_factor (d := 7) (by decide) (by decide) (by decide) hpp'
  · exact not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hpp'

set_option maxHeartbeats 5000000 in
private theorem weighted_balance_excluded (table : WeightTable) {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e) (hS : largeCasePrimes ⊆ P)
    (h8191P : 8191 ∈ P) (h8461P : 8461 ∈ P) (h16381P : 16381 ∈ P) :
    (∀ p ∈ P, p ∉ excluded table) → False := by
  classical
  intro hEx
  have hz : Nat.Prime 23 := by norm_num
  obtain ⟨_, _, h5no, h3src⟩ := setup5 hP hz (by decide) E hm4
  have hK : ∀ c : ℕ, c.Prime → c ∣ 23 ^ e → c ∈ ({23} : Finset ℕ) := fun c hc hd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨_, F2, F3, _, _, _, _, _⟩ := facts hP hK E
  have hcut := (additional_prime_bounds_after_branches hP E hS h8191P h8461P).1 h16381P
  have hm26 : 26 ≤ m := by
    by_contra! hlt
    have h22 : m = 22 := by omega
    have h397 : 397 ∈ P := F2 397 (by norm_num) (by decide) (by decide) (h22 ▸ (by decide : 397 ∣ 2 ^ 22 + 1))
    exact (by decide : ¬ 169430 ≤ 397) (hcut 397 h397 (by decide))
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ weight table p ∧
      weight table p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) :=
    fun p hp => weight_bounds table (hP p hp).1.two_le (hEx p hp)
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({23} : Finset ℕ) → q ∣ p + 1 → c ≤ q) →
      weight table c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) →
      (1 + 1 / (c : ℚ)) * weight table p ≤ weight table c := by
    intro p hp c hc hd _ hne
    have hwp := (hBd p hp).2
    by_cases h3 : c = 3
    · subst c
      rw [h3src p hp hd]
      cases table <;> norm_num [weight, excluded, baseExcluded]
    by_cases h5 : c = 5
    · subst c
      exact (h5no p hp hd).elim
    by_cases h7 : c = 7
    · subst c
      rw [F3 7 (by decide) (by decide) (by decide) p hp 13 (hS (by decide)) hd (by decide)]
      cases table <;> norm_num [weight, excluded, baseExcluded, b7]
    by_cases h13 : c = 13
    · subst c
      rw [F3 13 (by decide) (by decide) (by decide) p hp 103 (hS (by decide)) hd (by decide)]
      cases table <;> norm_num [weight, excluded, baseExcluded, b13]
    by_cases h103 : c = 103
    · subst c
      rw [F3 103 (by norm_num) (by decide) (by decide) p hp 823 (hS (by decide)) hd (by decide)]
      cases table <;> norm_num [weight, excluded, baseExcluded, b103]
    by_cases h367 : c = 367
    · subst c
      rw [F3 367 (by norm_num) (by decide) (by decide) p hp 733 (hS (by decide)) hd (by decide)]
      cases table <;> norm_num [weight, excluded, baseExcluded, b367]
    by_cases h733 : c = 733
    · subst c
      cases table with
      | without524287 | without1048573 | without1083391 | without1048573With775513 | only775513OfTriple =>
        rcases supplier_733_cases hP E hm4 hS hp hd with rfl | hfar
        · norm_num [weight, excluded, baseExcluded, b733]
        · exact far_step (c := 733) (N := 3102055) (by decide) hfar hwp
            (by norm_num [weight, excluded, baseExcluded, b733, b775513])
      | without775513 | without1048573And775513 | without1083007And775513
      | only1048573OfTriple | only1083391OfTriple =>
        have hfar := supplier_733_without_775513 hP E hm4 hS hp
          (fun h => hEx 775513 h (by decide)) hd
        exact far_step (c := 733) (N := 4315903) (by decide) hfar hwp
          (by norm_num [weight, excluded, baseExcluded, b733])
    by_cases h775513 : c = 775513
    · subst c
      have hfar := supplier_775513_minimum (hP p hp).1 (hP p hp).2 hd
      cases table <;> first
        | exact (hEx 775513 hc (by decide)).elim
        | exact far_step (c := 775513) (N := 6204103) (by decide) hfar hwp
            (by norm_num [weight, excluded, baseExcluded, b775513])
    by_cases h823 : c = 823
    · subst c
      rcases supplier_823_cases hP E hm4 hS hp hd with rfl | hfar
      · cases table <;> norm_num [weight, excluded, baseExcluded, b823, b1685503]
      · exact far_step (c := 823) (N := 3371007) (by decide) hfar hwp
          (by cases table <;> norm_num [weight, excluded, baseExcluded, b823, b1685503])
    by_cases h1685503 : c = 1685503
    · subst c
      have hfar := supplier_1685503_sharp hP E hm4 hS hp hd
      exact far_step (c := 1685503) (N := 862977535) (by decide) hfar hwp
        (by cases table <;> norm_num [weight, excluded, baseExcluded, b1685503])
    by_cases h4231 : c = 4231
    · subst c
      rw [F3 4231 (by norm_num) (by decide) (by decide) p hp 8461 h8461P hd (by decide)]
      cases table <;> norm_num [weight, excluded, baseExcluded, b4231]
    by_cases h8191 : c = 8191
    · subst c
      rw [F3 8191 (by norm_num) (by decide) (by decide) p hp 16381 h16381P hd (by decide)]
      cases table <;> norm_num [weight, excluded, baseExcluded, b8191]
    by_cases h8461 : c = 8461
    · subst c
      rcases supplier_8461_sharp_cases hP E hm4 hS hp hd with rfl | rfl | rfl | hfar
      · exact (hEx 16921 hp (by cases table <;> decide)).elim
      · cases table <;> first
          | exact (hEx 1083007 hp (by decide)).elim
          | norm_num [weight, excluded, baseExcluded, b8461, b3113647]
      · cases table <;> norm_num [weight, excluded, baseExcluded, b8461, b3113647, b1083007]
      · exact far_step (c := 8461) (N := 8951737) (by decide) hfar hwp
          (by cases table <;> norm_num [weight, excluded, baseExcluded, b8461, b3113647, b1083007])
    by_cases h3113647 : c = 3113647
    · subst c
      have hfar := supplier_3113647_lower hP E hm4 hS hp hd
      exact far_step (c := 3113647) (N := 286455523) (by decide) hfar hwp
        (by cases table <;> norm_num [weight, excluded, baseExcluded, b3113647])
    by_cases h16381 : c = 16381
    · subst c
      have hlow := next_supplier_lower_bounds hP E hm4 hS hp (Or.inl rfl) hd
      exact far_step (c := 16381) (N := 33548287) (by decide) (by simpa using hlow) hwp
        (by cases table <;> norm_num [weight, excluded, baseExcluded, b16381])
    by_cases h1083007 : c = 1083007
    · subst c
      have hfar := supplier_1083007_lower (hP p hp).1 (hP p hp).2 hd
      cases table <;> first
        | exact (hEx 1083007 hc (by decide)).elim
        | exact far_step (c := 1083007) (N := 19494125) (by decide) hfar hwp
            (by norm_num [weight, excluded, baseExcluded, b1083007])
    by_cases h1083391 : c = 1083391
    · subst c
      have hfar := supplier_1083391_sharp hP E hm4 hS hp hd
      cases table <;> first
        | exact (hEx 1083391 hc (by decide)).elim
        | exact far_step (c := 1083391) (N := 34668511) (by decide) hfar hwp
            (by norm_num [weight, excluded, baseExcluded, b1083391])
    by_cases h524287 : c = 524287
    · subst c
      rcases supplier_524287_cases hP E hm4 hS hp hd with rfl | hfar
      · cases table <;> first
          | exact (hEx 524287 hc (by decide)).elim
          | exact (hEx 1048573 hp (by decide)).elim
          | norm_num [weight, excluded, baseExcluded, b524287]
      · cases table <;> first
          | exact (hEx 524287 hc (by decide)).elim
          | exact far_step (c := 524287) (N := 16777183) (by decide) hfar hwp
              (by norm_num [weight, excluded, baseExcluded, b524287, b1048573])
    by_cases h1048573 : c = 1048573
    · subst c
      have hfar := supplier_1048573_lower hP E hm4 hS hp hd
      cases table <;> first
        | exact (hEx 1048573 hc (by decide)).elim
        | exact far_step (c := 1048573) (N := 2147477503) (by decide) hfar hwp
            (by norm_num [weight, excluded, baseExcluded, b1048573])
    exact (hne (by simp [weight, hEx c hc, h3, h5, h7, h13, h103, h367, h733, h823,
      h4231, h8461, h8191, h16381, h1083007, h775513, h1083391, h1685503, h524287, h1048573, h3113647])).elim
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen hP hK (by positivity) E (weight table) hBd h4
  have hL := fun x hx => hP x (hLP hx)
  have hf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 23 :=
    fun x hx c hc h2 hd => Finset.mem_singleton.mp (hLleaf x hx c hc h2 hd)
  have hβ : ∀ x ∈ L, 1 ≤ weight table x ∧ weight table x ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := by
    intro x hx
    obtain ⟨h1,h2⟩ := hBd x (hLP hx)
    have hk : (0 : ℚ) ≤ 1 / (x : ℚ) := by positivity
    exact ⟨(le_add_of_nonneg_right hk).trans h1, h2⟩
  have hMD : ∀ x ∈ mersenneExceptions, 1 ≤ weight table x := by
    intro x hx
    simp only [mersenneExceptions, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      cases table <;> norm_num [weight, excluded, baseExcluded, b7, b13, b103, b823, b1685503,
        b8191, b16381, b524287, b1048573]
  have hZD : ∀ x ∈ leafExceptions, 1 ≤ weight table x := by
    intro x hx
    simp only [leafExceptions, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      cases table <;> norm_num [weight, excluded, baseExcluded, b367, b733, b4231, b8461, b3113647,
        b1083007, b1083391, b775513]
  have hM : ∏ x ∈ L.filter (fun x => ¬ 23 ∣ x + 1), weight table x ≤ mersenneCap table := by
    apply mersenne_product_sharp
    · intro x hx
      exact (hL x (Finset.mem_filter.mp hx).1).1
    · intro x hx
      obtain ⟨hxL, hnx⟩ := Finset.mem_filter.mp hx
      exact two_pow_of_no_odd_prime (fun c hc h2 hd => hnx (hf x hxL c hc h2 hd ▸ hd))
    · intro x hx
      exact hβ x (Finset.mem_filter.mp hx).1
    · exact hMD
  have hZ : ∏ x ∈ L.filter (fun x => 23 ∣ x + 1), weight table x ≤ leafCap table := by
    apply zleaf_product_through_five
    · intro x hx
      exact hL x (Finset.mem_filter.mp hx).1
    · intro x hx
      obtain ⟨hxL, hxz⟩ := Finset.mem_filter.mp hx
      exact ⟨hxz, hf x hxL⟩
    · intro x hx
      exact hβ x (Finset.mem_filter.mp hx).1
    · exact hZD
  have hM0 : 0 ≤ mersenneCap table :=
    mul_nonneg (Finset.prod_nonneg fun x hx => zero_le_one.trans (hMD x hx)) (by norm_num)
  have hZ0 : 0 ≤ leafCap table :=
    mul_nonneg (Finset.prod_nonneg fun x hx => zero_le_one.trans (hZD x hx)) (by norm_num [leafTailThroughFive])
  have hX : ∏ x ∈ L, weight table x ≤ mersenneCap table * leafCap table := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 23 ∣ x + 1), mul_comm]
    exact mul_le_mul hM hZ (Finset.prod_nonneg fun x hx =>
      zero_le_one.trans (hβ x (Finset.mem_filter.mp hx).1).1) hM0
  exact table_close (C := mersenneCap table) (Z := leafCap table) hm26
    (hmain.trans (mul_le_mul_of_nonneg_left hX (by positivity))) (by positivity)
    (kk_le (by decide : 1 ≤ (23 : ℕ)) (le_refl 23) he) hM0 hZ0 (le_refl _) (cap_certificate table)

private theorem base_excluded_of_balance {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hS : largeCasePrimes ⊆ P) (h8191 : 8191 ∈ P) (h8461 : 8461 ∈ P)
    (h16381 : 16381 ∈ P) (hn194671 : 194671 ∉ P) :
    ∀ p ∈ P, p ∉ baseExcluded := by
  have hcut := (additional_prime_bounds_after_branches hP E hS h8191 h8461).1 h16381
  intro p hp hex
  simp only [baseExcluded, Finset.mem_insert, Finset.mem_singleton] at hex
  rcases hex with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by decide : ¬ 169430 ≤ 31) (hcut 31 hp (by decide))
  · exact (by decide : ¬ 169430 ≤ 127) (hcut 127 hp (by decide))
  · exact (by decide : ¬ 169430 ≤ 1471) (hcut 1471 hp (by decide))
  · exact (by decide : ¬ 169430 ≤ 16921) (hcut 16921 hp (by decide))
  · exact (by decide : ¬ 169430 ≤ 16927) (hcut 16927 hp (by decide))
  · exact (by decide : ¬ 169430 ≤ 94207) (hcut 94207 hp (by decide))
  · exact (by decide : ¬ 169430 ≤ 131071) (hcut 131071 hp (by decide))
  · exact hn194671 hp

/-- When 16381 occurs in the double-extension branch, 194671 or 524287 is forced. -/
theorem requires_194671_or_524287 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e) (hS : largeCasePrimes ⊆ P)
    (h8191P : 8191 ∈ P) (h8461P : 8461 ∈ P) (h16381P : 16381 ∈ P) :
    194671 ∈ P ∨ 524287 ∈ P := by
  classical
  by_contra! h
  obtain ⟨hn194671, hn524287⟩ := h
  apply weighted_balance_excluded .without524287 hP E hm4 hm he hS h8191P h8461P h16381P
  intro p hp hpbad
  change p ∈ insert 524287 baseExcluded at hpbad
  simp only [Finset.mem_insert] at hpbad
  rcases hpbad with rfl | hpbad
  · exact hn524287 hp
  · exact base_excluded_of_balance hP E hS h8191P h8461P h16381P hn194671 p hp hpbad

/-- A large balance containing 16381 and 524287 must have one of the three further primes. -/
theorem requires_another_prime_with_524287 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e) (hS : largeCasePrimes ⊆ P)
    (h8191P : 8191 ∈ P) (h8461P : 8461 ∈ P) (h16381P : 16381 ∈ P)
    (h524287P : 524287 ∈ P) :
    1083391 ∈ P ∨ 1048573 ∈ P ∨ 1083007 ∈ P := by
  classical
  by_contra! h
  obtain ⟨hn1083391, hn1048573, hn1083007⟩ := h
  have hn194671 : 194671 ∉ P := by
    intro hp
    have hcut := (additional_prime_bounds_after_branches hP E hS h8191P h8461P).2.1 h16381P hp
    exact (by decide : ¬ 1306707 ≤ 524287) (hcut 524287 h524287P (by decide))
  apply weighted_balance_excluded .without1048573 hP E hm4 hm he hS h8191P h8461P h16381P
  intro p hp hpbad
  change p ∈ insert 1083391 (insert 1048573 (insert 1083007 baseExcluded)) at hpbad
  simp only [Finset.mem_insert] at hpbad
  rcases hpbad with rfl | rfl | rfl | hpbad
  · exact hn1083391 hp
  · exact hn1048573 hp
  · exact hn1083007 hp
  · exact base_excluded_of_balance hP E hS h8191P h8461P h16381P hn194671 p hp hpbad

/-- Without 1083391 and 1083007, a large balance with 16381 and 524287 requires 775513. -/
theorem requires_775513_with_524287 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e) (hS : largeCasePrimes ⊆ P)
    (h8191P : 8191 ∈ P) (h8461P : 8461 ∈ P) (h16381P : 16381 ∈ P)
    (h524287P : 524287 ∈ P) (hn1083391 : 1083391 ∉ P) (hn1083007 : 1083007 ∉ P) :
    775513 ∈ P := by
  classical
  by_contra hn775513
  have hn194671 : 194671 ∉ P := by
    intro hp
    have hcut := (additional_prime_bounds_after_branches hP E hS h8191P h8461P).2.1 h16381P hp
    exact (by decide : ¬ 1306707 ≤ 524287) (hcut 524287 h524287P (by decide))
  apply weighted_balance_excluded .without775513 hP E hm4 hm he hS h8191P h8461P h16381P
  intro p hp hpbad
  change p ∈ insert 1083391 (insert 775513 (insert 1083007 baseExcluded)) at hpbad
  simp only [Finset.mem_insert] at hpbad
  rcases hpbad with rfl | rfl | rfl | hpbad
  · exact hn1083391 hp
  · exact hn775513 hp
  · exact hn1083007 hp
  · exact base_excluded_of_balance hP E hS h8191P h8461P h16381P hn194671 p hp hpbad

/-- Without 1048573 and 1083007, a large balance with 16381 and 524287 requires 775513. -/
theorem requires_775513_without_1048573 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e) (hS : largeCasePrimes ⊆ P)
    (h8191P : 8191 ∈ P) (h8461P : 8461 ∈ P) (h16381P : 16381 ∈ P)
    (h524287P : 524287 ∈ P) (hn1048573 : 1048573 ∉ P) (hn1083007 : 1083007 ∉ P) :
    775513 ∈ P := by
  classical
  by_contra hn775513
  have hn194671 : 194671 ∉ P := by
    intro hp
    have hcut := (additional_prime_bounds_after_branches hP E hS h8191P h8461P).2.1 h16381P hp
    exact (by decide : ¬ 1306707 ≤ 524287) (hcut 524287 h524287P (by decide))
  apply weighted_balance_excluded .without1048573And775513 hP E hm4 hm he hS h8191P h8461P h16381P
  intro p hp hpbad
  change p ∈ insert 1048573 (insert 775513 (insert 1083007 baseExcluded)) at hpbad
  simp only [Finset.mem_insert] at hpbad
  rcases hpbad with rfl | rfl | rfl | hpbad
  · exact hn1048573 hp
  · exact hn775513 hp
  · exact hn1083007 hp
  · exact base_excluded_of_balance hP E hS h8191P h8461P h16381P hn194671 p hp hpbad

/-- With 16381 and 524287 present, 775513 is forced when 1083007 is absent. -/
theorem requires_775513_without_1083007 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e) (hS : largeCasePrimes ⊆ P)
    (h8191P : 8191 ∈ P) (h8461P : 8461 ∈ P) (h16381P : 16381 ∈ P)
    (h524287P : 524287 ∈ P) (hn1083007 : 1083007 ∉ P) :
    775513 ∈ P := by
  classical
  by_contra hn775513
  have hn194671 : 194671 ∉ P := by
    intro hp
    have hcut := (additional_prime_bounds_after_branches hP E hS h8191P h8461P).2.1 h16381P hp
    exact (by decide : ¬ 1306707 ≤ 524287) (hcut 524287 h524287P (by decide))
  apply weighted_balance_excluded .without1083007And775513 hP E hm4 hm he hS h8191P h8461P h16381P
  intro p hp hpbad
  change p ∈ insert 775513 (insert 1083007 baseExcluded) at hpbad
  simp only [Finset.mem_insert] at hpbad
  rcases hpbad with rfl | rfl | hpbad
  · exact hn775513 hp
  · exact hn1083007 hp
  · exact base_excluded_of_balance hP E hS h8191P h8461P h16381P hn194671 p hp hpbad

/-- Without 1083007, the extension by 524287 forces all three additional primes. -/
theorem requires_triple_without_1083007 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e) (hS : largeCasePrimes ⊆ P)
    (h8191P : 8191 ∈ P) (h8461P : 8461 ∈ P) (h16381P : 16381 ∈ P)
    (h524287P : 524287 ∈ P) (hn1083007 : 1083007 ∉ P) :
    775513 ∈ P ∧ 1083391 ∈ P ∧ 1048573 ∈ P := by
  classical
  have hn194671 : 194671 ∉ P := by
    intro hp
    have hcut := (additional_prime_bounds_after_branches hP E hS h8191P h8461P).2.1 h16381P hp
    exact (by decide : ¬ 1306707 ≤ 524287) (hcut 524287 h524287P (by decide))
  have hbase := base_excluded_of_balance hP E hS h8191P h8461P h16381P hn194671
  refine ⟨requires_775513_without_1083007 hP E hm4 hm he hS h8191P h8461P h16381P
    h524287P hn1083007, ?_, ?_⟩
  · by_contra hn1083391
    apply weighted_balance_excluded .without1083391 hP E hm4 hm he hS h8191P h8461P h16381P
    intro p hp hpbad
    change p ∈ insert 1083391 (insert 1083007 baseExcluded) at hpbad
    simp only [Finset.mem_insert] at hpbad
    rcases hpbad with rfl | rfl | hpbad
    · exact hn1083391 hp
    · exact hn1083007 hp
    · exact hbase p hp hpbad
  · by_contra hn1048573
    apply weighted_balance_excluded .without1048573With775513 hP E hm4 hm he hS h8191P h8461P h16381P
    intro p hp hpbad
    change p ∈ insert 1048573 (insert 1083007 baseExcluded) at hpbad
    simp only [Finset.mem_insert] at hpbad
    rcases hpbad with rfl | rfl | hpbad
    · exact hn1048573 hp
    · exact hn1083007 hp
    · exact hbase p hp hpbad

/-- If 1083007 is absent, at least two of 1083391, 1048573 and 775513 must occur. -/
theorem requires_pair_with_524287 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e) (hS : largeCasePrimes ⊆ P)
    (h8191P : 8191 ∈ P) (h8461P : 8461 ∈ P) (h16381P : 16381 ∈ P)
    (h524287P : 524287 ∈ P) (hn1083007 : 1083007 ∉ P) :
    (1083391 ∈ P ∧ 1048573 ∈ P) ∨ (1083391 ∈ P ∧ 775513 ∈ P) ∨
      (1048573 ∈ P ∧ 775513 ∈ P) := by
  by_cases h1083391 : 1083391 ∈ P
  · by_cases h1048573 : 1048573 ∈ P
    · exact Or.inl ⟨h1083391, h1048573⟩
    · exact Or.inr (Or.inl ⟨h1083391, requires_775513_without_1048573 hP E hm4 hm he hS
        h8191P h8461P h16381P h524287P h1048573 hn1083007⟩)
  have h1048573 :=
    ((requires_another_prime_with_524287 hP E hm4 hm he hS h8191P h8461P h16381P
      h524287P).resolve_left h1083391).resolve_right hn1083007
  exact Or.inr (Or.inr ⟨h1048573, requires_775513_with_524287 hP E hm4 hm he hS
    h8191P h8461P h16381P h524287P h1083391 hn1083007⟩)

/-- The extension by 524287 requires at least two of the three primes,
even if 1083007 is present. -/
theorem requires_pair_including_1083007_branch {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e) (hS : largeCasePrimes ⊆ P)
    (h8191P : 8191 ∈ P) (h8461P : 8461 ∈ P) (h16381P : 16381 ∈ P)
    (h524287P : 524287 ∈ P) :
    (1083391 ∈ P ∧ 1048573 ∈ P) ∨ (1083391 ∈ P ∧ 775513 ∈ P) ∨
      (1048573 ∈ P ∧ 775513 ∈ P) := by
  classical
  have hn194671 : 194671 ∉ P := by
    intro hp
    have hcut := (additional_prime_bounds_after_branches hP E hS h8191P h8461P).2.1 h16381P hp
    exact (by decide : ¬ 1306707 ≤ 524287) (hcut 524287 h524287P (by decide))
  have hbase := base_excluded_of_balance hP E hS h8191P h8461P h16381P hn194671
  by_cases h1083391 : 1083391 ∈ P
  · by_cases h1048573 : 1048573 ∈ P
    · exact Or.inl ⟨h1083391, h1048573⟩
    · by_cases h775513 : 775513 ∈ P
      · exact Or.inr (Or.inl ⟨h1083391, h775513⟩)
      · exfalso
        apply weighted_balance_excluded .only1083391OfTriple hP E hm4 hm he hS h8191P h8461P h16381P
        intro p hp hpbad
        change p ∈ insert 1048573 (insert 775513 baseExcluded) at hpbad
        simp only [Finset.mem_insert] at hpbad
        rcases hpbad with rfl | rfl | hpbad
        · exact h1048573 hp
        · exact h775513 hp
        · exact hbase p hp hpbad
  have h1048573 : 1048573 ∈ P := by
    by_contra hno
    apply weighted_balance_excluded .only775513OfTriple hP E hm4 hm he hS h8191P h8461P h16381P
    intro p hp hpbad
    change p ∈ insert 1083391 (insert 1048573 baseExcluded) at hpbad
    simp only [Finset.mem_insert] at hpbad
    rcases hpbad with rfl | rfl | hpbad
    · exact h1083391 hp
    · exact hno hp
    · exact hbase p hp hpbad
  refine Or.inr (Or.inr ⟨h1048573, ?_⟩)
  by_contra hno
  apply weighted_balance_excluded .only1048573OfTriple hP E hm4 hm he hS h8191P h8461P h16381P
  intro p hp hpbad
  change p ∈ insert 1083391 (insert 775513 baseExcluded) at hpbad
  simp only [Finset.mem_insert] at hpbad
  rcases hpbad with rfl | rfl | hpbad
  · exact h1083391 hp
  · exact hno hp
  · exact hbase p hp hpbad

/-- The original three-candidate consequence follows from the sharper two-candidate bound. -/
theorem requires_one_more_divisor {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e) (hS : largeCasePrimes ⊆ P)
    (h8191P : 8191 ∈ P) (h8461P : 8461 ∈ P) (h16381P : 16381 ∈ P) :
    194671 ∈ P ∨ 524287 ∈ P ∨ 1083391 ∈ P := by
  rcases requires_194671_or_524287 hP E hm4 hm he hS h8191P h8461P h16381P with hq | hr
  · exact Or.inl hq
  · exact Or.inr (Or.inl hr)

end OMA.Erdos1052Z23With16381

/-!
# Suppliers in the H2 case with 16921

The lower product of the known simple primes makes every other
simple prime at least 127385. This restricts the small multipliers
in the simple suppliers of 8191 and 16921.
-/

namespace OMA.Erdos1052Z23With16921

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts two_pow_of_no_odd_prime two_pow_mul_pow_of_odd_primes_eq)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)
open OMA.Erdos1052Z23Requires4231 (largeCasePrimes extension_prime_bounds)
open OMA.Erdos1052Z23BothExtensions (doubleCore additional_prime_bounds_after_branches)
open OMA.Erdos1052Z23Suppliers (lower_bounds_for_simple_suppliers)
open OMA.Erdos1052Z83 (lower_prod_cutoff)

def coreWith16921 : Finset ℕ := insert 16921 doubleCore

private def exceptionalMultipliers : Finset ℕ :=
  {1466, 2932, 5864, 11728, 1646, 3292, 6584, 13168}

private theorem even_multiple_ge_double {q k : ℕ}
    (hq : ¬ 2 ∣ q) (hk : 2 ∣ k) (hkpos : 0 < k) (hd : q ∣ k) : q * 2 ≤ k := by
  obtain ⟨t, ht⟩ := hd
  have ht2 := (Nat.prime_two.dvd_mul.mp (ht ▸ hk)).resolve_left hq
  have htpos : 0 < t := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at ht
    omega
  rw [ht]
  exact Nat.mul_le_mul_left q (Nat.le_of_dvd htpos ht2)

set_option maxHeartbeats 1800000 in
private theorem multiplier_shape {m e p q k : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ r ∈ P, r)
    (hm : m % 4 = 2) (hS : largeCasePrimes ⊆ P)
    (h8191 : 8191 ∈ P) (h8461 : 8461 ∈ P) (h16921 : 16921 ∈ P)
    (hp : p ∈ P) (hpBig : 16921 < p) (hk : p + 1 = q * k) (hkpos : 0 < k)
    (hkEven : 2 ∣ k) (hklt : k < 16928) (hn8191 : ¬ 8191 ∣ k) :
    (∃ i j, 1 ≤ i ∧ k = 2 ^ i * 23 ^ j) ∨ k ∈ exceptionalMultipliers := by
  have hz : Nat.Prime 23 := by norm_num
  have hK : ∀ r : ℕ, r.Prime → r ∣ 23 ^ e → r ∈ ({23} : Finset ℕ) :=
    fun r hr hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hr hz).mp (hr.dvd_of_dvd_pow hd))
  obtain ⟨F1, _, F3, _, _, _, _, _⟩ := facts hP hK E
  obtain ⟨_, _, h5no, h3src⟩ := setup5 hP hz (by decide) E hm
  have hB := (extension_prime_bounds hP E hS h8191 h8461).1 h16921
  have hallowed (r : ℕ) (hr : r.Prime) (hr2 : r ≠ 2) (hrk : r ∣ k) :
      r = 23 ∨ r = 733 ∨ r = 823 := by
    by_cases hrz : r = 23
    · exact Or.inl hrz
    have hd : r ∣ p + 1 := hk.symm ▸ hrk.mul_left q
    have hrP := F1 r hr hr2 (Finset.notMem_singleton.mpr hrz) p hp hd
    have hrT : r ∈ coreWith16921 := by
      by_contra h
      have h1 := hB r hrP h
      have h2 := Nat.le_of_dvd hkpos hrk
      omega
    simp only [coreWith16921, doubleCore, largeCasePrimes, Finset.mem_insert, Finset.mem_singleton] at hrT
    rcases hrT with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have h := even_multiple_ge_double (by decide) hkEven hkpos hrk
      exact ((not_le_of_gt hklt) ((by decide : 16928 ≤ 16921 * 2).trans h)).elim
    · exact (hn8191 hrk).elim
    · have h := F3 8461 hr hr2 (by decide) p hp 16921 h16921 hd (by decide)
      exact (hpBig.ne' h).elim
    · have h := h3src p hp hd
      clear * - hpBig h
      omega
    · exact (h5no p hp hd).elim
    · have h := F3 7 hr hr2 (by decide) p hp 13 (hS (by decide)) hd (by decide)
      clear * - hpBig h
      omega
    · have h := F3 13 hr hr2 (by decide) p hp 103 (hS (by decide)) hd (by decide)
      clear * - hpBig h
      omega
    · have h := F3 103 hr hr2 (by decide) p hp 823 (hS (by decide)) hd (by decide)
      clear * - hpBig h
      omega
    · have h := F3 367 hr hr2 (by decide) p hp 733 (hS (by decide)) hd (by decide)
      clear * - hpBig h
      omega
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · have h := F3 4231 hr hr2 (by decide) p hp 8461 h8461 hd (by decide)
      clear * - hpBig h
      omega
  have hspecial {r : ℕ} (hr : r = 733 ∨ r = 823) (hrk : r ∣ k) :
      k ∈ exceptionalMultipliers := by
    have hrge : 733 ≤ r := by omega
    have hrodd : ¬ 2 ∣ r := by rcases hr with rfl | rfl <;> decide
    obtain ⟨u, hu⟩ := hrk
    have huPos : 0 < u := by
      by_contra! h
      simp [Nat.eq_zero_of_le_zero h] at hu
      omega
    have huEven := (Nat.prime_two.dvd_mul.mp (hu ▸ hkEven)).resolve_left hrodd
    have huLt : u < 24 := by
      by_contra! h
      have hh : 733 * 24 ≤ k := calc
        733 * 24 ≤ r * u := Nat.mul_le_mul hrge h
        _ = k := hu.symm
      omega
    obtain ⟨i, hi⟩ := two_pow_of_no_odd_prime (M := u) (fun s hs hs2 hd => by
      have hh := hallowed s hs hs2 (hu.symm ▸ hd.mul_left r)
      have hsu := Nat.le_of_dvd huPos hd
      rcases hh with rfl | rfl | rfl
      · have h := even_multiple_ge_double (by decide) huEven huPos hd
        omega
      · omega
      · omega)
    have hi1 : 1 ≤ i := by
      by_contra! h
      have hi0 : i = 0 := by omega
      simp [hi, hi0] at huEven
    have hi5 : i < 5 := by
      by_contra! h
      have hpow := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) h
      rw [← hi] at hpow
      norm_num at hpow
      omega
    rw [hu, hi]
    rcases hr with rfl | rfl <;> interval_cases i <;> decide
  by_cases h733 : 733 ∣ k
  · exact Or.inr (hspecial (Or.inl rfl) h733)
  by_cases h823 : 823 ∣ k
  · exact Or.inr (hspecial (Or.inr rfl) h823)
  left
  obtain ⟨i, j, hij⟩ := two_pow_mul_pow_of_odd_primes_eq (M := k) (z := 23) (by omega)
    (fun r hr hr2 hrk => (hallowed r hr hr2 hrk).resolve_right
      (by rintro (rfl | rfl); exact h733 hrk; exact h823 hrk))
  refine ⟨i, j, ?_, hij⟩
  by_contra! hi
  have hi0 : i = 0 := by omega
  rw [hi0, pow_zero, one_mul] at hij
  have hjOdd : (23 ^ j : ℕ) % 2 = 1 := by rw [Nat.pow_mod]; norm_num
  omega

private theorem small_power_factors {B I J : ℕ} {S : Finset ℕ} {k : ℕ}
    (hk : k < B) (hI : B ≤ 2 ^ I) (hJ : B ≤ 23 ^ J)
    (hdata : ∀ i j, 1 ≤ i → i < I → j < J → 2 ^ i * 23 ^ j < B →
      2 ^ i * 23 ^ j ∈ S)
    (hf : ∃ i j, 1 ≤ i ∧ k = 2 ^ i * 23 ^ j) : k ∈ S := by
  obtain ⟨i, j, hi, rfl⟩ := hf
  have h2pos : 1 ≤ (2 : ℕ) ^ i := Nat.succ_le_of_lt (pow_pos (by decide) _)
  have h23pos : 1 ≤ (23 : ℕ) ^ j := Nat.succ_le_of_lt (pow_pos (by decide) _)
  have hi' : i < I := by
    by_contra! h
    have hu := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) h) h23pos
    omega
  have hj' : j < J := by
    by_contra! h
    have hu := Nat.mul_le_mul h2pos (Nat.pow_le_pow_right (by decide : 0 < (23 : ℕ)) h)
    omega
  exact hdata i j hi hi' hj' hk

private theorem not_prime_of_factor {p d : ℕ}
    (hd1 : 1 < d) (hdp : d < p) (hd : d ∣ p) : ¬ p.Prime := by
  intro hp
  rcases (Nat.dvd_prime hp).mp hd with h | h
  · exact (ne_of_gt hd1) h
  · exact (ne_of_lt hdp) h

private def multipliers16921 : Finset ℕ := {2, 4, 8, 16, 32, 46, 64, 92, 128, 184, 256, 368, 512, 736, 1024, 1058, 1466, 1472, 1646, 2048, 2116, 2932, 2944, 3292, 4096, 4232, 5864, 5888, 6584}

private theorem candidate_multipliers_16921 {k : ℕ} (hk : k ∈ multipliers16921)
    (hp : (16921 * k - 1).Prime) : k = 8 := by
  simp only [multipliers16921, Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (not_prime_of_factor (d := 43) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hp).elim
  · decide
  · exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 7) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 11) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 23) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 7) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 13) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 13) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 5) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 101) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 5) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 7) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 7) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 181) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 2383) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 7) (by decide) (by decide) (by decide) hp).elim

private def multipliers8191 : Finset ℕ := {2, 4, 8, 16, 32, 46, 64, 92, 128, 184, 256, 368, 512, 736, 1024, 1058, 1466, 1472, 1646, 2048, 2116, 2932, 2944, 3292, 4096, 4232, 5864, 5888, 6584, 8192, 8464, 11728, 11776, 13168, 16384}

private theorem candidate_multipliers_8191 {k : ℕ} (hk : k ∈ multipliers8191)
    (hp : (8191 * k - 1).Prime) : k = 2 ∨ k = 32 ∨ k = 128 := by
  simp only [multipliers8191, Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 7) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hp).elim
  · decide
  · exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 7) (by decide) (by decide) (by decide) hp).elim
  · decide
  · exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 17) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 7) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 7) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 5) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 769) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 5) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 1531) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 11) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 13) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 7) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 19) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 11) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hp).elim

private theorem odd_prime_multiplier {p q : ℕ} (hpp : p.Prime) (hp2 : p ≠ 2)
    (hq : ¬ 2 ∣ q) (hd : q ∣ p + 1) : ∃ k, p + 1 = q * k ∧ 0 < k ∧ 2 ∣ k := by
  obtain ⟨k, hk⟩ := hd
  have hkpos : 0 < k := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at hk
  have hpOdd := hpp.eq_two_or_odd.resolve_left hp2
  have hpEven : 2 ∣ p + 1 := by
    clear * - hpOdd
    omega
  exact ⟨k, hk, hkpos, (Nat.prime_two.dvd_mul.mp (hk ▸ hpEven)).resolve_left hq⟩

/-- The only simple supplier of 16921 below 138616831 is 135367. -/
theorem supplier_16921_sharp {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ r ∈ P, r)
    (hm : m % 4 = 2) (hS : largeCasePrimes ⊆ P)
    (h8191 : 8191 ∈ P) (h8461 : 8461 ∈ P) (h16921 : 16921 ∈ P)
    (hp : p ∈ P) (hd : 16921 ∣ p + 1) : p = 135367 ∨ 138616831 ≤ p := by
  by_cases hbig : 138616831 ≤ p
  · exact Or.inr hbig
  obtain ⟨k, hk, hkpos, hEven⟩ := odd_prime_multiplier (hP p hp).1 (hP p hp).2 (by decide) hd
  have hpBig : 16921 < p := by
    have h := Nat.mul_le_mul_left 16921 (Nat.le_of_dvd hkpos hEven)
    rw [← hk] at h
    omega
  have hmul : 16921 * k < 16921 * 8192 := by
    rw [← hk]
    exact Nat.succ_lt_succ (lt_of_not_ge hbig)
  have hklt := Nat.lt_of_mul_lt_mul_left hmul
  have hn8191 : ¬ 8191 ∣ k := by
    intro hd
    have h := even_multiple_ge_double (by decide) hEven hkpos hd
    omega
  have hshape := multiplier_shape hP E hm hS h8191 h8461 h16921 hp hpBig hk hkpos hEven
    (hklt.trans (by decide : 8192 < 16928)) hn8191
  have hmem : k ∈ multipliers16921 := by
    rcases hshape with hform | hs
    · exact small_power_factors (I := 13) (J := 3) hklt (by decide) (by decide) (by
        intro i j hi hi' hj' hlt
        interval_cases j <;> interval_cases i <;> first | decide | norm_num at hlt) hform
    · simp only [exceptionalMultipliers, Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | decide | omega
  have hpp' : (16921 * k - 1).Prime := by simpa [← hk] using (hP p hp).1
  have hc := candidate_multipliers_16921 hmem hpp'
  subst k
  exact Or.inl (Nat.succ.inj hk)

/-- The first two simple suppliers of 8191 remaining in this branch are
262111 and 1048447. Every other simple supplier is at least 138657247. -/
theorem supplier_8191_sharp {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ r ∈ P, r)
    (hm : m % 4 = 2) (hS : largeCasePrimes ⊆ P)
    (h8191 : 8191 ∈ P) (h8461 : 8461 ∈ P) (h16921 : 16921 ∈ P)
    (hp : p ∈ P) (hd : 8191 ∣ p + 1) : p = 262111 ∨ p = 1048447 ∨ 138657247 ≤ p := by
  by_cases hbig : 138657247 ≤ p
  · exact Or.inr (Or.inr hbig)
  have hcut := (extension_prime_bounds hP E hS h8191 h8461).1 h16921
  have hn16381 : 16381 ∉ P := fun hp => (by decide : ¬ 127385 ≤ 16381) (hcut 16381 hp (by decide))
  have hpMin := ((lower_bounds_for_simple_suppliers hP E hm hS hp (by decide) hd).2.2.2.1 rfl).resolve_left
    (fun h => hn16381 (h ▸ hp))
  have hpBig : 16921 < p := lt_of_lt_of_le (by decide) hpMin
  obtain ⟨k, hk, hkpos, hEven⟩ := odd_prime_multiplier (hP p hp).1 (hP p hp).2 (by decide) hd
  have hmul : 8191 * k < 8191 * 16928 := by
    rw [← hk]
    exact Nat.succ_lt_succ (lt_of_not_ge hbig)
  have hklt := Nat.lt_of_mul_lt_mul_left hmul
  have hz : Nat.Prime 23 := by norm_num
  have hK : ∀ r : ℕ, r.Prime → r ∣ 23 ^ e → r ∈ ({23} : Finset ℕ) :=
    fun r hr hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hr hz).mp (hr.dvd_of_dvd_pow hd))
  obtain ⟨_, _, _, _, _, F6, _, _⟩ := facts hP hK E
  have hn8191 : ¬ 8191 ∣ k := by
    intro h
    exact F6 8191 (by norm_num) (by decide) (by decide) p hp (hk.symm ▸ mul_dvd_mul_left 8191 h)
  have hshape := multiplier_shape hP E hm hS h8191 h8461 h16921 hp hpBig hk hkpos hEven hklt hn8191
  have hmem : k ∈ multipliers8191 := by
    rcases hshape with hform | hspecial
    · exact small_power_factors (I := 15) (J := 4) hklt (by decide) (by decide) (by
        intro i j hi hi' hj' hlt
        interval_cases j <;> interval_cases i <;> first | decide | norm_num at hlt) hform
    · simp only [exceptionalMultipliers, Finset.mem_insert, Finset.mem_singleton] at hspecial
      rcases hspecial with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hpp' : (8191 * k - 1).Prime := by simpa [← hk] using (hP p hp).1
  rcases candidate_multipliers_8191 hmem hpp' with rfl | rfl | rfl
  · exact (hn16381 ((Nat.succ.inj hk : p = 16381) ▸ hp)).elim
  · exact Or.inl (Nat.succ.inj hk)
  · exact Or.inr (Or.inl (Nat.succ.inj hk))

/-- Adding 135367 makes every other simple prime at least 2160299. -/
theorem additional_prime_bound_with_135367 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hS : largeCasePrimes ⊆ P) (h8191 : 8191 ∈ P) (h8461 : 8461 ∈ P)
    (h16921 : 16921 ∈ P) (h135367 : 135367 ∈ P) :
    ∀ p ∈ P, p ∉ insert 135367 coreWith16921 → 2160299 ≤ p := by
  have hT : (insert 135367 coreWith16921) ⊆ P := Finset.insert_subset h135367
    (Finset.insert_subset h16921 (Finset.insert_subset h8191 (Finset.insert_subset h8461 hS)))
  have hc : (2 : ℚ) ≤ (1 + 1 / (2160298 : ℚ)) * ∏ p ∈ insert 135367 coreWith16921, (1 + 1 / (p : ℚ)) := by
    norm_num [coreWith16921, doubleCore, largeCasePrimes, Finset.prod_insert, Finset.prod_singleton]
  exact fun p hp hnot =>
    Nat.succ_le_of_lt (lower_prod_cutoff hP (by norm_num : Nat.Prime 23) E hT hc p hp hnot)

/-- The simple supplier of 8191 has at least nine digits when either
131071 or 135367 is present in the 16921 branch. -/
theorem supplier_8191_with_extra_prime {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ r ∈ P, r)
    (hm : m % 4 = 2) (hS : largeCasePrimes ⊆ P)
    (h8191 : 8191 ∈ P) (h8461 : 8461 ∈ P) (h16921 : 16921 ∈ P)
    (hExtra : 131071 ∈ P ∨ 135367 ∈ P) (hp : p ∈ P) (hd : 8191 ∣ p + 1) :
    138657247 ≤ p := by
  have hcase := supplier_8191_sharp hP E hm hS h8191 h8461 h16921 hp hd
  have hMin : 2160299 ≤ p := by
    rcases hExtra with h131071 | h135367
    · have hBound := (additional_prime_bounds_after_branches hP E hS h8191 h8461).2.2.1 h16921 h131071
      have hnot : p ∉ insert 131071 (insert 16921 doubleCore) := by
        intro hp
        simp only [doubleCore, largeCasePrimes, Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num at hd
      have hlarge := hBound p hp hnot
      omega
    · have hBound := additional_prime_bound_with_135367 hP E hS h8191 h8461 h16921 h135367
      have hnot : p ∉ insert 135367 coreWith16921 := by
        intro hp
        simp only [coreWith16921, doubleCore, largeCasePrimes, Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num at hd
      exact hBound p hp hnot
  rcases hcase with h | h | h <;> omega

end OMA.Erdos1052Z23With16921

namespace OMA.Erdos1052Z23With16381

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.Erdos1052Z23Requires4231 (largeCasePrimes)

private theorem simple_mem_iff_dvd {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime)
    (h2 : p ≠ 2) (h23 : p ≠ 23) :
    p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({23} : Finset ℕ)) ↔ p ∣ n := by
  constructor
  · intro h
    exact Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp h).1)
  · intro h
    exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h2, Nat.mem_primeFactors.mpr ⟨hp, h, hn⟩⟩,
      fun ht => h23 (Finset.mem_singleton.mp ht)⟩

private theorem balance_core_of_large_h2 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 23)
    (he : n.factorization 23 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) (h16381 : 16381 ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({23} : Finset ℕ))
    (∀ p ∈ P, p.Prime ∧ p ≠ 2) ∧
    ((2 ^ padicValNat 2 n + 1) * (1 + 23 ^ n.factorization 23) * ∏ p ∈ P, (p + 1) =
      2 ^ (padicValNat 2 n + 1) * 23 ^ n.factorization 23 * ∏ p ∈ P, p) ∧
    32 ≤ n.factorization 23 ∧ largeCasePrimes ⊆ P ∧ 8191 ∈ P ∧ 8461 ∈ P ∧ 16381 ∈ P := by
  have hz : Nat.Prime 23 := by norm_num
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  have hzpf := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({23} : Finset ℕ))
  have memP (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (h23 : p ≠ 23) (hd : p ∣ n) : p ∈ P :=
    (simple_mem_iff_dvd h.2.ne' hp h2 h23).mpr hd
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
  have he2 : 2 ≤ n.factorization 23 :=
    (hz.pow_dvd_iff_le_factorization h.2.ne').mp ((hS 23).mpr rfl).2.2
  have he32 : 32 ≤ n.factorization 23 := by
    clear * - he he2
    omega
  obtain ⟨h8191, h8461⟩ := OMA.Erdos1052Z23SingleExtensions.both_extensions_divide_of_large_h2 h hS he h4 ha
  exact ⟨hP, E, he32, hCore, memP 8191 (by norm_num) (by decide) (by decide) h8191,
    memP 8461 (by norm_num) (by decide) (by decide) h8461,
    memP 16381 (by norm_num) (by decide) (by decide) h16381⟩

/-- Either 194671 or 524287 divides the large H2 solution containing 16381. -/
theorem divides_194671_or_524287_of_large_h2 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 23)
    (he : n.factorization 23 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) (h16381 : 16381 ∣ n) :
    194671 ∣ n ∨ 524287 ∣ n := by
  obtain ⟨hP, E, he32, hCore, h8191, h8461, h16381P⟩ :=
    balance_core_of_large_h2 h hS he h4 ha h16381
  rcases requires_194671_or_524287 hP E h4 (Nat.succ_le_of_lt ha) he32 hCore h8191 h8461 h16381P with hp | hp
  · exact Or.inl ((simple_mem_iff_dvd h.2.ne' (by norm_num) (by decide) (by decide)).mp hp)
  · exact Or.inr ((simple_mem_iff_dvd h.2.ne' (by norm_num) (by decide) (by decide)).mp hp)

/-- When 16381 and 524287 divide the large H2 solution,
at least one of 1083391, 1048573 and 1083007 divides it too. -/
theorem another_divisor_with_524287_of_large_h2 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 23)
    (he : n.factorization 23 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) (h16381 : 16381 ∣ n)
    (h524287 : 524287 ∣ n) : 1083391 ∣ n ∨ 1048573 ∣ n ∨ 1083007 ∣ n := by
  obtain ⟨hP, E, he32, hCore, h8191, h8461, h16381P⟩ :=
    balance_core_of_large_h2 h hS he h4 ha h16381
  have h524287P : 524287 ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({23} : Finset ℕ)) :=
    (simple_mem_iff_dvd h.2.ne' (by norm_num) (by decide) (by decide)).mpr h524287
  rcases requires_another_prime_with_524287 hP E h4 (Nat.succ_le_of_lt ha) he32 hCore
    h8191 h8461 h16381P h524287P with hp | hp | hp
  · exact Or.inl ((simple_mem_iff_dvd h.2.ne' (by norm_num) (by decide) (by decide)).mp hp)
  · exact Or.inr (Or.inl ((simple_mem_iff_dvd h.2.ne' (by norm_num) (by decide) (by decide)).mp hp))
  · exact Or.inr (Or.inr ((simple_mem_iff_dvd h.2.ne' (by norm_num) (by decide) (by decide)).mp hp))

/-- If neither 1083391 nor 1083007 divides the large H2 solution
with 16381 and 524287, then both 1048573 and 775513 divide it. -/
theorem divisors_with_524287_of_large_h2 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 23)
    (he : n.factorization 23 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) (h16381 : 16381 ∣ n) (h524287 : 524287 ∣ n) :
    1083391 ∣ n ∨ 1083007 ∣ n ∨ (1048573 ∣ n ∧ 775513 ∣ n) := by
  by_cases h1083391 : 1083391 ∣ n
  · exact Or.inl h1083391
  by_cases h1083007 : 1083007 ∣ n
  · exact Or.inr (Or.inl h1083007)
  have h1048573 :=
    ((another_divisor_with_524287_of_large_h2 h hS he h4 ha h16381 h524287).resolve_left h1083391).resolve_right
      h1083007
  obtain ⟨hP, E, he32, hCore, h8191, h8461, h16381P⟩ :=
    balance_core_of_large_h2 h hS he h4 ha h16381
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({23} : Finset ℕ))
  have hmem {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (h23 : p ≠ 23) : p ∈ P ↔ p ∣ n :=
    simple_mem_iff_dvd h.2.ne' hp h2 h23
  have h775513P := requires_775513_with_524287 hP E h4 (Nat.succ_le_of_lt ha) he32 hCore h8191 h8461 h16381P
    ((hmem (by norm_num) (by decide) (by decide)).mpr h524287)
    (fun hp => h1083391 ((hmem (by norm_num) (by decide) (by decide)).mp hp))
    (fun hp => h1083007 ((hmem (by norm_num) (by decide) (by decide)).mp hp))
  exact Or.inr (Or.inr ⟨h1048573, (hmem (by norm_num) (by decide) (by decide)).mp h775513P⟩)

/-- In the absence of 1083007, at least two of 1083391, 1048573 and 775513
divide the large H2 solution with 16381 and 524287. -/
theorem two_divisors_with_524287_of_large_h2 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 23)
    (he : n.factorization 23 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) (h16381 : 16381 ∣ n) (h524287 : 524287 ∣ n)
    (hn1083007 : ¬ 1083007 ∣ n) :
    (1083391 ∣ n ∧ 1048573 ∣ n) ∨ (1083391 ∣ n ∧ 775513 ∣ n) ∨
      (1048573 ∣ n ∧ 775513 ∣ n) := by
  obtain ⟨hP, E, he32, hCore, h8191, h8461, h16381P⟩ :=
    balance_core_of_large_h2 h hS he h4 ha h16381
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({23} : Finset ℕ))
  have hmem {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (h23 : p ≠ 23) : p ∈ P ↔ p ∣ n :=
    simple_mem_iff_dvd h.2.ne' hp h2 h23
  have h524287P := (hmem (by norm_num) (by decide) (by decide)).mpr h524287
  have hn1083007P : 1083007 ∉ P := fun hp => hn1083007 ((hmem (by norm_num) (by decide) (by decide)).mp hp)
  rcases requires_pair_with_524287 hP E h4 (Nat.succ_le_of_lt ha) he32 hCore
      h8191 h8461 h16381P h524287P hn1083007P with ⟨hp, hq⟩ | ⟨hp, hr⟩ | ⟨hq, hr⟩
  · exact Or.inl ⟨(hmem (by norm_num) (by decide) (by decide)).mp hp,
      (hmem (by norm_num) (by decide) (by decide)).mp hq⟩
  · exact Or.inr (Or.inl ⟨(hmem (by norm_num) (by decide) (by decide)).mp hp,
      (hmem (by norm_num) (by decide) (by decide)).mp hr⟩)
  · exact Or.inr (Or.inr ⟨(hmem (by norm_num) (by decide) (by decide)).mp hq,
      (hmem (by norm_num) (by decide) (by decide)).mp hr⟩)

/-- When 1083007 is absent, 775513 and at least one of 1083391 and 1048573 divide n. -/
theorem divisor_775513_with_524287_of_large_h2 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 23)
    (he : n.factorization 23 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) (h16381 : 16381 ∣ n) (h524287 : 524287 ∣ n)
    (hn1083007 : ¬ 1083007 ∣ n) :
    775513 ∣ n ∧ (1083391 ∣ n ∨ 1048573 ∣ n) := by
  obtain ⟨hP, E, he32, hCore, h8191, h8461, h16381P⟩ :=
    balance_core_of_large_h2 h hS he h4 ha h16381
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({23} : Finset ℕ))
  have hmem {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (h23 : p ≠ 23) : p ∈ P ↔ p ∣ n :=
    simple_mem_iff_dvd h.2.ne' hp h2 h23
  have h775513P := requires_775513_without_1083007 hP E h4 (Nat.succ_le_of_lt ha) he32 hCore
    h8191 h8461 h16381P ((hmem (by norm_num) (by decide) (by decide)).mpr h524287)
    (fun hp => hn1083007 ((hmem (by norm_num) (by decide) (by decide)).mp hp))
  refine ⟨(hmem (by norm_num) (by decide) (by decide)).mp h775513P, ?_⟩
  rcases two_divisors_with_524287_of_large_h2 h hS he h4 ha h16381 h524287 hn1083007 with
    ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hq, _⟩
  · exact Or.inl hp
  · exact Or.inl hp
  · exact Or.inr hq

/-- Without 1083007, the extension by 524287 forces all three divisors. -/
theorem triple_divisors_with_524287_of_large_h2 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 23)
    (he : n.factorization 23 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) (h16381 : 16381 ∣ n) (h524287 : 524287 ∣ n)
    (hn1083007 : ¬ 1083007 ∣ n) :
    775513 ∣ n ∧ 1083391 ∣ n ∧ 1048573 ∣ n := by
  obtain ⟨hP, E, he32, hCore, h8191, h8461, h16381P⟩ :=
    balance_core_of_large_h2 h hS he h4 ha h16381
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({23} : Finset ℕ))
  have hmem {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (h23 : p ≠ 23) : p ∈ P ↔ p ∣ n :=
    simple_mem_iff_dvd h.2.ne' hp h2 h23
  obtain ⟨h775513, h1083391, h1048573⟩ :=
    requires_triple_without_1083007 hP E h4 (Nat.succ_le_of_lt ha) he32 hCore
      h8191 h8461 h16381P ((hmem (by norm_num) (by decide) (by decide)).mpr h524287)
      (fun hp => hn1083007 ((hmem (by norm_num) (by decide) (by decide)).mp hp))
  exact ⟨(hmem (by norm_num) (by decide) (by decide)).mp h775513,
    (hmem (by norm_num) (by decide) (by decide)).mp h1083391,
    (hmem (by norm_num) (by decide) (by decide)).mp h1048573⟩

/-- The extension by 524287 requires two of the three divisors. -/
theorem two_divisors_including_1083007_branch_of_large_h2 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 23)
    (he : n.factorization 23 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) (h16381 : 16381 ∣ n) (h524287 : 524287 ∣ n) :
    (1083391 ∣ n ∧ 1048573 ∣ n) ∨ (1083391 ∣ n ∧ 775513 ∣ n) ∨
      (1048573 ∣ n ∧ 775513 ∣ n) := by
  obtain ⟨hP, E, he32, hCore, h8191, h8461, h16381P⟩ :=
    balance_core_of_large_h2 h hS he h4 ha h16381
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({23} : Finset ℕ))
  have hmem {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (h23 : p ≠ 23) : p ∈ P ↔ p ∣ n :=
    simple_mem_iff_dvd h.2.ne' hp h2 h23
  have h524287P := (hmem (by norm_num) (by decide) (by decide)).mpr h524287
  rcases requires_pair_including_1083007_branch hP E h4 (Nat.succ_le_of_lt ha) he32 hCore
      h8191 h8461 h16381P h524287P with ⟨hp, hq⟩ | ⟨hp, hr⟩ | ⟨hq, hr⟩
  · exact Or.inl ⟨(hmem (by norm_num) (by decide) (by decide)).mp hp,
      (hmem (by norm_num) (by decide) (by decide)).mp hq⟩
  · exact Or.inr (Or.inl ⟨(hmem (by norm_num) (by decide) (by decide)).mp hp,
      (hmem (by norm_num) (by decide) (by decide)).mp hr⟩)
  · exact Or.inr (Or.inr ⟨(hmem (by norm_num) (by decide) (by decide)).mp hq,
      (hmem (by norm_num) (by decide) (by decide)).mp hr⟩)

/-- The previous three-candidate statement is an immediate consequence. -/
theorem next_divisors_of_large_h2 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 23)
    (he : n.factorization 23 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) (h16381 : 16381 ∣ n) :
    194671 ∣ n ∨ 524287 ∣ n ∨ 1083391 ∣ n := by
  rcases divides_194671_or_524287_of_large_h2 h hS he h4 ha h16381 with hq | hr
  · exact Or.inl hq
  · exact Or.inr (Or.inl hr)

end OMA.Erdos1052Z23With16381

/-!
# Further primes in the H2 case with 16921

The sharper simple supplier bounds and products force a further
prime among 131071, 135367, 194671, 262111, and 524287.
-/

namespace OMA.Erdos1052Z23With16921Product

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts master_gen two_pow_of_no_odd_prime one_add_le_B)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1
  (setup5 far_step table_close kk_le kept_parent_form)
open OMA.Erdos1052Z23Requires4231 (largeCasePrimes additional_prime_bounds extension_prime_bounds)
open OMA.Erdos1052Z23Suppliers (lower_bounds_for_simple_suppliers)
open OMA.Erdos1052Z23With16921 (supplier_16921_sharp supplier_8191_sharp)
open OMA.Erdos1052Z23SupplierCutoffs (smallest_733_supplier supplier_775513_minimum)
open OMA.Erdos1052Z23BothExtensions (mersenneExceptions leafExceptions leafTail
  mersenne_product_sharp zleaf_product_sharp)

private def ratio (p : ℕ) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 1)

private def excluded : Finset ℕ := {31, 127, 1471, 16927, 94207, 131071, 194671, 524287}

private def b775513 : ℚ := (775514 / 775513) * ratio 6204103
private def b733 : ℚ := (734 / 733) * ratio 1076043
private def b823 : ℚ := (824 / 823) * ratio 1685503
private def b103 : ℚ := (104 / 103) * b823
private def b13 : ℚ := (14 / 13) * b103
private def b7 : ℚ := (8 / 7) * b13
private def b367 : ℚ := (368 / 367) * b733
private def b8191 : ℚ := (8192 / 8191) * ratio 1048447
private def b16921 : ℚ := (16922 / 16921) * ratio 138616831
private def b8461 : ℚ := (8462 / 8461) * b16921
private def b4231 : ℚ := (4232 / 4231) * b8461

private def weight (p : ℕ) : ℚ :=
  if p ∈ excluded then 1 else
  if p = 3 then 8 / 5 else if p = 5 then 6 / 5 else if p = 7 then b7 else
  if p = 13 then b13 else if p = 103 then b103 else if p = 367 then b367 else
  if p = 733 then b733 else if p = 823 then b823 else if p = 4231 then b4231 else
  if p = 8191 then b8191 else if p = 8461 then b8461 else
  if p = 16921 then b16921 else if p = 775513 then b775513 else ratio p

private theorem weight_bounds {p : ℕ} (hp : 2 ≤ p) (hn : p ∉ excluded) :
    1 + 1 / (p : ℚ) ≤ weight p ∧ weight p ≤ ratio p := by
  by_cases h3 : p = 3
  · subst p
    norm_num [weight, excluded, Finset.mem_insert, Finset.mem_singleton, ratio]
  by_cases h5 : p = 5
  · subst p
    norm_num [weight, excluded, Finset.mem_insert, Finset.mem_singleton, ratio]
  by_cases h7 : p = 7
  · subst p
    norm_num [weight, excluded, Finset.mem_insert, Finset.mem_singleton, ratio, b7, b13, b103, b823]
  by_cases h13 : p = 13
  · subst p
    norm_num [weight, excluded, Finset.mem_insert, Finset.mem_singleton, ratio, b13, b103, b823]
  by_cases h103 : p = 103
  · subst p
    norm_num [weight, excluded, Finset.mem_insert, Finset.mem_singleton, ratio, b103, b823]
  by_cases h367 : p = 367
  · subst p
    norm_num [weight, excluded, Finset.mem_insert, Finset.mem_singleton, ratio, b367, b733]
  by_cases h733 : p = 733
  · subst p
    norm_num [weight, excluded, Finset.mem_insert, Finset.mem_singleton, ratio, b733]
  by_cases h823 : p = 823
  · subst p
    norm_num [weight, excluded, Finset.mem_insert, Finset.mem_singleton, ratio, b823]
  by_cases h4231 : p = 4231
  · subst p
    norm_num [weight, excluded, Finset.mem_insert, Finset.mem_singleton, ratio, b4231, b8461, b16921]
  by_cases h8191 : p = 8191
  · subst p
    norm_num [weight, excluded, Finset.mem_insert, Finset.mem_singleton, ratio, b8191]
  by_cases h8461 : p = 8461
  · subst p
    norm_num [weight, excluded, Finset.mem_insert, Finset.mem_singleton, ratio, b8461, b16921]
  by_cases h16921 : p = 16921
  · subst p
    norm_num [weight, excluded, Finset.mem_insert, Finset.mem_singleton, ratio, b16921]
  by_cases h775513 : p = 775513
  · subst p
    norm_num [weight, excluded, Finset.mem_insert, Finset.mem_singleton, ratio, b775513]
  simp only [weight, if_neg hn, if_neg h3, if_neg h5, if_neg h7, if_neg h13,
    if_neg h103, if_neg h367, if_neg h733, if_neg h823, if_neg h4231, if_neg h8191, if_neg h8461, if_neg h16921, if_neg h775513]
  exact ⟨one_add_le_B hp, le_rfl⟩

private def mersenneCap : ℚ :=
  (∏ p ∈ mersenneExceptions, weight p) * (536870912 / 536870911)

private theorem mersenne_exception_weights (p : ℕ) (hp : p ∈ mersenneExceptions) : 1 ≤ weight p := by
  simp only [mersenneExceptions, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [weight, excluded, Finset.mem_insert, Finset.mem_singleton,
      ratio, b7, b13, b103, b823, b8191]

private def leafCap : ℚ := (∏ p ∈ leafExceptions, weight p) * leafTail

private theorem leaf_exception_weights (p : ℕ) (hp : p ∈ leafExceptions) : 1 ≤ weight p := by
  simp only [leafExceptions, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [weight, excluded, Finset.mem_insert, Finset.mem_singleton,
      ratio, b367, b733, b4231, b8461, b16921]

private theorem mersenneCap_nonneg : 0 ≤ mersenneCap := by
  norm_num [mersenneCap, mersenneExceptions, weight, excluded, Finset.prod_insert,
    Finset.prod_singleton, Finset.mem_insert, Finset.mem_singleton, ratio, b7, b13, b103, b823, b8191]

private theorem leafCap_nonneg : 0 ≤ leafCap := by
  norm_num [leafCap, leafTail, leafExceptions, weight, excluded, Finset.prod_insert,
    Finset.prod_singleton, Finset.mem_insert, Finset.mem_singleton, ratio, b367, b733, b4231, b8461, b16921]

private theorem cap_certificate :
    (1 + 1 / (2 : ℚ) ^ 22) * (((1 + 23 ^ 5 : ℕ) : ℚ) / ((23 ^ 5 : ℕ) : ℚ)) *
      (mersenneCap * leafCap) < 2 := by
  norm_num [mersenneCap, leafCap, leafTail, mersenneExceptions, leafExceptions, weight, excluded,
    Finset.prod_insert, Finset.prod_singleton, Finset.mem_insert, Finset.mem_singleton,
    ratio, b7, b13, b103, b823, b8191, b367, b733, b4231, b8461, b16921]

set_option maxHeartbeats 1200000 in
/-- The branch with 16921 admits five further alternatives. -/
theorem one_further_prime {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 5 ≤ e)
    (hS : largeCasePrimes ⊆ P) (h8191 : 8191 ∈ P) (h8461 : 8461 ∈ P) (h16921 : 16921 ∈ P) :
    131071 ∈ P ∨ 135367 ∈ P ∨ 194671 ∈ P ∨ 262111 ∈ P ∨ 524287 ∈ P := by
  classical
  by_contra! hn
  obtain ⟨hn131071, hn135367, hn194671, hn262111, hn524287⟩ := hn
  have hz : Nat.Prime 23 := by norm_num
  obtain ⟨_, _, h5no, h3src⟩ := setup5 hP hz (by decide) E hm4
  have hK : ∀ c : ℕ, c.Prime → c ∣ 23 ^ e → c ∈ ({23} : Finset ℕ) := fun c hc hd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨_, _, F3, _, _, F6, _, _⟩ := facts hP hK E
  have hcut := (additional_prime_bounds hP E hS).1
  have hsmall {p : ℕ} (hpS : p ∉ largeCasePrimes) (hpLT : p < 3255) :
      p ∉ P := fun hp => (not_lt_of_ge (hcut p hp hpS)) hpLT
  have hB := (extension_prime_bounds hP E hS h8191 h8461).1 h16921
  have hexcluded (p : ℕ) (hp : p ∈ P) : p ∉ excluded := by
    intro h
    simp only [excluded, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hsmall (by decide) (by decide) hp
    · exact hsmall (by decide) (by decide) hp
    · exact hsmall (by decide) (by decide) hp
    · exact (by decide : ¬ 127385 ≤ 16927) (hB 16927 hp (by decide))
    · exact (by decide : ¬ 127385 ≤ 94207) (hB 94207 hp (by decide))
    · exact hn131071 hp
    · exact hn194671 hp
    · exact hn524287 hp
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ weight p ∧ weight p ≤ ratio p :=
    fun p hp => weight_bounds (hP p hp).1.two_le (hexcluded p hp)
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({23} : Finset ℕ) → q ∣ p + 1 → c ≤ q) →
      weight c ≠ ratio c → (1 + 1 / (c : ℚ)) * weight p ≤ weight c := by
    intro p hp c hc hd hmin hne
    have hwp := (hBd p hp).2
    have hnc := hexcluded c hc
    by_cases h3 : c = 3
    · subst c
      rw [h3src p hp hd]
      norm_num [weight, excluded, Finset.mem_insert, Finset.mem_singleton]
    by_cases h5 : c = 5
    · subst c
      exact (h5no p hp hd).elim
    by_cases h7 : c = 7
    · subst c
      rw [F3 7 (by decide) (by decide) (by decide) p hp 13 (hS (by decide)) hd (by decide)]
      norm_num [weight, excluded, Finset.mem_insert, Finset.mem_singleton, b7]
    by_cases h13 : c = 13
    · subst c
      rw [F3 13 (by decide) (by decide) (by decide) p hp 103 (hS (by decide)) hd (by decide)]
      norm_num [weight, excluded, Finset.mem_insert, Finset.mem_singleton, b13]
    by_cases h103 : c = 103
    · subst c
      rw [F3 103 (by norm_num) (by decide) (by decide) p hp 823 (hS (by decide)) hd (by decide)]
      norm_num [weight, excluded, Finset.mem_insert, Finset.mem_singleton, b103]
    by_cases h367 : c = 367
    · subst c
      rw [F3 367 (by norm_num) (by decide) (by decide) p hp 733 (hS (by decide)) hd (by decide)]
      norm_num [weight, excluded, Finset.mem_insert, Finset.mem_singleton, b367]
    by_cases h733 : c = 733
    · subst c
      have hn733 := F6 733 (by norm_num) (by decide) (by decide) p hp
      rcases smallest_733_supplier (hP p hp).1 (hP p hp).2 hd hn733 hmin with rfl | hfar
      · norm_num [weight, excluded, Finset.mem_insert, Finset.mem_singleton, ratio, b733, b775513]
      · exact far_step (c := 733) (N := 1076043) (by decide) hfar hwp
          (by norm_num [weight, excluded, Finset.mem_insert, Finset.mem_singleton, ratio, b733])
    by_cases h775513 : c = 775513
    · subst c
      have hfar := supplier_775513_minimum (hP p hp).1 (hP p hp).2 hd
      exact far_step (c := 775513) (N := 6204103) (by decide) hfar hwp
        (by norm_num [weight, excluded, Finset.mem_insert, Finset.mem_singleton, ratio, b775513])
    by_cases h823 : c = 823
    · subst c
      have hfar := (lower_bounds_for_simple_suppliers hP E hm4 hS hp (by decide) hd).2.1 rfl
      exact far_step (c := 823) (N := 1685503) (by decide) hfar hwp
        (by norm_num [weight, excluded, Finset.mem_insert, Finset.mem_singleton, ratio, b823])
    by_cases h4231 : c = 4231
    · subst c
      rw [F3 4231 (by norm_num) (by decide) (by decide) p hp 8461 h8461 hd (by decide)]
      norm_num [weight, excluded, Finset.mem_insert, Finset.mem_singleton, b4231]
    by_cases h819 : c = 8191
    · subst c
      have hcase := (supplier_8191_sharp hP E hm4 hS h8191 h8461 h16921 hp hd).resolve_left
        (fun heq => hn262111 (heq ▸ hp))
      have hfar : 1048447 ≤ p := by rcases hcase with rfl | hf; exact le_rfl; exact (by decide : 1048447 ≤ 138657247).trans hf
      exact far_step (c := 8191) (N := 1048447) (by decide) hfar hwp
        (by norm_num [weight, excluded, Finset.mem_insert, Finset.mem_singleton, ratio, b8191])
    by_cases h846 : c = 8461
    · subst c
      rw [F3 8461 (by norm_num) (by decide) (by decide) p hp 16921 h16921 hd (by decide)]
      norm_num [weight, excluded, Finset.mem_insert, Finset.mem_singleton, b8461]
    by_cases h169 : c = 16921
    · subst c
      have hfar := (supplier_16921_sharp hP E hm4 hS h8191 h8461 h16921 hp hd).resolve_left
        (fun heq => hn135367 (heq ▸ hp))
      exact far_step (c := 16921) (N := 138616831) (by decide) hfar hwp
        (by norm_num [weight, excluded, Finset.mem_insert, Finset.mem_singleton, ratio, b16921])
    exact (hne (by simp only [weight, if_neg hnc, if_neg h3, if_neg h5, if_neg h7, if_neg h13,
      if_neg h103, if_neg h367, if_neg h733, if_neg h823, if_neg h4231, if_neg h819, if_neg h846, if_neg h169, if_neg h775513])).elim
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen hP hK (by positivity) E weight hBd h4
  have hL := fun x hx => hP x (hLP hx)
  have hf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 23 :=
    fun x hx c hc h2 hd => Finset.mem_singleton.mp (hLleaf x hx c hc h2 hd)
  have hβ : ∀ x ∈ L, 1 ≤ weight x ∧ weight x ≤ ratio x := by
    intro x hx
    obtain ⟨h1, h2⟩ := hBd x (hLP hx)
    have hpos : (0 : ℚ) ≤ 1 / (x : ℚ) := by positivity
    exact ⟨(le_add_of_nonneg_right hpos).trans h1, h2⟩
  have hM : ∏ x ∈ L.filter (fun x => ¬ 23 ∣ x + 1), weight x ≤ mersenneCap := by
    apply mersenne_product_sharp weight
    · intro x hx
      exact (hL x (Finset.mem_filter.mp hx).1).1
    · intro x hx
      obtain ⟨hLx, hnx⟩ := Finset.mem_filter.mp hx
      exact two_pow_of_no_odd_prime (fun c hc h2 hd => hnx (hf x hLx c hc h2 hd ▸ hd))
    · intro x hx
      exact hβ x (Finset.mem_filter.mp hx).1
    · exact mersenne_exception_weights
  have hZ : ∏ x ∈ L.filter (fun x => 23 ∣ x + 1), weight x ≤ leafCap := by
    refine zleaf_product_sharp weight (fun p hp => hL p (Finset.mem_filter.mp hp).1) ?_
      (fun p hp => hβ p (Finset.mem_filter.mp hp).1) leaf_exception_weights
    intro p hp
    obtain ⟨hpL, hdiv⟩ := Finset.mem_filter.mp hp
    exact ⟨hdiv, hf p hpL⟩
  have hX : ∏ x ∈ L, weight x ≤ mersenneCap * leafCap := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 23 ∣ x + 1), mul_comm]
    exact mul_le_mul hM hZ (Finset.prod_nonneg fun x hx =>
      zero_le_one.trans (hβ x (Finset.mem_filter.mp hx).1).1) mersenneCap_nonneg
  exact table_close (C := mersenneCap) (Z := leafCap) hm
    (hmain.trans (mul_le_mul_of_nonneg_left hX (by positivity))) (by positivity)
    (kk_le (by decide : 1 ≤ (23 : ℕ)) (le_refl 23) he) mersenneCap_nonneg leafCap_nonneg
    (le_refl _) cap_certificate

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

/-- The large solution in the branch with 16921 has one of five further divisors. -/
theorem one_further_divisor {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 23)
    (he : n.factorization 23 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) (h8191 : 8191 ∣ n) (h8461 : 8461 ∣ n) (h16921 : 16921 ∣ n) :
    131071 ∣ n ∨ 135367 ∣ n ∨ 194671 ∣ n ∨ 262111 ∣ n ∨ 524287 ∣ n := by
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
  have h8191P := memP 8191 (by norm_num) (by decide) (by decide) h8191
  have h8461P := memP 8461 (by norm_num) (by decide) (by decide) h8461
  have h16921P := memP 16921 (by norm_num) (by decide) (by decide) h16921
  rcases one_further_prime hP E h4 hm22 he5 hCore h8191P h8461P h16921P with h1 | h2 | h3 | h4 | h5
  · exact Or.inl (dvd_of_mem 131071 h1)
  · exact Or.inr (Or.inl (dvd_of_mem 135367 h2))
  · exact Or.inr (Or.inr (Or.inl (dvd_of_mem 194671 h3)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (dvd_of_mem 262111 h4))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (dvd_of_mem 524287 h5))))

end OMA.Erdos1052Z23With16921Product

namespace OMA.Erdos1052Z23With16927

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts master_gen two_pow_of_no_odd_prime one_add_le_B)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5 far_step table_close kk_le)
open OMA.Erdos1052Z23Requires4231 (largeCasePrimes extension_prime_bounds)
open OMA.Erdos1052Z23Suppliers
  (lower_bounds_for_simple_suppliers supplier_8191_first_two_cases next_supplier_lower_bounds
    supplier_8461_next_cases supplier_1083007_lower)
open OMA.Erdos1052Z23BothExtensions
  (mersenneExceptions leafExceptions leafTail
    mersenne_product_sharp zleaf_product_sharp)

private def b733 : ℚ := (734 / 733) * (775514 / 775512)
private def b823 : ℚ := (824 / 823) * (1685504 / 1685502)
private def b103 : ℚ := (104 / 103) * b823
private def b13 : ℚ := (14 / 13) * b103
private def b7 : ℚ := (8 / 7) * b13
private def b367 : ℚ := (368 / 367) * b733
private def b16927 : ℚ := (16928 / 16927) * (71635064 / 71635062)
private def b8191 : ℚ := (8192 / 8191) * (1048448 / 1048446)
private def b1083007 : ℚ := (1083008 / 1083007) * (19494126 / 19494124)
private def b8461 : ℚ := (8462 / 8461) * b1083007
private def b4231 : ℚ := (4232 / 4231) * b8461

private def excluded : Finset ℕ :=
  {31, 127, 1471, 16381, 16921, 94207, 131071, 194671, 262111, 524287, 1083391}

private def weight (p : ℕ) : ℚ :=
  if p ∈ excluded then 1 else if p = 3 then 8 / 5 else if p = 5 then 6 / 5 else
  if p = 7 then b7 else if p = 13 then b13 else if p = 103 then b103 else
  if p = 367 then b367 else if p = 733 then b733 else if p = 823 then b823 else
  if p = 4231 then b4231 else if p = 8461 then b8461 else if p = 8191 then b8191 else
  if p = 16927 then b16927 else if p = 1083007 then b1083007 else ((p : ℚ) + 1) / ((p : ℚ) - 1)

private theorem weight_bounds {p : ℕ} (hp : 2 ≤ p) (he : p ∉ excluded) :
    1 + 1 / (p : ℚ) ≤ weight p ∧ weight p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  by_cases h3 : p = 3
  · subst p
    norm_num [weight, excluded]
  by_cases h5 : p = 5
  · subst p
    norm_num [weight, excluded]
  by_cases h7 : p = 7
  · subst p
    norm_num [weight, excluded, b7, b13, b103, b823]
  by_cases h13 : p = 13
  · subst p
    norm_num [weight, excluded, b13, b103, b823]
  by_cases h103 : p = 103
  · subst p
    norm_num [weight, excluded, b103, b823]
  by_cases h367 : p = 367
  · subst p
    norm_num [weight, excluded, b367, b733]
  by_cases h733 : p = 733
  · subst p
    norm_num [weight, excluded, b733]
  by_cases h823 : p = 823
  · subst p
    norm_num [weight, excluded, b823]
  by_cases h4231 : p = 4231
  · subst p
    norm_num [weight, excluded, b4231, b8461, b1083007]
  by_cases h8461 : p = 8461
  · subst p
    norm_num [weight, excluded, b8461, b1083007]
  by_cases h8191 : p = 8191
  · subst p
    norm_num [weight, excluded, b8191, b16927]
  by_cases h16927 : p = 16927
  · subst p
    norm_num [weight, excluded, b16927]
  by_cases h1083007 : p = 1083007
  · subst p
    norm_num [weight, excluded, b1083007]
  simp only [weight, if_neg he, if_neg h3, if_neg h5, if_neg h7, if_neg h13, if_neg h103, if_neg h367, if_neg h733, if_neg h823, if_neg h4231, if_neg h8461, if_neg h8191, if_neg h16927, if_neg h1083007]
  exact ⟨one_add_le_B hp, le_rfl⟩

private def mersenneCap : ℚ := (∏ p ∈ mersenneExceptions, weight p) * (536870912 / 536870911)
private def leafCap : ℚ := (∏ p ∈ leafExceptions, weight p) * leafTail

private theorem cap_certificate :
    (1 + 1 / (2 : ℚ) ^ 22) * (((1 + 23 ^ 32 : ℕ) : ℚ) / ((23 ^ 32 : ℕ) : ℚ)) *
      (mersenneCap * leafCap) < 2 := by
  norm_num [mersenneCap, leafCap, mersenneExceptions, leafExceptions, Finset.prod_insert,
    Finset.prod_singleton, leafTail, weight, excluded, b7, b13, b103, b823, b367, b733, b4231,
    b8461, b8191, b16927, b1083007]

set_option maxHeartbeats 1250000 in
/-- When 16927 occurs in the double-extension branch, another small prime is forced. -/
theorem requires_one_more_divisor {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e) (hS : largeCasePrimes ⊆ P)
    (h8191P : 8191 ∈ P) (h8461P : 8461 ∈ P) (h16927P : 16927 ∈ P) :
    131071 ∈ P ∨ 194671 ∈ P ∨ 262111 ∈ P ∨ 524287 ∈ P ∨ 1083391 ∈ P := by
  classical
  by_contra! hn
  obtain ⟨hn131071, hn194671, hn262111, hn524287, hn1083391⟩ := hn
  have hz : Nat.Prime 23 := by norm_num
  obtain ⟨_, _, h5no, h3src⟩ := setup5 hP hz (by decide) E hm4
  have hK : ∀ c : ℕ, c.Prime → c ∣ 23 ^ e → c ∈ ({23} : Finset ℕ) := fun c hc hd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨_, _, F3, _, _, _, _, _⟩ := facts hP hK E
  have hcut := (extension_prime_bounds hP E hS h8191P h8461P).2 h16927P
  have hEx : ∀ p ∈ P, p ∉ excluded := by
    intro p hp hex
    simp only [excluded, Finset.mem_insert, Finset.mem_singleton] at hex
    rcases hex with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by decide : ¬ 127046 ≤ 31) (hcut 31 hp (by decide))
    · exact (by decide : ¬ 127046 ≤ 127) (hcut 127 hp (by decide))
    · exact (by decide : ¬ 127046 ≤ 1471) (hcut 1471 hp (by decide))
    · exact (by decide : ¬ 127046 ≤ 16381) (hcut 16381 hp (by decide))
    · exact (by decide : ¬ 127046 ≤ 16921) (hcut 16921 hp (by decide))
    · exact (by decide : ¬ 127046 ≤ 94207) (hcut 94207 hp (by decide))
    · exact hn131071 hp
    · exact hn194671 hp
    · exact hn262111 hp
    · exact hn524287 hp
    · exact hn1083391 hp
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ weight p ∧
      weight p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) :=
    fun p hp => weight_bounds (hP p hp).1.two_le (hEx p hp)
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({23} : Finset ℕ) → q ∣ p + 1 → c ≤ q) →
      weight c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) →
      (1 + 1 / (c : ℚ)) * weight p ≤ weight c := by
    intro p hp c hc hd _ hne
    have hwp := (hBd p hp).2
    by_cases h3 : c = 3
    · subst c
      rw [h3src p hp hd]
      norm_num [weight, excluded]
    by_cases h5 : c = 5
    · subst c
      exact (h5no p hp hd).elim
    by_cases h7 : c = 7
    · subst c
      rw [F3 7 (by decide) (by decide) (by decide) p hp 13 (hS (by decide)) hd (by decide)]
      norm_num [weight, excluded, b7]
    by_cases h13 : c = 13
    · subst c
      rw [F3 13 (by decide) (by decide) (by decide) p hp 103 (hS (by decide)) hd (by decide)]
      norm_num [weight, excluded, b13]
    by_cases h103 : c = 103
    · subst c
      rw [F3 103 (by norm_num) (by decide) (by decide) p hp 823 (hS (by decide)) hd (by decide)]
      norm_num [weight, excluded, b103]
    by_cases h367 : c = 367
    · subst c
      rw [F3 367 (by norm_num) (by decide) (by decide) p hp 733 (hS (by decide)) hd (by decide)]
      norm_num [weight, excluded, b367]
    by_cases h733 : c = 733
    · subst c
      have hfar := (lower_bounds_for_simple_suppliers hP E hm4 hS hp (by decide) hd).1 rfl
      exact far_step (c := 733) (N := 775513) (by decide) hfar hwp (by norm_num [weight, excluded, b733])
    by_cases h823 : c = 823
    · subst c
      have hfar := (lower_bounds_for_simple_suppliers hP E hm4 hS hp (by decide) hd).2.1 rfl
      exact far_step (c := 823) (N := 1685503) (by decide) hfar hwp (by norm_num [weight, excluded, b823])


    by_cases h4231 : c = 4231
    · subst c
      rw [F3 4231 (by norm_num) (by decide) (by decide) p hp 8461 h8461P hd (by decide)]
      norm_num [weight, excluded, b4231]
    by_cases h8191 : c = 8191
    · subst c
      rcases supplier_8191_first_two_cases hP E hm4 hS hp hd with rfl | rfl | hfar
      · exact (hEx 16381 hp (by decide)).elim
      · exact (hn262111 hp).elim
      · exact far_step (c := 8191) (N := 1048447) (by decide) hfar hwp
          (by norm_num [weight, excluded, b8191])
    by_cases h8461 : c = 8461
    · subst c
      rcases supplier_8461_next_cases hP E hm4 hS hp hd with rfl | rfl | hfar
      · exact (hEx 16921 hp (by decide)).elim
      · norm_num [weight, excluded, b8461]
      · exact far_step (c := 8461) (N := 3113647) (by decide) hfar hwp
          (by norm_num [weight, excluded, b8461, b1083007])
    by_cases h16927 : c = 16927
    · subst c
      have hlow := next_supplier_lower_bounds hP E hm4 hS hp (Or.inr rfl) hd
      exact far_step (c := 16927) (N := 71635063) (by decide) (by simpa using hlow) hwp
        (by norm_num [weight, excluded, b16927])
    by_cases h1083007 : c = 1083007
    · subst c
      have hlow := supplier_1083007_lower (hP p hp).1 (hP p hp).2 hd
      exact far_step (c := 1083007) (N := 19494125) (by decide) hlow hwp (by norm_num [weight, excluded, b1083007])
    exact (hne (by simp [weight, hEx c hc, h3, h5, h7, h13, h103, h367, h733,
      h823, h4231, h8461, h8191, h16927, h1083007])).elim
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen hP hK (by positivity) E weight hBd h4
  have hL := fun x hx => hP x (hLP hx)
  have hf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 23 :=
    fun x hx c hc h2 hd => Finset.mem_singleton.mp (hLleaf x hx c hc h2 hd)
  have hβ : ∀ x ∈ L, 1 ≤ weight x ∧ weight x ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := by
    intro x hx
    obtain ⟨h1,h2⟩ := hBd x (hLP hx)
    have hk : (0 : ℚ) ≤ 1 / (x : ℚ) := by positivity
    exact ⟨(le_add_of_nonneg_right hk).trans h1, h2⟩
  have hMD : ∀ x ∈ mersenneExceptions, 1 ≤ weight x := by
    intro x hx
    simp only [mersenneExceptions, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [weight, excluded, b7, b13, b103, b823, b8191, b16927]
  have hZD : ∀ x ∈ leafExceptions, 1 ≤ weight x := by
    intro x hx
    simp only [leafExceptions, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [weight, excluded, b367, b733, b4231, b8461, b1083007, b16927]
  have hM : ∏ x ∈ L.filter (fun x => ¬ 23 ∣ x + 1), weight x ≤ mersenneCap := by
    apply mersenne_product_sharp
    · intro x hx
      exact (hL x (Finset.mem_filter.mp hx).1).1
    · intro x hx
      obtain ⟨hxL, hnx⟩ := Finset.mem_filter.mp hx
      exact two_pow_of_no_odd_prime (fun c hc h2 hd => hnx (hf x hxL c hc h2 hd ▸ hd))
    · intro x hx
      exact hβ x (Finset.mem_filter.mp hx).1
    · exact hMD
  have hZ : ∏ x ∈ L.filter (fun x => 23 ∣ x + 1), weight x ≤ leafCap := by
    apply zleaf_product_sharp
    · intro x hx
      exact hL x (Finset.mem_filter.mp hx).1
    · intro x hx
      obtain ⟨hxL, hxz⟩ := Finset.mem_filter.mp hx
      exact ⟨hxz, hf x hxL⟩
    · intro x hx
      exact hβ x (Finset.mem_filter.mp hx).1
    · exact hZD
  have hM0 : 0 ≤ mersenneCap :=
    mul_nonneg (Finset.prod_nonneg fun x hx => zero_le_one.trans (hMD x hx)) (by norm_num)
  have hZ0 : 0 ≤ leafCap :=
    mul_nonneg (Finset.prod_nonneg fun x hx => zero_le_one.trans (hZD x hx)) (by norm_num [leafTail])
  have hX : ∏ x ∈ L, weight x ≤ mersenneCap * leafCap := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 23 ∣ x + 1), mul_comm]
    exact mul_le_mul hM hZ (Finset.prod_nonneg fun x hx =>
      zero_le_one.trans (hβ x (Finset.mem_filter.mp hx).1).1) hM0
  exact table_close (C := mersenneCap) (Z := leafCap) hm
    (hmain.trans (mul_le_mul_of_nonneg_left hX (by positivity))) (by positivity)
    (kk_le (by decide : 1 ≤ (23 : ℕ)) (le_refl 23) he) hM0 hZ0 (le_refl _) cap_certificate

end OMA.Erdos1052Z23With16927

namespace OMA.Erdos1052Z23With16927

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.Erdos1052Z23Requires4231 (largeCasePrimes)

/-- A further divisor is required in the large H2 branch containing 16927. -/
theorem next_divisors_of_large_h2 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 23)
    (he : n.factorization 23 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) (h16927 : 16927 ∣ n) :
    131071 ∣ n ∨ 194671 ∣ n ∨ 262111 ∣ n ∨ 524287 ∣ n ∨ 1083391 ∣ n := by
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
  have he32 : 32 ≤ n.factorization 23 := by
    clear * - he he2
    omega
  have hm22 : 22 ≤ padicValNat 2 n := Nat.succ_le_of_lt ha
  obtain ⟨h8191, h8461⟩ := OMA.Erdos1052Z23SingleExtensions.both_extensions_divide_of_large_h2 h hS he h4 ha
  have hx := requires_one_more_divisor hP E h4 hm22 he32 hCore
    (memP 8191 (by norm_num) (by decide) (by decide) h8191)
    (memP 8461 (by norm_num) (by decide) (by decide) h8461)
    (memP 16927 (by norm_num) (by decide) (by decide) h16927)
  rcases hx with hp | hp | hp | hp | hp
  · exact Or.inl (dvd_of_mem _ hp)
  · exact Or.inr (Or.inl (dvd_of_mem _ hp))
  · exact Or.inr (Or.inr (Or.inl (dvd_of_mem _ hp)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (dvd_of_mem _ hp))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (dvd_of_mem _ hp))))

end OMA.Erdos1052Z23With16927
