import Erdos1052H2Z23Suppliers

/-!
# The three extensions of the (z = 23) core with 8191 and 8461

A sharper product estimate forces one of 16381, 16921 and 16927.
The lower product estimate gives disjoint branches and lower bounds
for their additional simple primes.
-/

namespace OMA.Erdos1052Z23BothExtensions

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts master_gen two_pow_of_no_odd_prime one_add_le_B kernel_balance_one
    two_pow_mul_pow_of_odd_primes_eq zleaf_bound fiber_bound B_nonneg)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1
  (setup5 far_step table_close kk_le)
open OMA.Erdos1052Z23Requires4231 (largeCasePrimes additional_prime_bounds extension_prime_bounds)
open OMA.Erdos1052Z23Suppliers (lower_bounds_for_simple_suppliers)
open OMA.Erdos1052Z83 (lower_prod_cutoff)

private def ratio (p : ℕ) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 1)

private def excluded : Finset ℕ := {31, 127, 1471, 16927}

private def b733 : ℚ := (734 / 733) * ratio 775513
private def b823 : ℚ := (824 / 823) * ratio 1685503
private def b103 : ℚ := (104 / 103) * b823
private def b13 : ℚ := (14 / 13) * b103
private def b7 : ℚ := (8 / 7) * b13
private def b367 : ℚ := (368 / 367) * b733
private def b8191 : ℚ := (8192 / 8191) * ratio 262111
private def b8461 : ℚ := (8462 / 8461) * ratio 1083007
private def b4231 : ℚ := (4232 / 4231) * b8461

private def weight (p : ℕ) : ℚ :=
  if p ∈ excluded then 1 else
  if p = 3 then 8 / 5 else if p = 5 then 6 / 5 else if p = 7 then b7 else
  if p = 13 then b13 else if p = 103 then b103 else if p = 367 then b367 else
  if p = 733 then b733 else if p = 823 then b823 else if p = 4231 then b4231 else
  if p = 8191 then b8191 else if p = 8461 then b8461 else ratio p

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
    norm_num [weight, excluded, Finset.mem_insert, Finset.mem_singleton, ratio, b4231, b8461]
  by_cases h8191 : p = 8191
  · subst p
    norm_num [weight, excluded, Finset.mem_insert, Finset.mem_singleton, ratio, b8191]
  by_cases h8461 : p = 8461
  · subst p
    norm_num [weight, excluded, Finset.mem_insert, Finset.mem_singleton, ratio, b8461]
  simp only [weight, if_neg hn, if_neg h3, if_neg h5, if_neg h7, if_neg h13,
    if_neg h103, if_neg h367, if_neg h733, if_neg h823, if_neg h4231, if_neg h8191, if_neg h8461]
  exact ⟨one_add_le_B hp, le_rfl⟩

private theorem not_prime_of_factor {p d : ℕ}
    (hd1 : 1 < d) (hdp : d < p) (hd : d ∣ p) : ¬ p.Prime := by
  intro hp
  rcases (Nat.dvd_prime hp).mp hd with h | h
  · exact (ne_of_gt hd1) h
  · exact (ne_of_lt hdp) h

def mersenneExceptions : Finset ℕ := {3, 7, 31, 127, 8191, 131071, 524287}
def leafExceptions : Finset ℕ := {367, 1471, 94207, 4231, 16927, 1083391, 194671}

private theorem small_mersenne_values {k : ℕ} (hk : k ≤ 30) (hp : (2 ^ k - 1).Prime) :
    2 ^ k - 1 ∈ mersenneExceptions := by
  interval_cases k
  · norm_num at hp
  · norm_num at hp
  · decide
  · decide
  · exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hp).elim
  · decide
  · exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hp).elim
  · decide
  · exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 7) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 23) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hp).elim
  · decide
  · exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 7) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hp).elim
  · decide
  · exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hp).elim
  · decide
  · exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 7) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 47) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 31) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 7) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 233) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hp).elim

private theorem small_leaf_values_1 {k : ℕ} (hk : 1 ≤ k) (hks : k ≤ 20) (hp : (2 ^ k * 23 ^ 1 - 1).Prime) :
    2 ^ k * 23 ^ 1 - 1 ∈ leafExceptions := by
  interval_cases k
  · exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 7) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hp).elim
  · decide
  · exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hp).elim
  · decide
  · exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 7) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 11) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hp).elim
  · decide
  · exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 7) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 19) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 103) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 7) (by decide) (by decide) (by decide) hp).elim

private theorem small_leaf_values_2 {k : ℕ} (hk : 1 ≤ k) (hks : k ≤ 16) (hp : (2 ^ k * 23 ^ 2 - 1).Prime) :
    2 ^ k * 23 ^ 2 - 1 ∈ leafExceptions := by
  interval_cases k
  · exact (not_prime_of_factor (d := 7) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hp).elim
  · decide
  · exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hp).elim
  · decide
  · exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 7) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 31) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hp).elim
  · decide
  · exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 7) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 17) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hp).elim

private theorem small_leaf_values_3 {k : ℕ} (hk : 1 ≤ k) (hks : k ≤ 16) (hp : (2 ^ k * 23 ^ 3 - 1).Prime) :
    2 ^ k * 23 ^ 3 - 1 ∈ leafExceptions := by
  interval_cases k
  · exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 41) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hp).elim
  · decide
  · exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 7) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 269) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 11) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 7) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 727) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 20399) (by decide) (by decide) (by decide) hp).elim

private theorem small_leaf_values_4 {k : ℕ} (hk : 1 ≤ k) (hks : k ≤ 15) (hp : (2 ^ k * 23 ^ 4 - 1).Prime) :
    2 ^ k * 23 ^ 4 - 1 ∈ leafExceptions := by
  interval_cases k
  · exact (not_prime_of_factor (d := 359) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 31) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 7) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 239) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 463) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 7) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 31) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 167) (by decide) (by decide) (by decide) hp).elim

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

private def mersenneCap : ℚ :=
  (∏ p ∈ mersenneExceptions, weight p) * (536870912 / 536870911)

private theorem mersenne_exception_weights (p : ℕ) (hp : p ∈ mersenneExceptions) : 1 ≤ weight p := by
  simp only [mersenneExceptions, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [weight, excluded, Finset.mem_insert, Finset.mem_singleton,
      ratio, b7, b13, b103, b823, b8191]

/-- Separate the small Mersenne primes up to 524287 and bound the
rest starting at exponent 31. -/
theorem mersenne_product_sharp (β : ℕ → ℚ) {T : Finset ℕ} (hTp : ∀ p ∈ T, p.Prime)
    (hM : ∀ p ∈ T, ∃ k, p + 1 = 2 ^ k)
    (hβ : ∀ p ∈ T, 1 ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (hD : ∀ p ∈ mersenneExceptions, 1 ≤ β p) :
    ∏ p ∈ T, β p ≤ (∏ p ∈ mersenneExceptions, β p) * (536870912 / 536870911) := by
  have hM' : ∀ p ∈ T.filter (fun p => p ∉ mersenneExceptions), ∃ k, 30 < k ∧ p + 1 = 2 ^ k * 1 := by
    intro p hp
    obtain ⟨hpT, hpD⟩ := Finset.mem_filter.mp hp
    obtain ⟨k, hk⟩ := hM p hpT
    refine ⟨k, ?_, by simpa using hk⟩
    by_contra! hle
    have hEq : 2 ^ k - 1 = p := by omega
    exact hpD (hEq ▸ small_mersenne_values hle (hEq.symm ▸ hTp p hpT))
  have hrest := shifted_fiber_bound (s := 30) (u := 1) (by decide) hM'
  norm_num at hrest
  exact (split_product β hβ hD).trans (mul_le_mul_of_nonneg_left hrest
    (Finset.prod_nonneg (fun p hp => zero_le_one.trans (hD p hp))))

def leafTail : ℚ :=
  (24117248 / 24117246) * ((34668544 / 34668542) *
    ((797376512 / 797376510) * ((9169829888 / 9169829886) * (23 ^ 5 / (23 ^ 5 - 3)))))

def leafTailThroughFive : ℚ :=
  (48234496 / 48234494) * ((34668544 / 34668542) *
    ((797376512 / 797376510) * ((9169829888 / 9169829886) *
      (((2 * 23 ^ 5) / (2 * 23 ^ 5 - 2)) * (23 ^ 6 / (23 ^ 6 - 3))))))

private theorem leafTailThroughFive_le : leafTailThroughFive ≤ leafTail := by
  norm_num [leafTailThroughFive, leafTail]

/-- Bound the leaves of the form `2 ^ k * 23 ^ j - 1` beyond the
listed prime exceptions. -/
theorem zleaf_tail_through_five {R : Finset ℕ}
    (hRp : ∀ x ∈ R, x.Prime) (hRex : ∀ x ∈ R, x ∉ leafExceptions)
    (hform : ∀ x ∈ R, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ x + 1 = 2 ^ k * 23 ^ j) :
    ∏ x ∈ R, ((x : ℚ) + 1) / ((x : ℚ) - 1) ≤ leafTailThroughFive := by
  change (∏ x ∈ R, ratio x) ≤ leafTailThroughFive
  classical
  choose! K J hKJ using hform
  let g := fun x => min (J x) 6
  let D := fun j => R.filter (fun x => g x = j)
  have hmap : ∀ x ∈ R, g x ∈ ({1, 2, 3, 4, 5, 6} : Finset ℕ) := by
    intro x hx
    have h := (hKJ x hx).2.1
    simp only [Finset.mem_insert, Finset.mem_singleton, g]
    omega
  have hsplit : ∏ x ∈ R, ratio x = ∏ j ∈ ({1, 2, 3, 4, 5, 6} : Finset ℕ), ∏ x ∈ D j, ratio x :=
    (Finset.prod_fiberwise_of_maps_to hmap ratio).symm
  have hL {j s : ℕ} (hj : j < 6)
      (hsmall : ∀ k : ℕ, 1 ≤ k → k ≤ s → (2 ^ k * 23 ^ j - 1).Prime →
        2 ^ k * 23 ^ j - 1 ∈ leafExceptions) (hpos : 3 ≤ 2 ^ s * 23 ^ j) :
      ∏ x ∈ D j, ratio x ≤ (((2 ^ s * 23 ^ j : ℕ) : ℚ) / (((2 ^ s * 23 ^ j : ℕ) : ℚ) - 2)) := by
    refine shifted_fiber_bound hpos ?_
    intro x hx
    obtain ⟨hxR, hgj⟩ := Finset.mem_filter.mp hx
    have hjx : J x = j := by
      change min (J x) 6 = j at hgj
      omega
    obtain ⟨hk, _, he⟩ := hKJ x hxR
    rw [hjx] at he
    refine ⟨K x, ?_, he⟩
    by_contra! hk'
    have hx' : x = 2 ^ K x * 23 ^ j - 1 := by omega
    apply hRex x hxR
    rw [hx']
    exact hsmall (K x) hk hk' (hx' ▸ hRp x hxR)
  have h1 := hL (j := 1) (s := 21) (by decide) (by
    intro k hk hk21 hp
    by_cases hk20 : k ≤ 20
    · exact small_leaf_values_1 hk hk20 hp
    · have he : k = 21 := by omega
      subst k
      exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hp).elim) (by decide)
  have h2 := hL (j := 2) (s := 16) (by decide) (fun _ => small_leaf_values_2) (by decide)
  have h3 := hL (j := 3) (s := 16) (by decide) (fun _ => small_leaf_values_3) (by decide)
  have h4 := hL (j := 4) (s := 15) (by decide) (fun _ => small_leaf_values_4) (by decide)
  have h5 := hL (j := 5) (s := 1) (by decide) (by
    intro k hk hk1 hp
    have he : k = 1 := by omega
    subst k
    exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hp).elim) (by decide)
  have h6 : ∏ x ∈ D 6, ratio x ≤ (23 : ℚ) ^ 6 / ((23 : ℚ) ^ 6 - 3) := by
    apply zleaf_bound (z := 23) (by decide) 6 (by decide)
    intro x hx
    obtain ⟨hxR, hgj⟩ := Finset.mem_filter.mp hx
    change min (J x) 6 = 6 at hgj
    obtain ⟨hk, _, he⟩ := hKJ x hxR
    exact ⟨K x, J x, hk, by omega, he⟩
  have hn (j : ℕ) : 0 ≤ ∏ x ∈ D j, ratio x :=
    Finset.prod_nonneg fun x hx => B_nonneg (hRp x (Finset.mem_filter.mp hx).1).one_lt.le
  rw [hsplit, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_singleton]
  norm_num at h1 h2 h3 h4 h5 h6
  have h56 := mul_le_mul h5 h6 (hn 6) (by norm_num)
  have h456 := mul_le_mul h4 h56 (mul_nonneg (hn 5) (hn 6)) (by norm_num)
  have h3456 := mul_le_mul h3 h456 (mul_nonneg (hn 4) (mul_nonneg (hn 5) (hn 6))) (by norm_num)
  have h23456 := mul_le_mul h2 h3456
    (mul_nonneg (hn 3) (mul_nonneg (hn 4) (mul_nonneg (hn 5) (hn 6)))) (by norm_num)
  have h := mul_le_mul h1 h23456
    (mul_nonneg (hn 2) (mul_nonneg (hn 3) (mul_nonneg (hn 4) (mul_nonneg (hn 5) (hn 6)))))
    (by norm_num)
  norm_num [leafTailThroughFive] at h ⊢
  exact h

/-- Bound the leaves of the form `2 ^ k * 23 ^ j - 1` beyond the
listed prime exceptions. -/
theorem zleaf_tail_sharp {R : Finset ℕ}
    (hRp : ∀ x ∈ R, x.Prime) (hRex : ∀ x ∈ R, x ∉ leafExceptions)
    (hform : ∀ x ∈ R, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ x + 1 = 2 ^ k * 23 ^ j) :
    ∏ x ∈ R, ((x : ℚ) + 1) / ((x : ℚ) - 1) ≤ leafTail := by
  exact (zleaf_tail_through_five hRp hRex hform).trans leafTailThroughFive_le

private def leafCap : ℚ := (∏ p ∈ leafExceptions, weight p) * leafTail

private theorem leaf_exception_weights (p : ℕ) (hp : p ∈ leafExceptions) : 1 ≤ weight p := by
  simp only [leafExceptions, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [weight, excluded, Finset.mem_insert, Finset.mem_singleton,
      ratio, b367, b733, b4231, b8461]

/-- Bound the product of arbitrary weights on leaves whose only odd
prime divisor of `p + 1` is 23. -/
theorem zleaf_product_through_five (β : ℕ → ℚ) {T : Finset ℕ} (hTp : ∀ p ∈ T, p.Prime ∧ p ≠ 2)
    (hform : ∀ p ∈ T, 23 ∣ p + 1 ∧ ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p + 1 → c = 23)
    (hβ : ∀ p ∈ T, 1 ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (hD : ∀ p ∈ leafExceptions, 1 ≤ β p) :
    ∏ p ∈ T, β p ≤ (∏ p ∈ leafExceptions, β p) * leafTailThroughFive := by
  let R := T.filter (fun p => p ∉ leafExceptions)
  have hR (p : ℕ) (hp : p ∈ R) : p ∈ T := (Finset.mem_filter.mp hp).1
  have htail := zleaf_tail_through_five (R := R) (fun p hp => (hTp p (hR p hp)).1)
    (fun p hp => (Finset.mem_filter.mp hp).2) (fun p hp => by
      obtain ⟨hz, hf⟩ := hform p (hR p hp)
      obtain ⟨k, j, he⟩ := two_pow_mul_pow_of_odd_primes_eq (M := p + 1) (z := 23) (by omega) hf
      refine ⟨k, j, ?_, ?_, he⟩
      · by_contra! hk
        have hk0 : k = 0 := by omega
        rw [hk0, pow_zero, one_mul] at he
        have ho := (hTp p (hR p hp)).1.eq_two_or_odd.resolve_left (hTp p (hR p hp)).2
        have hzo : (23 ^ j : ℕ) % 2 = 1 := by rw [Nat.pow_mod]; norm_num
        omega
      · by_contra! hj
        have hj0 : j = 0 := by omega
        rw [hj0, pow_zero, mul_one] at he
        rw [he] at hz
        have hprim : Nat.Prime 23 := by norm_num
        have hh := (Nat.prime_dvd_prime_iff_eq hprim Nat.prime_two).mp (hprim.dvd_of_dvd_pow hz)
        omega)
  exact (split_product β hβ hD).trans (mul_le_mul_of_nonneg_left htail
    (Finset.prod_nonneg (fun p hp => zero_le_one.trans (hD p hp))))

/-- Bound the product of arbitrary weights on leaves whose only odd
prime divisor of `p + 1` is 23. -/
theorem zleaf_product_sharp (β : ℕ → ℚ) {T : Finset ℕ} (hTp : ∀ p ∈ T, p.Prime ∧ p ≠ 2)
    (hform : ∀ p ∈ T, 23 ∣ p + 1 ∧ ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p + 1 → c = 23)
    (hβ : ∀ p ∈ T, 1 ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (hD : ∀ p ∈ leafExceptions, 1 ≤ β p) :
    ∏ p ∈ T, β p ≤ (∏ p ∈ leafExceptions, β p) * leafTail := by
  exact (zleaf_product_through_five β hTp hform hβ hD).trans
    (mul_le_mul_of_nonneg_left leafTailThroughFive_le
      (Finset.prod_nonneg (fun p hp => zero_le_one.trans (hD p hp))))

private theorem mersenneCap_nonneg : 0 ≤ mersenneCap := by
  norm_num [mersenneCap, mersenneExceptions, weight, excluded, Finset.prod_insert,
    Finset.prod_singleton, Finset.mem_insert, Finset.mem_singleton, ratio, b7, b13, b103, b823, b8191]

private theorem leafCap_nonneg : 0 ≤ leafCap := by
  norm_num [leafCap, leafTail, leafExceptions, weight, excluded, Finset.prod_insert,
    Finset.prod_singleton, Finset.mem_insert, Finset.mem_singleton, ratio, b367, b733, b4231, b8461]

private theorem cap_certificate :
    (1 + 1 / (2 : ℚ) ^ 22) * (((1 + 23 ^ 5 : ℕ) : ℚ) / ((23 ^ 5 : ℕ) : ℚ)) *
      (mersenneCap * leafCap) < 2 := by
  norm_num [mersenneCap, leafCap, leafTail, mersenneExceptions, leafExceptions, weight, excluded,
    Finset.prod_insert, Finset.prod_singleton, Finset.mem_insert, Finset.mem_singleton,
    ratio, b7, b13, b103, b823, b8191, b367, b733, b4231, b8461]

set_option maxHeartbeats 900000 in
/-- Presence of 8461 forces one of the three next primes. -/
theorem one_next_prime {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 5 ≤ e)
    (hS : largeCasePrimes ⊆ P) (h8461 : 8461 ∈ P) :
    16381 ∈ P ∨ 16921 ∈ P ∨ 16927 ∈ P := by
  classical
  by_contra! hn
  obtain ⟨hn16381, hn16921, hn16927⟩ := hn
  have hz : Nat.Prime 23 := by norm_num
  obtain ⟨_, _, h5no, h3src⟩ := setup5 hP hz (by decide) E hm4
  have hK : ∀ c : ℕ, c.Prime → c ∣ 23 ^ e → c ∈ ({23} : Finset ℕ) := fun c hc hd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨_, _, F3, _, _, _, _, _⟩ := facts hP hK E
  have hcut := (additional_prime_bounds hP E hS).1
  have hsmall {p : ℕ} (hpS : p ∉ largeCasePrimes) (hpLT : p < 3255) :
      p ∉ P := fun hp => (not_lt_of_ge (hcut p hp hpS)) hpLT
  have hexcluded (p : ℕ) (hp : p ∈ P) : p ∉ excluded := by
    intro h
    simp only [excluded, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact hsmall (by decide) (by decide) hp
    · exact hsmall (by decide) (by decide) hp
    · exact hsmall (by decide) (by decide) hp
    · exact hn16927 hp
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ weight p ∧ weight p ≤ ratio p :=
    fun p hp => weight_bounds (hP p hp).1.two_le (hexcluded p hp)
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({23} : Finset ℕ) → q ∣ p + 1 → c ≤ q) →
      weight c ≠ ratio c → (1 + 1 / (c : ℚ)) * weight p ≤ weight c := by
    intro p hp c hc hd _ hne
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
      have hfar := (lower_bounds_for_simple_suppliers hP E hm4 hS hp (by decide) hd).1 rfl
      exact far_step (c := 733) (N := 775513) (by decide) hfar hwp
        (by norm_num [weight, excluded, Finset.mem_insert, Finset.mem_singleton, ratio, b733])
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
      have hfar := ((lower_bounds_for_simple_suppliers hP E hm4 hS hp (by decide) hd).2.2.2.1 rfl).resolve_left
        (fun heq => hn16381 (heq ▸ hp))
      exact far_step (c := 8191) (N := 262111) (by decide) hfar hwp
        (by norm_num [weight, excluded, Finset.mem_insert, Finset.mem_singleton, ratio, b8191])
    by_cases h846 : c = 8461
    · subst c
      have hfar := ((lower_bounds_for_simple_suppliers hP E hm4 hS hp (by decide) hd).2.2.2.2 rfl).resolve_left
        (fun heq => hn16921 (heq ▸ hp))
      exact far_step (c := 8461) (N := 1083007) (by decide) hfar hwp
        (by norm_num [weight, excluded, Finset.mem_insert, Finset.mem_singleton, ratio, b8461])
    exact (hne (by simp only [weight, if_neg hnc, if_neg h3, if_neg h5, if_neg h7, if_neg h13,
      if_neg h103, if_neg h367, if_neg h733, if_neg h823, if_neg h4231, if_neg h819, if_neg h846])).elim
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


def doubleCore : Finset ℕ := insert 8191 (insert 8461 largeCasePrimes)

/-- Bounds for additional simple primes when the indicated branch divisors occur. -/
theorem additional_prime_bounds_after_branches {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hS : largeCasePrimes ⊆ P) (h8191 : 8191 ∈ P) (h8461 : 8461 ∈ P) :
    (16381 ∈ P → ∀ p ∈ P, p ∉ insert 16381 doubleCore → 169430 ≤ p) ∧
    (16381 ∈ P → 194671 ∈ P → ∀ p ∈ P, p ∉ insert 194671 (insert 16381 doubleCore) → 1306707 ≤ p) ∧
    (16921 ∈ P → 131071 ∈ P → ∀ p ∈ P, p ∉ insert 131071 (insert 16921 doubleCore) → 4529542 ≤ p) ∧
    (16927 ∈ P → 131071 ∈ P → ∀ p ∈ P, p ∉ insert 131071 (insert 16927 doubleCore) → 4137022 ≤ p) := by
  have hz : Nat.Prime 23 := by norm_num
  have hT : doubleCore ⊆ P := Finset.insert_subset h8191 (Finset.insert_subset h8461 hS)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h16381 p hp hnot
    have hb : (2 : ℚ) ≤ (1 + 1 / (169429 : ℚ)) * ∏ q ∈ insert 16381 doubleCore, (1 + 1 / (q : ℚ)) := by
      norm_num [largeCasePrimes, doubleCore, Finset.prod_insert, Finset.prod_singleton]
    exact Nat.succ_le_of_lt (lower_prod_cutoff hP hz E (Finset.insert_subset h16381 hT) hb p hp hnot)
  · intro h16381 h194671 p hp hnot
    have hb : (2 : ℚ) ≤ (1 + 1 / (1306706 : ℚ)) * ∏ q ∈ insert 194671 (insert 16381 doubleCore),
        (1 + 1 / (q : ℚ)) := by
      norm_num [largeCasePrimes, doubleCore, Finset.prod_insert, Finset.prod_singleton]
    exact Nat.succ_le_of_lt (lower_prod_cutoff hP hz E
      (Finset.insert_subset h194671 (Finset.insert_subset h16381 hT)) hb p hp hnot)
  · intro h16921 h131071 p hp hnot
    have hb : (2 : ℚ) ≤ (1 + 1 / (4529541 : ℚ)) * ∏ q ∈ insert 131071 (insert 16921 doubleCore),
        (1 + 1 / (q : ℚ)) := by
      norm_num [largeCasePrimes, doubleCore, Finset.prod_insert, Finset.prod_singleton]
    exact Nat.succ_le_of_lt (lower_prod_cutoff hP hz E
      (Finset.insert_subset h131071 (Finset.insert_subset h16921 hT)) hb p hp hnot)
  · intro h16927 h131071 p hp hnot
    have hb : (2 : ℚ) ≤ (1 + 1 / (4137021 : ℚ)) * ∏ q ∈ insert 131071 (insert 16927 doubleCore),
        (1 + 1 / (q : ℚ)) := by
      norm_num [largeCasePrimes, doubleCore, Finset.prod_insert, Finset.prod_singleton]
    exact Nat.succ_le_of_lt (lower_prod_cutoff hP hz E
      (Finset.insert_subset h131071 (Finset.insert_subset h16927 hT)) hb p hp hnot)

/-- The balance in the double-extension case leaves three disjoint possibilities. -/
theorem exactly_one_next_prime {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 5 ≤ e)
    (hS : largeCasePrimes ⊆ P) (h8191 : 8191 ∈ P) (h8461 : 8461 ∈ P) :
    (16381 ∈ P ∧ 16921 ∉ P ∧ 16927 ∉ P) ∨
    (16921 ∈ P ∧ 16381 ∉ P ∧ 16927 ∉ P) ∨
    (16927 ∈ P ∧ 16381 ∉ P ∧ 16921 ∉ P) := by
  have hb81 := (additional_prime_bounds_after_branches hP E hS h8191 h8461).1
  have hb21 := (extension_prime_bounds hP E hS h8191 h8461).1
  have hb27 := (extension_prime_bounds hP E hS h8191 h8461).2
  rcases one_next_prime hP E hm4 hm he hS h8461 with h81 | h21 | h27
  · exact Or.inl ⟨h81,
      fun h => (by decide : ¬ 169430 ≤ 16921) (hb81 h81 16921 h (by decide)),
      fun h => (by decide : ¬ 169430 ≤ 16927) (hb81 h81 16927 h (by decide))⟩
  · exact Or.inr (Or.inl ⟨h21,
      fun h => (by decide : ¬ 127385 ≤ 16381) (hb21 h21 16381 h (by decide)),
      fun h => (by decide : ¬ 127385 ≤ 16927) (hb21 h21 16927 h (by decide))⟩)
  · exact Or.inr (Or.inr ⟨h27,
      fun h => (by decide : ¬ 127046 ≤ 16381) (hb27 h27 16381 h (by decide)),
      fun h => (by decide : ¬ 127046 ≤ 16921) (hb27 h27 16921 h (by decide))⟩)

/-- With both 8191 and 8461 dividing the large H2 solution, exactly one
of 16381, 16921 and 16927 divides it. -/
theorem exactly_one_next_divisor {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 23)
    (he : n.factorization 23 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) (h8191 : 8191 ∣ n) (h8461 : 8461 ∣ n) :
    (16381 ∣ n ∧ ¬ 16921 ∣ n ∧ ¬ 16927 ∣ n) ∨
    (16921 ∣ n ∧ ¬ 16381 ∣ n ∧ ¬ 16927 ∣ n) ∨
    (16927 ∣ n ∧ ¬ 16381 ∣ n ∧ ¬ 16921 ∣ n) := by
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
  have transfer (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hp23 : p ≠ 23) :
      p ∈ P ↔ p ∣ n :=
    ⟨dvd_of_mem p, memP p hp hp2 hp23⟩
  have h81 := transfer 16381 (by norm_num) (by decide) (by decide)
  have h21 := transfer 16921 (by norm_num) (by decide) (by decide)
  have h27 := transfer 16927 (by norm_num) (by decide) (by decide)
  rcases exactly_one_next_prime hP E h4 hm22 he5 hCore h8191P h8461P with
    ⟨hp, hq, hr⟩ | ⟨hp, hq, hr⟩ | ⟨hp, hq, hr⟩
  · exact Or.inl ⟨h81.mp hp, fun hd => hq (h21.mpr hd), fun hd => hr (h27.mpr hd)⟩
  · exact Or.inr (Or.inl ⟨h21.mp hp, fun hd => hq (h81.mpr hd), fun hd => hr (h27.mpr hd)⟩)
  · exact Or.inr (Or.inr ⟨h27.mp hp, fun hd => hq (h81.mpr hd), fun hd => hr (h21.mpr hd)⟩)

end OMA.Erdos1052Z23BothExtensions

namespace OMA.Erdos1052Z23BothExtensions

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1
  (odd_half_divisor)
open OMA.Erdos1052Z23Requires4231 (largeCasePrimes extension_prime_bounds)

/-- Every simple prime outside the three branches and the double core
is at least 127046. -/
theorem uniform_additional_prime_bound {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 5 ≤ e)
    (hS : largeCasePrimes ⊆ P) (h8191 : 8191 ∈ P) (h8461 : 8461 ∈ P) :
    ∀ p ∈ P, p ∉ ({16381, 16921, 16927} : Finset ℕ) ∪ doubleCore → 127046 ≤ p := by
  intro p hp hnew
  have hne {q : ℕ} (hq : q ∈ ({16381, 16921, 16927} : Finset ℕ)) :
      p ∉ insert q doubleCore := by
    intro h
    rcases Finset.mem_insert.mp h with rfl | h
    · exact hnew (Finset.mem_union_left _ hq)
    · exact hnew (Finset.mem_union_right _ h)
  rcases one_next_prime hP E hm4 hm he hS h8461 with h81 | h21 | h27
  · exact (by decide : 127046 ≤ 169430).trans
      ((additional_prime_bounds_after_branches hP E hS h8191 h8461).1 h81 p hp (hne (by decide)))
  · exact (by decide : 127046 ≤ 127385).trans
      ((extension_prime_bounds hP E hS h8191 h8461).1 h21 p hp (hne (by decide)))
  · exact (extension_prime_bounds hP E hS h8191 h8461).2 h27 p hp (hne (by decide))

set_option maxRecDepth 8192 in
set_option exponentiation.threshold 2048 in
/-- Three more odd indices are excluded when 8191 and 8461 occur together. -/
theorem odd_indices_excluded {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 5 ≤ e)
    (hS : largeCasePrimes ⊆ P) (h8191 : 8191 ∈ P) (h8461 : 8461 ∈ P) :
    (¬ 439 ∣ m / 2) ∧ (¬ 751 ∣ m / 2) ∧ (¬ 1291 ∣ m / 2) := by
  have hz : Nat.Prime 23 := by norm_num
  have hK : ∀ c : ℕ, c.Prime → c ∣ 23 ^ e → c ∈ ({23} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨F1, F2, _, _, _, _, _, _⟩ := facts hP hK E
  have hroot {q d : ℕ} (hq : q.Prime) (h2 : q ≠ 2) (h23 : q ≠ 23)
      (hbase : q ∣ 4 ^ d + 1) (hd : d ∣ m / 2) : q ∈ P :=
    F2 q hq h2 (Finset.notMem_singleton.mpr h23) (hbase.trans (odd_half_divisor hm4 hd))
  have hB := uniform_additional_prime_bound hP E hm4 hm he hS h8191 h8461
  refine ⟨?_, ?_, ?_⟩
  · intro hd
    have h695377 := hroot (q := 695377) (by norm_num) (by decide) (by decide) (by decide) hd
    have h37 : 37 ∈ P := F1 37 (by norm_num) (by decide) (by decide) 695377 h695377 (by decide)
    exact (by decide : ¬ 127046 ≤ 37) (hB 37 h37 (by decide))
  · intro hd
    have h9013 := hroot (q := 9013) (by norm_num) (by decide) (by decide) (by decide) hd
    exact (by decide : ¬ 127046 ≤ 9013) (hB 9013 h9013 (by decide))
  · intro hd
    have h15493 := hroot (q := 15493) (by norm_num) (by decide) (by decide) (by decide) hd
    exact (by decide : ¬ 127046 ≤ 15493) (hB 15493 h15493 (by decide))

end OMA.Erdos1052Z23BothExtensions
