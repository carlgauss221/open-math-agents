import Erdos1052H2Z23TailAbove300475393654784

namespace OMA.Erdos1052Z23With16927And524287

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (two_pow_mul_pow_of_odd_primes_eq zleaf_bound fiber_bound B_nonneg)

private def ratio (p : ℕ) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 1)
private def layerCutoff : Fin 11 → ℕ := ![49, 44, 46, 41, 37, 32, 28, 23, 17, 14, 12]

private def extraExceptions : Finset ℕ := {1618481116086271, 1163283302187007, 214044127602409471, 442302123053416447, 29510085205409791}

-- Record proper divisors for the candidate leaves in the eleven finite layers.
private def rowDivisors (j : ℕ) : Array ℕ :=
  match j with
  | 0 => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 3, 0, 3, 9739, 3]
  | 1 => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 3, 7, 3]
  | 2 => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 7, 3, 2741, 3, 11, 3, 7, 3, 0, 3, 283]
  | 3 => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 73, 3, 31, 3, 7, 3, 1601, 3, 4273, 3, 7]
  | 4 => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 3, 7, 3, 11, 3, 503, 3, 7, 3, 0, 3]
  | 5 => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 3, 460543, 3, 433, 3, 7, 3, 17, 3, 4169688041, 3]
  | 6 => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 41, 3, 7, 3, 19, 3, 103, 3, 7, 3, 29]
  | 7 => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 7, 3, 71, 3, 73, 3, 7, 3, 31, 3, 233]
  | 8 => #[0, 0, 0, 0, 0, 0, 0, 0, 6451, 3, 11, 3, 7, 3, 0, 3, 29, 3]
  | 9 => #[0, 0, 0, 17, 3, 7, 3, 233, 3, 586009, 3, 7, 3, 79, 3]
  | 10 => #[0, 3, 263, 3, 7, 3, 5507, 3, 51192587, 3, 7, 3, 2851]
  | _ => #[]

private def leafValue (j : Fin 11) (k : Fin 50) : ℕ :=
  2 ^ (k : ℕ) * 23 ^ ((j : ℕ) + 1) - 1

private def verifiedCell (j : Fin 11) (k : Fin 50) : Bool :=
  let p := leafValue j k
  let d := (rowDivisors j).getD k 0
  if 1 ≤ (k : ℕ) ∧ (k : ℕ) ≤ layerCutoff j ∧ 300475393654784 ≤ p ∧ p ∉ extraExceptions then
    decide (1 < d ∧ d < p ∧ d ∣ p)
  else true

private theorem verified_rows (j : Fin 11) : (List.finRange 50).all (verifiedCell j) = true := by
  fin_cases j <;> rfl

private theorem no_early_large_leaf (j : Fin 11) (k : Fin 50)
    (hk : 1 ≤ (k : ℕ)) (hCut : (k : ℕ) ≤ layerCutoff j) (hlo : 300475393654784 ≤ leafValue j k)
    (hne : leafValue j k ∉ extraExceptions) :
    ¬ (leafValue j k).Prime := by
  have hs := verified_rows j
  simp only [List.all_eq_true] at hs
  have hv := hs k (by simp)
  have hcond : 1 ≤ (k : ℕ) ∧ (k : ℕ) ≤ layerCutoff j ∧ 300475393654784 ≤ leafValue j k ∧ leafValue j k ∉ extraExceptions := ⟨hk, hCut, hlo, hne⟩
  have hdv : 1 < (rowDivisors j).getD k 0 ∧ (rowDivisors j).getD k 0 < leafValue j k ∧
      (rowDivisors j).getD k 0 ∣ leafValue j k := by
    apply of_decide_eq_true
    simpa only [verifiedCell, if_pos hcond] using hv
  exact Nat.not_prime_of_dvd_of_lt hdv.2.2 hdv.1 hdv.2.1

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

/-- The product bound for leaves beyond 300475393654784 in the eleven finite layers and their tail. -/
def finerLeafRemainderAbove300475393654784 : ℚ :=
  (12947848928690176 / 12947848928690174) *
    (9306266417496064 / 9306266417496062) *
    (856176510409637888 / 856176510409637886) *
    (615376866856927232 / 615376866856927230) *
    (884604246106832896 / 884604246106832894) *
    (635809301889286144 / 635809301889286142) *
    (913975871465848832 / 913975871465848830) *
    (656920157616078848 / 656920157616078846) *
    (236080681643278336 / 236080681643278334) *
    (678731959724425216 / 678731959724425214) *
    (3902708768415444992 / 3902708768415444990) *
    (21914624432020321 / 21914624432020318)

private theorem large_leaf_remainder {R : Finset ℕ}
    (hRp : ∀ x ∈ R, x.Prime) (hRlo : ∀ x ∈ R, 300475393654784 ≤ x)
    (hnex : ∀ x ∈ R, x ∉ extraExceptions)
    (hform : ∀ x ∈ R, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ x + 1 = 2 ^ k * 23 ^ j) :
    ∏ x ∈ R, ratio x ≤ finerLeafRemainderAbove300475393654784 := by
  classical
  choose! K J hKJ using hform
  let g := fun x => min (J x) 12
  let D := fun j => R.filter (fun x => g x = j)
  have hmap : ∀ x ∈ R, g x ∈ ({1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12} : Finset ℕ) := by
    intro x hx
    have h := (hKJ x hx).2.1
    simp only [Finset.mem_insert, Finset.mem_singleton, g]
    omega
  have hsplit : ∏ x ∈ R, ratio x =
      ∏ j ∈ ({1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12} : Finset ℕ), ∏ x ∈ D j, ratio x :=
    (Finset.prod_fiberwise_of_maps_to hmap ratio).symm
  have hL (j : Fin 11) :
      ∏ x ∈ D ((j : ℕ) + 1), ratio x ≤
        (((2 ^ layerCutoff j * 23 ^ ((j : ℕ) + 1) : ℕ) : ℚ) /
          (((2 ^ layerCutoff j * 23 ^ ((j : ℕ) + 1) : ℕ) : ℚ) - 2)) := by
    have hPos : 3 ≤ 2 ^ layerCutoff j * 23 ^ ((j : ℕ) + 1) := by fin_cases j <;> decide
    refine shifted_fiber_bound hPos ?_
    intro x hx
    obtain ⟨hxR, hgj⟩ := Finset.mem_filter.mp hx
    have hjx : J x = (j : ℕ) + 1 := by
      change min (J x) 12 = (j : ℕ) + 1 at hgj
      have := j.isLt
      omega
    obtain ⟨hk, _, he⟩ := hKJ x hxR
    rw [hjx] at he
    refine ⟨K x, ?_, he⟩
    by_contra! hHit
    have hMax : layerCutoff j ≤ 49 := by fin_cases j <;> decide
    let k : Fin 50 := ⟨K x, (hHit.trans hMax).trans_lt (by decide)⟩
    have heq : leafValue j k = x := by
      dsimp [leafValue, k]
      omega
    exact no_early_large_leaf j k hk hHit (heq.symm ▸ hRlo x hxR) (heq.symm ▸ hnex x hxR) (heq.symm ▸ hRp x hxR)
  have hN1 : (2 ^ layerCutoff 0 * 23 ^ ((0 : Fin 11).val + 1) : ℕ) = 12947848928690176 := by decide
  have h1 := hL 0
  rw [hN1] at h1
  have hN2 : (2 ^ layerCutoff 1 * 23 ^ ((1 : Fin 11).val + 1) : ℕ) = 9306266417496064 := by decide
  have h2 := hL 1
  rw [hN2] at h2
  have hN3 : (2 ^ layerCutoff 2 * 23 ^ ((2 : Fin 11).val + 1) : ℕ) = 856176510409637888 := by decide
  have h3 := hL 2
  rw [hN3] at h3
  have hN4 : (2 ^ layerCutoff 3 * 23 ^ ((3 : Fin 11).val + 1) : ℕ) = 615376866856927232 := by decide
  have h4 := hL 3
  rw [hN4] at h4
  have hN5 : (2 ^ layerCutoff 4 * 23 ^ ((4 : Fin 11).val + 1) : ℕ) = 884604246106832896 := by decide
  have h5 := hL 4
  rw [hN5] at h5
  have hN6 : (2 ^ layerCutoff 5 * 23 ^ ((5 : Fin 11).val + 1) : ℕ) = 635809301889286144 := by decide
  have h6 := hL 5
  rw [hN6] at h6
  have hN7 : (2 ^ layerCutoff 6 * 23 ^ ((6 : Fin 11).val + 1) : ℕ) = 913975871465848832 := by decide
  have h7 := hL 6
  rw [hN7] at h7
  have hN8 : (2 ^ layerCutoff 7 * 23 ^ ((7 : Fin 11).val + 1) : ℕ) = 656920157616078848 := by decide
  have h8 := hL 7
  rw [hN8] at h8
  have hN9 : (2 ^ layerCutoff 8 * 23 ^ ((8 : Fin 11).val + 1) : ℕ) = 236080681643278336 := by decide
  have h9 := hL 8
  rw [hN9] at h9
  have hN10 : (2 ^ layerCutoff 9 * 23 ^ ((9 : Fin 11).val + 1) : ℕ) = 678731959724425216 := by decide
  have h10 := hL 9
  rw [hN10] at h10
  have hN11 : (2 ^ layerCutoff 10 * 23 ^ ((10 : Fin 11).val + 1) : ℕ) = 3902708768415444992 := by decide
  have h11 := hL 10
  rw [hN11] at h11
  have h12 : ∏ x ∈ D 12, ratio x ≤ (23 : ℚ) ^ 12 / ((23 : ℚ) ^ 12 - 3) := by
    apply zleaf_bound (z := 23) (by decide) 12 (by decide)
    intro x hx
    obtain ⟨hxR, hgj⟩ := Finset.mem_filter.mp hx
    change min (J x) 12 = 12 at hgj
    obtain ⟨hk, _, he⟩ := hKJ x hxR
    exact ⟨K x, J x, hk, by omega, he⟩
  have hn (j : ℕ) : 0 ≤ ∏ x ∈ D j, ratio x :=
    Finset.prod_nonneg fun x hx => B_nonneg (hRp x (Finset.mem_filter.mp hx).1).one_lt.le
  rw [hsplit,
    Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
  norm_num at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  have h11_12 := mul_le_mul h11 h12 (hn 12) (by norm_num)
  have h10_11_12 := mul_le_mul h10 h11_12 (mul_nonneg (hn 11) (hn 12)) (by norm_num)
  have h9_10_11_12 := mul_le_mul h9 h10_11_12 (mul_nonneg (hn 10) (mul_nonneg (hn 11) (hn 12))) (by norm_num)
  have h8_9_10_11_12 := mul_le_mul h8 h9_10_11_12 (mul_nonneg (hn 9) (mul_nonneg (hn 10) (mul_nonneg (hn 11) (hn 12)))) (by norm_num)
  have h7_8_9_10_11_12 := mul_le_mul h7 h8_9_10_11_12 (mul_nonneg (hn 8) (mul_nonneg (hn 9) (mul_nonneg (hn 10) (mul_nonneg (hn 11) (hn 12))))) (by norm_num)
  have h6_7_8_9_10_11_12 := mul_le_mul h6 h7_8_9_10_11_12 (mul_nonneg (hn 7) (mul_nonneg (hn 8) (mul_nonneg (hn 9) (mul_nonneg (hn 10) (mul_nonneg (hn 11) (hn 12)))))) (by norm_num)
  have h5_6_7_8_9_10_11_12 := mul_le_mul h5 h6_7_8_9_10_11_12 (mul_nonneg (hn 6) (mul_nonneg (hn 7) (mul_nonneg (hn 8) (mul_nonneg (hn 9) (mul_nonneg (hn 10) (mul_nonneg (hn 11) (hn 12))))))) (by norm_num)
  have h4_5_6_7_8_9_10_11_12 := mul_le_mul h4 h5_6_7_8_9_10_11_12 (mul_nonneg (hn 5) (mul_nonneg (hn 6) (mul_nonneg (hn 7) (mul_nonneg (hn 8) (mul_nonneg (hn 9) (mul_nonneg (hn 10) (mul_nonneg (hn 11) (hn 12)))))))) (by norm_num)
  have h3_4_5_6_7_8_9_10_11_12 := mul_le_mul h3 h4_5_6_7_8_9_10_11_12 (mul_nonneg (hn 4) (mul_nonneg (hn 5) (mul_nonneg (hn 6) (mul_nonneg (hn 7) (mul_nonneg (hn 8) (mul_nonneg (hn 9) (mul_nonneg (hn 10) (mul_nonneg (hn 11) (hn 12))))))))) (by norm_num)
  have h2_3_4_5_6_7_8_9_10_11_12 := mul_le_mul h2 h3_4_5_6_7_8_9_10_11_12 (mul_nonneg (hn 3) (mul_nonneg (hn 4) (mul_nonneg (hn 5) (mul_nonneg (hn 6) (mul_nonneg (hn 7) (mul_nonneg (hn 8) (mul_nonneg (hn 9) (mul_nonneg (hn 10) (mul_nonneg (hn 11) (hn 12)))))))))) (by norm_num)
  have h1_2_3_4_5_6_7_8_9_10_11_12 := mul_le_mul h1 h2_3_4_5_6_7_8_9_10_11_12 (mul_nonneg (hn 2) (mul_nonneg (hn 3) (mul_nonneg (hn 4) (mul_nonneg (hn 5) (mul_nonneg (hn 6) (mul_nonneg (hn 7) (mul_nonneg (hn 8) (mul_nonneg (hn 9) (mul_nonneg (hn 10) (mul_nonneg (hn 11) (hn 12))))))))))) (by norm_num)
  norm_num [finerLeafRemainderAbove300475393654784] at h1_2_3_4_5_6_7_8_9_10_11_12 ⊢
  exact h1_2_3_4_5_6_7_8_9_10_11_12

/-- Tail above 300475393654784 with four more powers tested per finite layer. -/
def finerLeafTailAbove300475393654784 : ℚ :=
  (∏ p ∈ extraExceptions, ratio p) * finerLeafRemainderAbove300475393654784

private theorem large_leaf_tail {R : Finset ℕ}
    (hRp : ∀ x ∈ R, x.Prime) (hRlo : ∀ x ∈ R, 300475393654784 ≤ x)
    (hform : ∀ x ∈ R, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ x + 1 = 2 ^ k * 23 ^ j) :
    ∏ x ∈ R, ratio x ≤ finerLeafTailAbove300475393654784 := by
  have hOne : ∀ p : ℕ, 2 ≤ p → 1 ≤ ratio p := by
    intro p hp
    have h2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
    unfold ratio
    apply (le_div_iff₀ (show 0 < (p : ℚ) - 1 by linarith)).mpr
    linarith
  have hD : ∀ p ∈ extraExceptions, 1 ≤ ratio p :=
    fun p hp => hOne p ((by decide : ∀ q ∈ extraExceptions, 2 ≤ q) p hp)
  have hR : ∀ p ∈ R, 1 ≤ ratio p ∧ ratio p ≤ ratio p :=
    fun p hp => ⟨hOne p (hRp p hp).two_le, le_rfl⟩
  refine (split_product ratio hR hD).trans ?_
  unfold finerLeafTailAbove300475393654784
  apply mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun p hp => zero_le_one.trans (hD p hp))
  exact large_leaf_remainder
    (fun p hp => hRp p (Finset.mem_filter.mp hp).1)
    (fun p hp => hRlo p (Finset.mem_filter.mp hp).1)
    (fun p hp => (Finset.mem_filter.mp hp).2)
    (fun p hp => hform p (Finset.mem_filter.mp hp).1)

theorem zleaf_product_finer_above_300475393654784 (β : ℕ → ℚ) {T : Finset ℕ} (hTp : ∀ p ∈ T, p.Prime ∧ p ≠ 2)
    (hform : ∀ p ∈ T, 23 ∣ p + 1 ∧ ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p + 1 → c = 23)
    (hβ : ∀ p ∈ T, 1 ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (hD : ∀ p ∈ leafExceptionsWith223138640494591, 1 ≤ β p)
    (hlo : ∀ p ∈ T, p ∉ leafExceptionsWith223138640494591 → 300475393654784 ≤ p) :
    ∏ p ∈ T, β p ≤ (∏ p ∈ leafExceptionsWith223138640494591, β p) * finerLeafTailAbove300475393654784 := by
  let R := T.filter (fun p => p ∉ leafExceptionsWith223138640494591)
  have hR (p : ℕ) (hp : p ∈ R) : p ∈ T := (Finset.mem_filter.mp hp).1
  have htail := large_leaf_tail (R := R) (fun p hp => (hTp p (hR p hp)).1)
    (fun p hp => hlo p (hR p hp) (Finset.mem_filter.mp hp).2) (fun p hp => by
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

end OMA.Erdos1052Z23With16927And524287
