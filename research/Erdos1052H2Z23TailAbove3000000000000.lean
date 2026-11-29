import Erdos1052H2Z23TailAbove17179869184

namespace OMA.Erdos1052Z23With16927And524287

open scoped BigOperators
open OMA.Erdos1052Z23BothExtensions (leafExceptions mersenneExceptions)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (two_pow_mul_pow_of_odd_primes_eq zleaf_bound fiber_bound B_nonneg)

private def ratio (p : ℕ) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 1)
private def layerCutoff : Fin 9 → ℕ := ![43, 39, 42, 30, 25, 21, 15, 12, 7]

-- Record proper divisors for the candidate leaves in the nine finite layers.
private def rowDivisors (j : ℕ) : Array ℕ :=
  match j with
  | 0 => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 7, 3, 11, 3, 2053, 3]
  | 1 => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19687, 3, 97, 3, 7, 3, 17]
  | 2 => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 7, 3, 197, 3, 43, 3, 7, 3, 2741, 3, 11, 3, 7]
  | 3 => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 71, 3, 47, 3, 7, 3]
  | 4 => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 11, 3, 7, 3, 509, 3]
  | 5 => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 3, 31, 3, 919, 3, 7]
  | 6 => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 3, 96221, 3, 7, 3]
  | 7 => #[0, 0, 0, 0, 0, 0, 3, 7, 3, 225601, 3, 31, 3]
  | 8 => #[0, 3, 7253, 3, 43, 3, 7, 3]
  | _ => #[]

private def leafValue (j : Fin 9) (k : Fin 44) : ℕ :=
  2 ^ (k : ℕ) * 23 ^ ((j : ℕ) + 1) - 1

private def verifiedCell (j : Fin 9) (k : Fin 44) : Bool :=
  let p := leafValue j k
  let d := (rowDivisors j).getD k 0
  if 1 ≤ (k : ℕ) ∧ (k : ℕ) ≤ layerCutoff j ∧ 3000000000000 ≤ p ∧ p ≠ 3266054193151 then
    decide (1 < d ∧ d < p ∧ d ∣ p)
  else true

private theorem verified_rows (j : Fin 9) : (List.finRange 44).all (verifiedCell j) = true := by
  fin_cases j <;> rfl

private theorem no_early_large_leaf (j : Fin 9) (k : Fin 44)
    (hk : 1 ≤ (k : ℕ)) (hCut : (k : ℕ) ≤ layerCutoff j) (hlo : 3000000000000 ≤ leafValue j k)
    (hne : leafValue j k ≠ 3266054193151) :
    ¬ (leafValue j k).Prime := by
  have hs := verified_rows j
  simp only [List.all_eq_true] at hs
  have hv := hs k (by simp)
  have hcond : 1 ≤ (k : ℕ) ∧ (k : ℕ) ≤ layerCutoff j ∧ 3000000000000 ≤ leafValue j k ∧ leafValue j k ≠ 3266054193151 := ⟨hk, hCut, hlo, hne⟩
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


/-- The product bound for leaves beyond 3000000000000 in the nine finite layers and their tail. -/
def leafTailAbove3000000000000 : ℚ :=
  (202310139510784 / 202310139510782) *
    (290820825546752 / 290820825546750) *
    (53511031900602368 / 53511031900602366) *
    (300476985769984 / 300476985769982) *
    (215967833522176 / 215967833522174) *
    (310453760688128 / 310453760688126) *
    (111569320247296 / 111569320247294) *
    (320761795710976 / 320761795710974) *
    (230547540667264 / 230547540667262) *
    (41426511213649 / 41426511213646)

private theorem large_leaf_tail {R : Finset ℕ}
    (hRp : ∀ x ∈ R, x.Prime) (hRlo : ∀ x ∈ R, 3000000000000 ≤ x)
    (hRno : ∀ x ∈ R, x ≠ 3266054193151)
    (hform : ∀ x ∈ R, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ x + 1 = 2 ^ k * 23 ^ j) :
    ∏ x ∈ R, ratio x ≤ leafTailAbove3000000000000 := by
  classical
  choose! K J hKJ using hform
  let g := fun x => min (J x) 10
  let D := fun j => R.filter (fun x => g x = j)
  have hmap : ∀ x ∈ R, g x ∈ ({1, 2, 3, 4, 5, 6, 7, 8, 9, 10} : Finset ℕ) := by
    intro x hx
    have h := (hKJ x hx).2.1
    simp only [Finset.mem_insert, Finset.mem_singleton, g]
    omega
  have hsplit : ∏ x ∈ R, ratio x =
      ∏ j ∈ ({1, 2, 3, 4, 5, 6, 7, 8, 9, 10} : Finset ℕ), ∏ x ∈ D j, ratio x :=
    (Finset.prod_fiberwise_of_maps_to hmap ratio).symm
  have hL (j : Fin 9) :
      ∏ x ∈ D ((j : ℕ) + 1), ratio x ≤
        (((2 ^ layerCutoff j * 23 ^ ((j : ℕ) + 1) : ℕ) : ℚ) /
          (((2 ^ layerCutoff j * 23 ^ ((j : ℕ) + 1) : ℕ) : ℚ) - 2)) := by
    have hPos : 3 ≤ 2 ^ layerCutoff j * 23 ^ ((j : ℕ) + 1) := by fin_cases j <;> decide
    refine shifted_fiber_bound hPos ?_
    intro x hx
    obtain ⟨hxR, hgj⟩ := Finset.mem_filter.mp hx
    have hjx : J x = (j : ℕ) + 1 := by
      change min (J x) 10 = (j : ℕ) + 1 at hgj
      have := j.isLt
      omega
    obtain ⟨hk, _, he⟩ := hKJ x hxR
    rw [hjx] at he
    refine ⟨K x, ?_, he⟩
    by_contra! hHit
    have hMax : layerCutoff j ≤ 43 := by fin_cases j <;> decide
    let k : Fin 44 := ⟨K x, (hHit.trans hMax).trans_lt (by decide)⟩
    have heq : leafValue j k = x := by
      dsimp [leafValue, k]
      omega
    exact no_early_large_leaf j k hk hHit (heq.symm ▸ hRlo x hxR)
      (heq.symm ▸ hRno x hxR) (heq.symm ▸ hRp x hxR)
  have hN1 : (2 ^ layerCutoff 0 * 23 ^ ((0 : Fin 9).val + 1) : ℕ) = 202310139510784 := by decide
  have h1 := hL 0
  rw [hN1] at h1
  have hN2 : (2 ^ layerCutoff 1 * 23 ^ ((1 : Fin 9).val + 1) : ℕ) = 290820825546752 := by decide
  have h2 := hL 1
  rw [hN2] at h2
  have hN3 : (2 ^ layerCutoff 2 * 23 ^ ((2 : Fin 9).val + 1) : ℕ) = 53511031900602368 := by decide
  have h3 := hL 2
  rw [hN3] at h3
  have hN4 : (2 ^ layerCutoff 3 * 23 ^ ((3 : Fin 9).val + 1) : ℕ) = 300476985769984 := by decide
  have h4 := hL 3
  rw [hN4] at h4
  have hN5 : (2 ^ layerCutoff 4 * 23 ^ ((4 : Fin 9).val + 1) : ℕ) = 215967833522176 := by decide
  have h5 := hL 4
  rw [hN5] at h5
  have hN6 : (2 ^ layerCutoff 5 * 23 ^ ((5 : Fin 9).val + 1) : ℕ) = 310453760688128 := by decide
  have h6 := hL 5
  rw [hN6] at h6
  have hN7 : (2 ^ layerCutoff 6 * 23 ^ ((6 : Fin 9).val + 1) : ℕ) = 111569320247296 := by decide
  have h7 := hL 6
  rw [hN7] at h7
  have hN8 : (2 ^ layerCutoff 7 * 23 ^ ((7 : Fin 9).val + 1) : ℕ) = 320761795710976 := by decide
  have h8 := hL 7
  rw [hN8] at h8
  have hN9 : (2 ^ layerCutoff 8 * 23 ^ ((8 : Fin 9).val + 1) : ℕ) = 230547540667264 := by decide
  have h9 := hL 8
  rw [hN9] at h9
  have h10 : ∏ x ∈ D 10, ratio x ≤ (23 : ℚ) ^ 10 / ((23 : ℚ) ^ 10 - 3) := by
    apply zleaf_bound (z := 23) (by decide) 10 (by decide)
    intro x hx
    obtain ⟨hxR, hgj⟩ := Finset.mem_filter.mp hx
    change min (J x) 10 = 10 at hgj
    obtain ⟨hk, _, he⟩ := hKJ x hxR
    exact ⟨K x, J x, hk, by omega, he⟩
  have hn (j : ℕ) : 0 ≤ ∏ x ∈ D j, ratio x :=
    Finset.prod_nonneg fun x hx => B_nonneg (hRp x (Finset.mem_filter.mp hx).1).one_lt.le
  rw [hsplit, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_singleton]
  norm_num at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  have h9_10 := mul_le_mul h9 h10 (hn 10) (by norm_num)
  have h8_9_10 := mul_le_mul h8 h9_10 (mul_nonneg (hn 9) (hn 10)) (by norm_num)
  have h7_8_9_10 := mul_le_mul h7 h8_9_10 (mul_nonneg (hn 8) (mul_nonneg (hn 9) (hn 10))) (by norm_num)
  have h6_7_8_9_10 := mul_le_mul h6 h7_8_9_10 (mul_nonneg (hn 7) (mul_nonneg (hn 8) (mul_nonneg (hn 9) (hn 10)))) (by norm_num)
  have h5_6_7_8_9_10 := mul_le_mul h5 h6_7_8_9_10 (mul_nonneg (hn 6) (mul_nonneg (hn 7) (mul_nonneg (hn 8) (mul_nonneg (hn 9) (hn 10))))) (by norm_num)
  have h4_5_6_7_8_9_10 := mul_le_mul h4 h5_6_7_8_9_10 (mul_nonneg (hn 5) (mul_nonneg (hn 6) (mul_nonneg (hn 7) (mul_nonneg (hn 8) (mul_nonneg (hn 9) (hn 10)))))) (by norm_num)
  have h3_4_5_6_7_8_9_10 := mul_le_mul h3 h4_5_6_7_8_9_10 (mul_nonneg (hn 4) (mul_nonneg (hn 5) (mul_nonneg (hn 6) (mul_nonneg (hn 7) (mul_nonneg (hn 8) (mul_nonneg (hn 9) (hn 10))))))) (by norm_num)
  have h2_3_4_5_6_7_8_9_10 := mul_le_mul h2 h3_4_5_6_7_8_9_10 (mul_nonneg (hn 3) (mul_nonneg (hn 4) (mul_nonneg (hn 5) (mul_nonneg (hn 6) (mul_nonneg (hn 7) (mul_nonneg (hn 8) (mul_nonneg (hn 9) (hn 10)))))))) (by norm_num)
  have h1_2_3_4_5_6_7_8_9_10 := mul_le_mul h1 h2_3_4_5_6_7_8_9_10 (mul_nonneg (hn 2) (mul_nonneg (hn 3) (mul_nonneg (hn 4) (mul_nonneg (hn 5) (mul_nonneg (hn 6) (mul_nonneg (hn 7) (mul_nonneg (hn 8) (mul_nonneg (hn 9) (hn 10))))))))) (by norm_num)
  norm_num [leafTailAbove3000000000000] at h1_2_3_4_5_6_7_8_9_10 ⊢
  exact h1_2_3_4_5_6_7_8_9_10

/-- The low leaves plus the first large prime in the third layer. -/
def leafExceptionsWith3266054193151 : Finset ℕ := insert 3266054193151 leafExceptions

theorem zleaf_product_above_3000000000000 (β : ℕ → ℚ) {T : Finset ℕ} (hTp : ∀ p ∈ T, p.Prime ∧ p ≠ 2)
    (hform : ∀ p ∈ T, 23 ∣ p + 1 ∧ ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p + 1 → c = 23)
    (hβ : ∀ p ∈ T, 1 ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (hD : ∀ p ∈ leafExceptionsWith3266054193151, 1 ≤ β p)
    (hlo : ∀ p ∈ T, p ∉ leafExceptionsWith3266054193151 → 3000000000000 ≤ p) :
    ∏ p ∈ T, β p ≤ (∏ p ∈ leafExceptionsWith3266054193151, β p) * leafTailAbove3000000000000 := by
  let R := T.filter (fun p => p ∉ leafExceptionsWith3266054193151)
  have hR (p : ℕ) (hp : p ∈ R) : p ∈ T := (Finset.mem_filter.mp hp).1
  have htail := large_leaf_tail (R := R) (fun p hp => (hTp p (hR p hp)).1)
    (fun p hp => hlo p (hR p hp) (Finset.mem_filter.mp hp).2)
    (fun p hp heq => (Finset.mem_filter.mp hp).2 (heq ▸
      (Finset.mem_insert_self _ _ : 3266054193151 ∈ leafExceptionsWith3266054193151)))
    (fun p hp => by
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

-- Proper divisors for the Mersenne values in the interval.
private def mersenneDivisor : Array ℕ := #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 431, 3, 7, 3, 2351, 3, 127, 3, 7, 3, 6361, 3, 23, 3, 7, 3, 179951, 3]

private def checkMersenneCell (k : Fin 61) : Bool :=
  let p := 2 ^ (k : ℕ) - 1
  let d := mersenneDivisor.getD k 0
  if 3000000000000 ≤ p then decide (1 < d ∧ d < p ∧ d ∣ p) else true

set_option maxRecDepth 16384 in
private theorem checkMersenneCells : (List.finRange 61).all checkMersenneCell = true := by
  rfl

private theorem no_early_mersenne (k : Fin 61) (hlo : 3000000000000 ≤ 2 ^ (k : ℕ) - 1) :
    ¬ (2 ^ (k : ℕ) - 1).Prime := by
  have h := (List.all_eq_true.mp checkMersenneCells) k (by simp)
  have hd : 1 < mersenneDivisor.getD k 0 ∧ mersenneDivisor.getD k 0 < 2 ^ (k : ℕ) - 1 ∧
      mersenneDivisor.getD k 0 ∣ 2 ^ (k : ℕ) - 1 := by
    apply of_decide_eq_true
    simpa only [checkMersenneCell, if_pos hlo] using h
  exact Nat.not_prime_of_dvd_of_lt hd.2.2 hd.1 hd.2.1

/-- Bound the Mersenne contribution above 3000000000000 by the tail after exponent 60. -/
theorem mersenne_product_above_3000000000000 (β : ℕ → ℚ) {T : Finset ℕ}
    (hTp : ∀ p ∈ T, p.Prime) (hform : ∀ p ∈ T, ∃ k, p + 1 = 2 ^ k)
    (hβ : ∀ p ∈ T, 1 ≤ β p ∧ β p ≤ ratio p)
    (hD : ∀ p ∈ mersenneExceptions, 1 ≤ β p)
    (hlo : ∀ p ∈ T, p ∉ mersenneExceptions → 3000000000000 ≤ p) :
    ∏ p ∈ T, β p ≤ (∏ p ∈ mersenneExceptions, β p) * (576460752303423488 / 576460752303423487) := by
  have hform' : ∀ p ∈ T.filter (fun p => p ∉ mersenneExceptions),
      ∃ k, 60 < k ∧ p + 1 = 2 ^ k * 1 := by
    intro p hp
    obtain ⟨hpT, hpD⟩ := Finset.mem_filter.mp hp
    obtain ⟨k, hk⟩ := hform p hpT
    have hpLo := hlo p hpT hpD
    refine ⟨k, ?_, by simpa using hk⟩
    by_contra! hle
    let i : Fin 61 := ⟨k, Nat.lt_succ_of_le hle⟩
    have heq : p = 2 ^ (i : ℕ) - 1 := by
      dsimp [i]
      clear * - hk
      omega
    exact no_early_mersenne i (heq ▸ hpLo) (heq ▸ hTp p hpT)
  have htail := shifted_fiber_bound (s := 60) (u := 1) (by decide) hform'
  norm_num at htail
  exact (split_product β hβ hD).trans (mul_le_mul_of_nonneg_left htail
    (Finset.prod_nonneg fun p hp => zero_le_one.trans (hD p hp)))

end OMA.Erdos1052Z23With16927And524287
