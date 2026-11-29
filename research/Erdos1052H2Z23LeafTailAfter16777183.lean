import Erdos1052H2Z23After1685503

namespace OMA.Erdos1052Z23With16927And524287

open scoped BigOperators
open OMA.Erdos1052Z23BothExtensions (leafExceptions)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (two_pow_mul_pow_of_odd_primes_eq zleaf_bound fiber_bound B_nonneg)

private def ratio (p : ℕ) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 1)
private def layerCutoff : Fin 7 → ℕ := ![36, 20, 22, 20, 15, 12, 5]

-- Record proper divisors for the candidate leaves in the seven finite layers.
private def rowDivisors (j : ℕ) : Array ℕ :=
  match j with
  | 0 => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 3, 3673, 3, 11, 3, 7, 3, 19, 3, 29]
  | 2 => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 7, 3, 11, 3, 41]
  | 3 => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 31, 3, 167, 3, 7, 3, 257, 3]
  | 4 => #[0, 0, 0, 0, 0, 0, 0, 0, 19, 3, 7, 3, 29, 3, 1013, 3]
  | 5 => #[0, 0, 0, 7, 3, 17, 3, 31, 3, 7, 3, 26161, 3]
  | 6 => #[0, 3, 7, 3, 19, 3]
  | _ => #[]

private def leafValue (j : Fin 7) (k : Fin 37) : ℕ :=
  2 ^ (k : ℕ) * 23 ^ ((j : ℕ) + 1) - 1

private def verifiedCell (j : Fin 7) (k : Fin 37) : Bool :=
  let p := leafValue j k
  let d := (rowDivisors j).getD k 0
  if 1 ≤ (k : ℕ) ∧ (k : ℕ) ≤ layerCutoff j ∧ 1073741824 ≤ p then
    decide (1 < d ∧ d < p ∧ d ∣ p)
  else true

private theorem verified_rows (j : Fin 7) : (List.finRange 37).all (verifiedCell j) = true := by
  fin_cases j <;> rfl

private theorem no_early_large_leaf (j : Fin 7) (k : Fin 37)
    (hk : 1 ≤ (k : ℕ)) (hCut : (k : ℕ) ≤ layerCutoff j) (hlo : 1073741824 ≤ leafValue j k) :
    ¬ (leafValue j k).Prime := by
  have hs := verified_rows j
  simp only [List.all_eq_true] at hs
  have hv := hs k (by simp)
  have hcond : 1 ≤ (k : ℕ) ∧ (k : ℕ) ≤ layerCutoff j ∧ 1073741824 ≤ leafValue j k := ⟨hk,hCut,hlo⟩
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


/-- The product bound for leaves beyond 1073741824 in the seven finite layers and their tail. -/
def leafTailAfter16777183 : ℚ := (1580547964928 / 1580547964926) * (554696704 / 554696702) * (51032096768 / 51032096766) * (293434556416 / 293434556414) * (210906087424 / 210906087422) * (606355001344 / 606355001342) * (108954414304 / 108954414302) * (78310985281 / 78310985278)

private theorem large_leaf_tail {R : Finset ℕ}
    (hRp : ∀ x ∈ R, x.Prime) (hRlo : ∀ x ∈ R, 1073741824 ≤ x)
    (hform : ∀ x ∈ R, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ x + 1 = 2 ^ k * 23 ^ j) :
    ∏ x ∈ R, ratio x ≤ leafTailAfter16777183 := by
  classical
  choose! K J hKJ using hform
  let g := fun x => min (J x) 8
  let D := fun j => R.filter (fun x => g x = j)
  have hmap : ∀ x ∈ R, g x ∈ ({1, 2, 3, 4, 5, 6, 7, 8} : Finset ℕ) := by
    intro x hx
    have h := (hKJ x hx).2.1
    simp only [Finset.mem_insert, Finset.mem_singleton, g]
    omega
  have hsplit : ∏ x ∈ R, ratio x =
      ∏ j ∈ ({1, 2, 3, 4, 5, 6, 7, 8} : Finset ℕ), ∏ x ∈ D j, ratio x :=
    (Finset.prod_fiberwise_of_maps_to hmap ratio).symm
  have hL (j : Fin 7) :
      ∏ x ∈ D ((j : ℕ) + 1), ratio x ≤
        (((2 ^ layerCutoff j * 23 ^ ((j : ℕ) + 1) : ℕ) : ℚ) /
          (((2 ^ layerCutoff j * 23 ^ ((j : ℕ) + 1) : ℕ) : ℚ) - 2)) := by
    have hPos : 3 ≤ 2 ^ layerCutoff j * 23 ^ ((j : ℕ) + 1) := by fin_cases j <;> decide
    refine shifted_fiber_bound hPos ?_
    intro x hx
    obtain ⟨hxR, hgj⟩ := Finset.mem_filter.mp hx
    have hjx : J x = (j : ℕ) + 1 := by
      change min (J x) 8 = (j : ℕ) + 1 at hgj
      have := j.isLt
      omega
    obtain ⟨hk, _, he⟩ := hKJ x hxR
    rw [hjx] at he
    refine ⟨K x, ?_, he⟩
    by_contra! hHit
    have hMax : layerCutoff j ≤ 36 := by fin_cases j <;> decide
    let k : Fin 37 := ⟨K x, (hHit.trans hMax).trans_lt (by decide)⟩
    have heq : leafValue j k = x := by
      dsimp [leafValue, k]
      omega
    exact no_early_large_leaf j k hk hHit (heq.symm ▸ hRlo x hxR) (heq.symm ▸ hRp x hxR)
  have hN1 : (2 ^ layerCutoff 0 * 23 ^ ((0 : Fin 7).val + 1) : ℕ) = 1580547964928 := by decide
  have h1 := hL 0
  rw [hN1] at h1
  have hN2 : (2 ^ layerCutoff 1 * 23 ^ ((1 : Fin 7).val + 1) : ℕ) = 554696704 := by decide
  have h2 := hL 1
  rw [hN2] at h2
  have hN3 : (2 ^ layerCutoff 2 * 23 ^ ((2 : Fin 7).val + 1) : ℕ) = 51032096768 := by decide
  have h3 := hL 2
  rw [hN3] at h3
  have hN4 : (2 ^ layerCutoff 3 * 23 ^ ((3 : Fin 7).val + 1) : ℕ) = 293434556416 := by decide
  have h4 := hL 3
  rw [hN4] at h4
  have hN5 : (2 ^ layerCutoff 4 * 23 ^ ((4 : Fin 7).val + 1) : ℕ) = 210906087424 := by decide
  have h5 := hL 4
  rw [hN5] at h5
  have hN6 : (2 ^ layerCutoff 5 * 23 ^ ((5 : Fin 7).val + 1) : ℕ) = 606355001344 := by decide
  have h6 := hL 5
  rw [hN6] at h6
  have hN7 : (2 ^ layerCutoff 6 * 23 ^ ((6 : Fin 7).val + 1) : ℕ) = 108954414304 := by decide
  have h7 := hL 6
  rw [hN7] at h7
  have h8 : ∏ x ∈ D 8, ratio x ≤ (23 : ℚ) ^ 8 / ((23 : ℚ) ^ 8 - 3) := by
    apply zleaf_bound (z := 23) (by decide) 8 (by decide)
    intro x hx
    obtain ⟨hxR, hgj⟩ := Finset.mem_filter.mp hx
    change min (J x) 8 = 8 at hgj
    obtain ⟨hk, _, he⟩ := hKJ x hxR
    exact ⟨K x, J x, hk, by omega, he⟩
  have hn (j : ℕ) : 0 ≤ ∏ x ∈ D j, ratio x :=
    Finset.prod_nonneg fun x hx => B_nonneg (hRp x (Finset.mem_filter.mp hx).1).one_lt.le
  rw [hsplit, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
  norm_num at h1 h2 h3 h4 h5 h6 h7 h8
  have h78 := mul_le_mul h7 h8 (hn 8) (by norm_num)
  have h678 := mul_le_mul h6 h78 (mul_nonneg (hn 7) (hn 8)) (by norm_num)
  have h5678 := mul_le_mul h5 h678 (mul_nonneg (hn 6) (mul_nonneg (hn 7) (hn 8))) (by norm_num)
  have h45678 := mul_le_mul h4 h5678 (mul_nonneg (hn 5) (mul_nonneg (hn 6) (mul_nonneg (hn 7) (hn 8)))) (by norm_num)
  have h345678 := mul_le_mul h3 h45678 (mul_nonneg (hn 4) (mul_nonneg (hn 5) (mul_nonneg (hn 6) (mul_nonneg (hn 7) (hn 8))))) (by norm_num)
  have h2345678 := mul_le_mul h2 h345678 (mul_nonneg (hn 3) (mul_nonneg (hn 4) (mul_nonneg (hn 5) (mul_nonneg (hn 6) (mul_nonneg (hn 7) (hn 8)))))) (by norm_num)
  have h12345678 := mul_le_mul h1 h2345678 (mul_nonneg (hn 2) (mul_nonneg (hn 3) (mul_nonneg (hn 4) (mul_nonneg (hn 5) (mul_nonneg (hn 6) (mul_nonneg (hn 7) (hn 8))))))) (by norm_num)
  norm_num [leafTailAfter16777183] at h12345678 ⊢
  exact h12345678

theorem zleaf_product_after_16777183 (β : ℕ → ℚ) {T : Finset ℕ} (hTp : ∀ p ∈ T, p.Prime ∧ p ≠ 2)
    (hform : ∀ p ∈ T, 23 ∣ p + 1 ∧ ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p + 1 → c = 23)
    (hβ : ∀ p ∈ T, 1 ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (hD : ∀ p ∈ leafExceptions, 1 ≤ β p)
    (hlo : ∀ p ∈ T, p ∉ leafExceptions → 1073741824 ≤ p) :
    ∏ p ∈ T, β p ≤ (∏ p ∈ leafExceptions, β p) * leafTailAfter16777183 := by
  let R := T.filter (fun p => p ∉ leafExceptions)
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
