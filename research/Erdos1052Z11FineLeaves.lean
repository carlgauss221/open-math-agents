import Erdos1052H2Z229

namespace OMA.Erdos1052Z11FineLeaves

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (two_pow_mul_pow_of_odd_primes_eq zleaf_bound fiber_bound B_nonneg)

private def ratio (p : ℕ) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 1)

private def layerCutoff : Fin 5 → ℕ := ![25, 20, 16, 8, 6]

private def exceptionalLeaves : Finset ℕ := {43, 241, 967, 5323, 117127, 10307263}

/-- A proper divisor for each non-exceptional candidate in the five finite layers. -/
private def rowDivisors (j : Fin 5) : Array ℕ :=
  match j.val with
  | 0 => #[0, 3, 0, 3, 5, 3, 19, 3, 5, 3, 7, 3, 5, 3, 229, 3, 5, 3, 743, 3, 5, 3, 7, 3, 5, 3]
  | 1 => #[0, 0, 3, 0, 3, 7, 3, 17, 3, 41, 3, 7, 3, 23, 3, 17, 3, 7, 3, 631, 3]
  | 2 => #[0, 3, 0, 3, 5, 3, 7, 3, 5, 3, 83, 3, 5, 3, 773, 3, 5]
  | 3 => #[0, 7, 3, 0, 3, 257, 3, 7, 3]
  | 4 => #[0, 3, 7, 3, 5, 3, 0]
  | _ => #[]

private def leafValue (j : Fin 5) (k : Fin 26) : ℕ :=
  2 ^ (k : ℕ) * 11 ^ ((j : ℕ) + 1) - 1

private def verifiedCell (j : Fin 5) (k : Fin 26) : Bool :=
  let p := leafValue j k
  let d := (rowDivisors j).getD k 0
  if 1 ≤ (k : ℕ) ∧ (k : ℕ) ≤ layerCutoff j ∧ p ∉ exceptionalLeaves then
    decide (1 < d ∧ d < p ∧ d ∣ p)
  else true

private theorem verified_rows (j : Fin 5) : (List.finRange 26).all (verifiedCell j) = true := by
  fin_cases j <;> rfl

private theorem no_early_large_leaf (j : Fin 5) (k : Fin 26)
    (hk : 1 ≤ (k : ℕ)) (hCut : (k : ℕ) ≤ layerCutoff j)
    (hne : leafValue j k ∉ exceptionalLeaves) :
    ¬ (leafValue j k).Prime := by
  have hs := verified_rows j
  simp only [List.all_eq_true] at hs
  have hv := hs k (by simp)
  have hcond : 1 ≤ (k : ℕ) ∧ (k : ℕ) ≤ layerCutoff j ∧ leafValue j k ∉ exceptionalLeaves := ⟨hk, hCut, hne⟩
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


/-- Product bound after separating the six small leaves. -/
def fineRemainder : ℚ :=
  (369098752 / 369098750) * (126877696 / 126877694) * (87228416 / 87228414) * (3748096 / 3748094) * (10307264 / 10307262) * (1771561 / 1771558)

private theorem leaf_remainder {R : Finset ℕ}
    (hRp : ∀ x ∈ R, x.Prime)
    (hnex : ∀ x ∈ R, x ∉ exceptionalLeaves)
    (hform : ∀ x ∈ R, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ x + 1 = 2 ^ k * 11 ^ j) :
    ∏ x ∈ R, ratio x ≤ fineRemainder := by
  classical
  choose! K J hKJ using hform
  let g := fun x => min (J x) 6
  let D := fun j => R.filter (fun x => g x = j)
  have hmap : ∀ x ∈ R, g x ∈ ({1, 2, 3, 4, 5, 6} : Finset ℕ) := by
    intro x hx
    have h := (hKJ x hx).2.1
    simp only [Finset.mem_insert, Finset.mem_singleton, g]
    omega
  have hsplit : ∏ x ∈ R, ratio x =
      ∏ j ∈ ({1, 2, 3, 4, 5, 6} : Finset ℕ), ∏ x ∈ D j, ratio x :=
    (Finset.prod_fiberwise_of_maps_to hmap ratio).symm
  have hL (j : Fin 5) :
      ∏ x ∈ D ((j : ℕ) + 1), ratio x ≤
        (((2 ^ layerCutoff j * 11 ^ ((j : ℕ) + 1) : ℕ) : ℚ) /
          (((2 ^ layerCutoff j * 11 ^ ((j : ℕ) + 1) : ℕ) : ℚ) - 2)) := by
    have hPos : 3 ≤ 2 ^ layerCutoff j * 11 ^ ((j : ℕ) + 1) := by fin_cases j <;> decide
    refine shifted_fiber_bound hPos ?_
    intro x hx
    obtain ⟨hxR, hgj⟩ := Finset.mem_filter.mp hx
    have hjx : J x = (j : ℕ) + 1 := by
      change min (J x) 6 = (j : ℕ) + 1 at hgj
      have := j.isLt
      omega
    obtain ⟨hk, _, he⟩ := hKJ x hxR
    rw [hjx] at he
    refine ⟨K x, ?_, he⟩
    by_contra! hHit
    have hMax : layerCutoff j ≤ 25 := by fin_cases j <;> decide
    let k : Fin 26 := ⟨K x, (hHit.trans hMax).trans_lt (by decide)⟩
    have heq : leafValue j k = x := by
      dsimp [leafValue, k]
      omega
    exact no_early_large_leaf j k hk hHit (heq.symm ▸ hnex x hxR) (heq.symm ▸ hRp x hxR)
  have hN1 : (2 ^ layerCutoff 0 * 11 ^ ((0 : Fin 5).val + 1) : ℕ) = 369098752 := by decide
  have h1 := hL 0
  rw [hN1] at h1
  have hN2 : (2 ^ layerCutoff 1 * 11 ^ ((1 : Fin 5).val + 1) : ℕ) = 126877696 := by decide
  have h2 := hL 1
  rw [hN2] at h2
  have hN3 : (2 ^ layerCutoff 2 * 11 ^ ((2 : Fin 5).val + 1) : ℕ) = 87228416 := by decide
  have h3 := hL 2
  rw [hN3] at h3
  have hN4 : (2 ^ layerCutoff 3 * 11 ^ ((3 : Fin 5).val + 1) : ℕ) = 3748096 := by decide
  have h4 := hL 3
  rw [hN4] at h4
  have hN5 : (2 ^ layerCutoff 4 * 11 ^ ((4 : Fin 5).val + 1) : ℕ) = 10307264 := by decide
  have h5 := hL 4
  rw [hN5] at h5

  have h6 : ∏ x ∈ D 6, ratio x ≤ (11 : ℚ) ^ 6 / ((11 : ℚ) ^ 6 - 3) := by
    apply zleaf_bound (z := 11) (by decide) 6 (by decide)
    intro x hx
    obtain ⟨hxR, hgj⟩ := Finset.mem_filter.mp hx
    change min (J x) 6 = 6 at hgj
    obtain ⟨hk, _, he⟩ := hKJ x hxR
    exact ⟨K x, J x, hk, by omega, he⟩
  have hn (j : ℕ) : 0 ≤ ∏ x ∈ D j, ratio x :=
    Finset.prod_nonneg fun x hx => B_nonneg (hRp x (Finset.mem_filter.mp hx).1).one_lt.le
  rw [hsplit, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_singleton]
  have h56 := mul_le_mul h5 h6 (hn 6) (by norm_num)
  have h456 := mul_le_mul h4 h56 (mul_nonneg (hn 5) (hn 6)) (by norm_num)
  have h3456 := mul_le_mul h3 h456 (mul_nonneg (hn 4) (mul_nonneg (hn 5) (hn 6))) (by norm_num)
  have h23456 := mul_le_mul h2 h3456
    (mul_nonneg (hn 3) (mul_nonneg (hn 4) (mul_nonneg (hn 5) (hn 6)))) (by norm_num)
  have h123456 := mul_le_mul h1 h23456
    (mul_nonneg (hn 2) (mul_nonneg (hn 3) (mul_nonneg (hn 4) (mul_nonneg (hn 5) (hn 6))))) (by norm_num)
  norm_num [fineRemainder] at h123456 ⊢
  exact h123456

/-- Bound the contribution of the 11-adic leaves while weighting the six small leaves individually. -/
theorem leaf_product (β : ℕ → ℚ) {L : Finset ℕ} (hLp : ∀ p ∈ L, p.Prime ∧ p ≠ 2)
    (hform : ∀ p ∈ L, 11 ∣ p + 1 ∧ ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p + 1 → c = 11)
    (hβ : ∀ p ∈ L, 1 ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (h43 : 1 ≤ β 43) (h241 : 1 ≤ β 241) (h967 : 1 ≤ β 967)
    (h5323 : 1 ≤ β 5323) (h117127 : 1 ≤ β 117127) (h10307263 : 1 ≤ β 10307263) :
    ∏ p ∈ L, β p ≤
      (β 43 * β 241 * β 967 * β 5323 * β 117127 * β 10307263) * fineRemainder := by
  classical
  let R := L.filter (fun p => p ∉ exceptionalLeaves)
  have hD : ∀ p ∈ exceptionalLeaves, 1 ≤ β p := by
    intro p hp
    simp only [exceptionalLeaves, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact h43
    · exact h241
    · exact h967
    · exact h5323
    · exact h117127
    · exact h10307263
  have htail := leaf_remainder (R := R)
    (fun p hp => (hLp p (Finset.mem_filter.mp hp).1).1)
    (fun _ hp => (Finset.mem_filter.mp hp).2) (fun p hp => by
      have hmem := (Finset.mem_filter.mp hp).1
      obtain ⟨hz, hf⟩ := hform p hmem
      obtain ⟨k, j, he⟩ := two_pow_mul_pow_of_odd_primes_eq (M := p + 1) (z := 11) (by omega) hf
      refine ⟨k, j, ?_, ?_, he⟩
      · by_contra! hk
        have hk0 : k = 0 := by omega
        rw [hk0, pow_zero, one_mul] at he
        have ho := (hLp p hmem).1.eq_two_or_odd.resolve_left (hLp p hmem).2
        have hzo : (11 ^ j : ℕ) % 2 = 1 := by rw [Nat.pow_mod]; norm_num
        omega
      · by_contra! hj
        have hj0 : j = 0 := by omega
        rw [hj0, pow_zero, mul_one] at he
        rw [he] at hz
        have hprim : Nat.Prime 11 := by norm_num
        have hh := (Nat.prime_dvd_prime_iff_eq hprim Nat.prime_two).mp (hprim.dvd_of_dvd_pow hz)
        omega)

  have hcap := (split_product β hβ hD).trans (mul_le_mul_of_nonneg_left htail
    (Finset.prod_nonneg (fun p hp => zero_le_one.trans (hD p hp))))
  have hspecial : (∏ p ∈ exceptionalLeaves, β p) =
      β 43 * β 241 * β 967 * β 5323 * β 117127 * β 10307263 := by
    unfold exceptionalLeaves
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_singleton]
    ring
  rwa [hspecial] at hcap

end OMA.Erdos1052Z11FineLeaves
