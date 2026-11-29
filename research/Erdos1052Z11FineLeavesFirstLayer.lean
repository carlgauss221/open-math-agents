import Erdos1052Z11FineLeaves
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FineLeavesFirstLayer

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (two_pow_mul_pow_of_odd_primes_eq zleaf_bound B_nonneg)
open private ratio exceptionalLeaves shifted_fiber_bound split_product
  from Erdos1052Z11FineLeaves

private def layerCutoff : Fin 7 → ℕ := ![27, 20, 16, 26, 17, 24, 1]

private def additionalLeaves : Finset ℕ := {7496191, 738197503}

private def rowExceptions : Finset ℕ := exceptionalLeaves ∪ additionalLeaves

/-- A proper divisor for each non-exceptional candidate in the seven finite layers. -/
private def rowDivisors (j : Fin 7) : Array ℕ :=
  match j.val with
  | 0 => #[0, 3, 0, 3, 5, 3, 19, 3, 5, 3, 7, 3, 5, 3, 229, 3, 5, 3, 743, 3, 5, 3, 7, 3, 5, 3, 0, 3]
  | 1 => #[0, 0, 3, 0, 3, 7, 3, 17, 3, 41, 3, 7, 3, 23, 3, 17, 3, 7, 3, 631, 3]
  | 2 => #[0, 3, 0, 3, 5, 3, 7, 3, 5, 3, 83, 3, 5, 3, 773, 3, 5]
  | 3 => #[0, 7, 3, 0, 3, 257, 3, 7, 3, 0, 3, 1399, 3, 7, 3, 23, 3, 281, 3, 7, 3, 257, 3, 89, 3, 7, 3]
  | 4 => #[0, 3, 7, 3, 5, 3, 0, 3, 5, 3, 43, 3, 5, 3, 7, 3, 5, 3]
  | 5 => #[0, 457, 3, 7, 3, 17, 3, 41, 3, 7, 3, 3631, 3, 17, 3, 7, 3, 23, 3, 113, 3, 7, 3, 31, 3]
  | 6 => #[0, 3]
  | _ => #[]

private def leafValue (j : Fin 7) (k : Fin 28) : ℕ :=
  2 ^ (k : ℕ) * 11 ^ ((j : ℕ) + 1) - 1

private def verifiedCell (j : Fin 7) (k : Fin 28) : Bool :=
  let p := leafValue j k
  let d := (rowDivisors j).getD k 0
  if 1 ≤ (k : ℕ) ∧ (k : ℕ) ≤ layerCutoff j ∧ p ∉ rowExceptions then
    decide (1 < d ∧ d < p ∧ d ∣ p)
  else true

private theorem verified_rows (j : Fin 7) : (List.finRange 28).all (verifiedCell j) = true := by
  fin_cases j <;> rfl

private theorem no_early_large_leaf (j : Fin 7) (k : Fin 28)
    (hk : 1 ≤ (k : ℕ)) (hCut : (k : ℕ) ≤ layerCutoff j)
    (hne : leafValue j k ∉ rowExceptions) :
    ¬ (leafValue j k).Prime := by
  have hs := verified_rows j
  simp only [List.all_eq_true] at hs
  have hv := hs k (by simp)
  have hcond : 1 ≤ (k : ℕ) ∧ (k : ℕ) ≤ layerCutoff j ∧ leafValue j k ∉ rowExceptions := ⟨hk, hCut, hne⟩
  have hdv : 1 < (rowDivisors j).getD k 0 ∧ (rowDivisors j).getD k 0 < leafValue j k ∧
      (rowDivisors j).getD k 0 ∣ leafValue j k := by
    apply of_decide_eq_true
    simpa only [verifiedCell, if_pos hcond] using hv
  exact Nat.not_prime_of_dvd_of_lt hdv.2.2 hdv.1 hdv.2.1

private def fineTail : ℚ :=
  (1476395008 / 1476395006) * (
    (126877696 / 126877694) * (
    (87228416 / 87228414) * (
    (982540877824 / 982540877822) * ((21109276672 / 21109276670) * ((29721861554176 / 29721861554174) * ((38974342 / 38974340) * ((214358881 / 214358878))))))))

private theorem leaf_tail {R : Finset ℕ}
    (hRp : ∀ x ∈ R, x.Prime)
    (hnex : ∀ x ∈ R, x ∉ rowExceptions)
    (hform : ∀ x ∈ R, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ x + 1 = 2 ^ k * 11 ^ j) :
    ∏ x ∈ R, ratio x ≤ fineTail := by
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
        (((2 ^ layerCutoff j * 11 ^ ((j : ℕ) + 1) : ℕ) : ℚ) /
          (((2 ^ layerCutoff j * 11 ^ ((j : ℕ) + 1) : ℕ) : ℚ) - 2)) := by
    have hPos : 3 ≤ 2 ^ layerCutoff j * 11 ^ ((j : ℕ) + 1) := by fin_cases j <;> decide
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
    have hMax : layerCutoff j ≤ 27 := by fin_cases j <;> decide
    let k : Fin 28 := ⟨K x, (hHit.trans hMax).trans_lt (by decide)⟩
    have heq : leafValue j k = x := by
      dsimp [leafValue, k]
      omega
    exact no_early_large_leaf j k hk hHit (heq.symm ▸ hnex x hxR) (heq.symm ▸ hRp x hxR)
  have hN1 : (2 ^ layerCutoff 0 * 11 ^ ((0 : Fin 7).val + 1) : ℕ) = 1476395008 := by decide
  have h1 := hL 0
  rw [hN1] at h1
  have hN2 : (2 ^ layerCutoff 1 * 11 ^ ((1 : Fin 7).val + 1) : ℕ) = 126877696 := by decide
  have h2 := hL 1
  rw [hN2] at h2
  have hN3 : (2 ^ layerCutoff 2 * 11 ^ ((2 : Fin 7).val + 1) : ℕ) = 87228416 := by decide
  have h3 := hL 2
  rw [hN3] at h3
  have hN4 : (2 ^ layerCutoff 3 * 11 ^ ((3 : Fin 7).val + 1) : ℕ) = 982540877824 := by decide
  have h4 := hL 3
  rw [hN4] at h4
  have hN5 : (2 ^ layerCutoff 4 * 11 ^ ((4 : Fin 7).val + 1) : ℕ) = 21109276672 := by decide
  have h5 := hL 4
  rw [hN5] at h5
  have hN6 : (2 ^ layerCutoff 5 * 11 ^ ((5 : Fin 7).val + 1) : ℕ) = 29721861554176 := by decide
  have h6 := hL 5
  rw [hN6] at h6
  have hN7 : (2 ^ layerCutoff 6 * 11 ^ ((6 : Fin 7).val + 1) : ℕ) = 38974342 := by decide
  have h7 := hL 6
  rw [hN7] at h7

  have h8 : ∏ x ∈ D 8, ratio x ≤ (11 : ℚ) ^ 8 / ((11 : ℚ) ^ 8 - 3) := by
    apply zleaf_bound (z := 11) (by decide) 8 (by decide)
    intro x hx
    obtain ⟨hxR, hgj⟩ := Finset.mem_filter.mp hx
    change min (J x) 8 = 8 at hgj
    obtain ⟨hk, _, he⟩ := hKJ x hxR
    exact ⟨K x, J x, hk, by omega, he⟩
  have hn (j : ℕ) : 0 ≤ ∏ x ∈ D j, ratio x :=
    Finset.prod_nonneg fun x hx => B_nonneg (hRp x (Finset.mem_filter.mp hx).1).one_lt.le
  rw [hsplit, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_singleton]
  have hCap7 := mul_le_mul h7 h8
    (hn 8) (by norm_num)
  have hCap6 := mul_le_mul h6 hCap7
    (mul_nonneg (hn 7) (hn 8)) (by norm_num)
  have hCap5 := mul_le_mul h5 hCap6
    (mul_nonneg (hn 6) (mul_nonneg (hn 7) (hn 8))) (by norm_num)
  have hCap4 := mul_le_mul h4 hCap5
    (mul_nonneg (hn 5) (mul_nonneg (hn 6) (mul_nonneg (hn 7) (hn 8)))) (by norm_num)
  have hCap3 := mul_le_mul h3 hCap4
    (mul_nonneg (hn 4) (mul_nonneg (hn 5) (mul_nonneg (hn 6) (mul_nonneg (hn 7) (hn 8))))) (by norm_num)
  have hCap2 := mul_le_mul h2 hCap3
    (mul_nonneg (hn 3) (mul_nonneg (hn 4) (mul_nonneg (hn 5) (mul_nonneg (hn 6) (mul_nonneg (hn 7) (hn 8)))))) (by norm_num)
  have hCap1 := mul_le_mul h1 hCap2
    (mul_nonneg (hn 2) (mul_nonneg (hn 3) (mul_nonneg (hn 4) (mul_nonneg (hn 5) (mul_nonneg (hn 6) (mul_nonneg (hn 7) (hn 8))))))) (by norm_num)
  norm_num [fineTail] at hCap1 ⊢
  exact hCap1

/-- Product bound after weighting the six small leaves individually and bounding
the possible leaves 7496191 and 738197503 by their full ratios. -/
def fineRemainder : ℚ :=
  (7496192 / 7496190) * (738197504 / 738197502) * ((1476395008 / 1476395006) * (
    (126877696 / 126877694) * (
    (87228416 / 87228414) * (
    (982540877824 / 982540877822) * ((21109276672 / 21109276670) * ((29721861554176 / 29721861554174) * ((38974342 / 38974340) * ((214358881 / 214358878)))))))))

private theorem leaf_remainder {R : Finset ℕ}
    (hRp : ∀ x ∈ R, x.Prime)
    (hnex : ∀ x ∈ R, x ∉ exceptionalLeaves)
    (hform : ∀ x ∈ R, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ x + 1 = 2 ^ k * 11 ^ j) :
    ∏ x ∈ R, ratio x ≤ fineRemainder := by
  let S := R.filter (fun x => x ∉ additionalLeaves)
  have hRatio (x : ℕ) (hx : x ∈ R) : 1 ≤ ratio x ∧ ratio x ≤ ratio x := by
    refine ⟨?_, le_rfl⟩
    have hTwo : (2 : ℚ) ≤ (x : ℚ) := by exact_mod_cast (hRp x hx).two_le
    rw [ratio, le_div_iff₀ (by linarith)]
    linarith
  have hAdditional (x : ℕ) (hx : x ∈ additionalLeaves) : 1 ≤ ratio x := by
    simp only [additionalLeaves, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> norm_num [ratio]
  have hLimit := leaf_tail (R := S)
    (fun x hx => hRp x (Finset.mem_filter.mp hx).1)
    (fun x hx => by
      rw [rowExceptions, Finset.mem_union]
      exact not_or.mpr ⟨hnex x (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2⟩)
    (fun x hx => hform x (Finset.mem_filter.mp hx).1)
  have hProduct := split_product ratio hRatio hAdditional
  have hPair : (∏ x ∈ additionalLeaves, ratio x) = ratio 7496191 * ratio 738197503 := by
    unfold additionalLeaves
    rw [Finset.prod_insert (by decide), Finset.prod_singleton]
  have hProduct' : (∏ x ∈ R, ratio x) ≤
      (ratio 7496191 * ratio 738197503) * ∏ x ∈ S, ratio x := by
    simpa only [hPair, S] using hProduct
  have hRatio7496191 : ratio 7496191 = (7496192 : ℚ) / 7496190 := by norm_num [ratio]
  have hRatio738197503 : ratio 738197503 = (738197504 : ℚ) / 738197502 := by norm_num [ratio]
  have hPairNonneg : 0 ≤ ratio 7496191 * ratio 738197503 :=
    mul_nonneg (zero_le_one.trans (hAdditional 7496191 (by decide)))
      (zero_le_one.trans (hAdditional 738197503 (by decide)))
  rw [fineRemainder, ← hRatio7496191, ← hRatio738197503]
  exact hProduct'.trans (mul_le_mul_of_nonneg_left hLimit hPairNonneg)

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

end OMA.Erdos1052Z11FineLeavesFirstLayer
