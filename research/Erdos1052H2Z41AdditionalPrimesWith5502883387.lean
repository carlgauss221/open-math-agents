import Erdos1052H2Z41SmallSource5502883387

namespace OMA.Erdos1052Z41With26407

open scoped BigOperators
open private even_supplier_multiplier cofactor_exponents_below from Erdos1052H2Z41LeafSources

/-- The complete list of candidate additional simple primes below
60000000000 in the core containing 5502883387. -/
def smallAdditionalPrimesWith5502883387 : Finset ℕ :=
  {1762131967, 2147483647, 2751458011, 4434685951, 7414796863, 11005766773, 14555644027,
   14825182783, 28194111487, 35477487607, 45979404571, 55379492863}

private def availableSmallFactors : Finset ℕ :=
  {3361, 26407, 166783, 2096893, 16777183, 1762131967, 2147483647, 2751458011, 4434685951,
   5502883387, 7414796863, 11005766773, 14555644027, 14825182783, 28194111487}

private def cofactors : Fin 20 → ℕ :=
  ![1, 3361, 26407, 166783, 2096893, 16777183, 88753927, 560557663, 1762131967, 2147483647,
    2751458011, 4404238681, 4434685951, 5502883387, 7047657373, 7414796863,
    11005766773, 14555644027, 14825182783, 28194111487]

private theorem single_cofactor_choice :
    ∀ q ∈ availableSmallFactors, ∃ a : Fin 20, cofactors a = q := by decide

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
private theorem pair_cofactor_choice :
    ∀ q ∈ availableSmallFactors, ∀ r ∈ availableSmallFactors, q ≠ r → q * r ≤ 30000000000 →
      ∃ a : Fin 20, cofactors a = q * r := by decide

private theorem cofactor_choice {D : Finset ℕ}
    (hD : D ⊆ availableSmallFactors) (hsmall : ∏ r ∈ D, r ≤ 30000000000) :
    ∃ a : Fin 20, cofactors a = ∏ r ∈ D, r := by
  have hminimum : ∀ q ∈ availableSmallFactors, 3361 ≤ q := by decide
  have hp : 3361 ^ D.card ≤ ∏ q ∈ D, q := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod' fun q hq => hminimum q (hD hq)
  have hcard : D.card = 0 ∨ D.card = 1 ∨ D.card = 2 := by
    by_contra! hn
    have hbig := Nat.pow_le_pow_right (by decide : 0 < 3361) (show 3 ≤ D.card by omega)
    norm_num at hbig
    omega
  rcases hcard with h0 | h1 | h2
  · rcases Finset.card_eq_zero.mp h0 with rfl
    exact ⟨0, by decide⟩
  · obtain ⟨q, rfl⟩ := Finset.card_eq_one.mp h1
    simpa only [Finset.prod_singleton] using single_cofactor_choice q (hD (by simp))
  · obtain ⟨q, r, hqr, rfl⟩ := Finset.card_eq_two.mp h2
    rw [Finset.prod_pair hqr] at hsmall ⊢
    exact pair_cofactor_choice q (hD (by simp)) r (hD (by simp)) hqr hsmall

private def rowDivisors (i : ℕ) : Array ℕ :=
  match i with
  | 1 => #[0, 0, 0, 0, 0, 0, 0, 0, 47, 9241, 19, 31, 13, 0, 5, 5, 5, 17, 5, 33563, 0, 0, 0, 0, 0, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 23, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17]
  | 2 => #[0, 0, 0, 0, 0, 0, 0, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 151, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 3 => #[0, 0, 0, 0, 0, 0, 0, 7, 5, 5, 7, 11, 0, 5, 7, 863, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7]
  | 4 => #[0, 0, 0, 0, 0, 0, 3, 3, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 103, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5]
  | 5 => #[0, 0, 0, 0, 0, 0, 73, 5, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 6 => #[0, 0, 0, 0, 0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 31, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3]
  | 7 => #[0, 0, 0, 0, 0, 17, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 29201, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 8 => #[0, 0, 0, 0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 59, 73, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5]
  | 9 => #[0, 0, 0, 0, 0, 5, 145633, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 179, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 10 => #[0, 0, 0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 227, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 11 => #[0, 0, 0, 0, 21407, 33773, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2593]
  | 12 => #[0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 431, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 13 => #[0, 0, 0, 5, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 23, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1289]
  | 14 => #[0, 0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 59, 47, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 15 => #[0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 16 => #[0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5]
  | 17 => #[0, 0, 59, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 18 => #[0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 43]
  | 19 => #[0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 20 => #[0, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 21 => #[0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7]
  | 22 => #[0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 23 => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 199]
  | 24 => #[0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 25 => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 193]
  | 26 => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 223]
  | 27 => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 28 => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5]
  | 29 => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3]
  | 30 => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 107687]
  | 32 => #[3]
  | 33 => #[7]
  | 34 => #[3]
  | 35 => #[31]
  | _ => #[]

private def checkedCell (i : ℕ) (j : Fin 7) (a : Fin 20) : Bool :=
  let p := 2 ^ (i : ℕ) * 41 ^ (j : ℕ) * cofactors a - 1
  let d := (rowDivisors i).getD ((j : ℕ) * 20 + (a : ℕ)) 0
  if 0 < (i : ℕ) ∧ 1308618604 ≤ p ∧ p < 60000000000 ∧ p ≠ 1420485343 ∧
    p ∉ smallAdditionalPrimesWith5502883387 then
    decide (1 < d ∧ d < p ∧ d ∣ p)
  else true

private def checkedRow (i : ℕ) : Bool :=
  (List.finRange 7).all (fun j => (List.finRange 20).all (checkedCell i j))

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 16384 in
private theorem checked_chunk_0 : (List.range 12).all checkedRow = true := by decide

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 16384 in
private theorem checked_chunk_1 : (List.range 12).all (fun i => checkedRow (12 + i)) = true := by decide

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 16384 in
private theorem checked_chunk_2 : (List.range 12).all (fun i => checkedRow (24 + i)) = true := by decide

private theorem checked_rows (i : ℕ) (hi : i < 36) : checkedRow i = true := by
  by_cases ht : i < 12
  · exact (List.all_eq_true.mp checked_chunk_0) i (List.mem_range.mpr ht)
  by_cases hf : i < 24
  · have h := (List.all_eq_true.mp checked_chunk_1) (i - 12) (List.mem_range.mpr (by omega))
    simpa only [show 12 + (i - 12) = i by omega] using h
  · have h := (List.all_eq_true.mp checked_chunk_2) (i - 24) (List.mem_range.mpr (by omega))
    simpa only [show 24 + (i - 24) = i by omega] using h

private theorem prime_in_table (i : ℕ) (j : Fin 7) (a : Fin 20)
    (hi : 0 < i) (hiBound : i < 36) {p : ℕ} (heq : 2 ^ (i : ℕ) * 41 ^ (j : ℕ) * cofactors a = p + 1)
    (hlo : 1308618604 ≤ p) (hhi : p < 60000000000) (hn142 : p ≠ 1420485343)
    (hp : p.Prime) : p ∈ smallAdditionalPrimesWith5502883387 := by
  by_contra hne
  have h := (List.all_eq_true.mp ((List.all_eq_true.mp (checked_rows i hiBound)) j (by simp))) a (by simp)
  have hband := And.intro hi (And.intro hlo (And.intro hhi (And.intro hn142 hne)))
  have hd : ∃ d, 1 < d ∧ d < p ∧ d ∣ p := by
    refine ⟨(rowDivisors i).getD ((j : ℕ) * 20 + (a : ℕ)) 0, of_decide_eq_true ?_⟩
    simpa only [checkedCell, heq, Nat.add_sub_cancel, if_pos hband] using h
  obtain ⟨d, h1, h2, hdiv⟩ := hd
  exact Nat.not_prime_of_dvd_of_lt hdiv h1 h2 hp

private theorem classify_core :
    ∀ r ∈ coreWith5502883387, r < 30000000001 →
      r ∈ availableSmallFactors ∨ r = 5 ∨ ∃ u ∈ coreWith5502883387, r ∣ u + 1 := by decide

private theorem classify_other :
    ∀ r ∈ smallAdditionalPrimesWith5502883387, r < 30000000001 →
      r ∈ availableSmallFactors := by decide

set_option maxHeartbeats 2500000 in
/-- Every simple prime below 60000000000 belongs to the small-source core
or the computed list. The list includes the possible successor of 4434685951,
so the bound applies to all additional primes in the interval. -/
theorem simple_prime_cases_with_5502883387 {m e x : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (he : 32 ≤ e) (hCore : coreWith5502883387 ⊆ P)
    (hx : x ∈ P) (hxOut : x ∉ coreWith5502883387) (hxSmall : x < 60000000000) :
    x ∈ smallAdditionalPrimesWith5502883387 := by
  classical
  by_contra hxNo
  let S := coreWith5502883387 ∪ P.filter (fun q => q ∈ smallAdditionalPrimesWith5502883387)
  let R := P.filter (fun q => q ∉ S)
  have hBase : coreWith5502883387 ⊆ S := Finset.subset_union_left
  have hS : S ⊆ P := Finset.union_subset hCore (Finset.filter_subset _ _)
  have hxR : x ∈ R := Finset.mem_filter.mpr ⟨hx, fun hMem => by
    rcases Finset.mem_union.mp hMem with hBase | hC
    · exact hxOut hBase
    · exact hxNo (Finset.mem_filter.mp hC).2⟩
  let p := R.min' ⟨x, hxR⟩
  obtain ⟨hp, hOut⟩ := Finset.mem_filter.mp (Finset.min'_mem R ⟨x, hxR⟩)
  change p ∈ P at hp
  change p ∉ S at hOut
  have hmin (r : ℕ) (hr : r ∈ P) (hout : r ∉ S) : p ≤ r :=
    Finset.min'_le R r (Finset.mem_filter.mpr ⟨hr, hout⟩)
  have hpHi := (hmin x hx (Finset.mem_filter.mp hxR).2).trans_lt hxSmall
  have hpLo := simple_prime_cutoff_with_5502883387 hP E hCore hp (fun h => hOut (hBase h))
  have hOldCore : coreWith33554167 ⊆ P := fun _ hr => hCore (Finset.mem_insert_of_mem hr)
  have hn142 : p ≠ 1420485343 := fun heq =>
    excludes_1420485343_with_5502883387 hP E hm4 he hOldCore (hCore (by decide)) (heq ▸ hp)
  obtain ⟨t, htpos, ht⟩ := even_supplier_multiplier (hP p hp).1 (hP p hp).2
    (by decide : ¬ 2 ∣ (1 : ℕ)) (one_dvd (p + 1))
  have hCut (r : ℕ) (hr : r ∈ P) (hout : r ∉ S) : min p 30000000001 ≤ r :=
    (min_le_left p 30000000001).trans (hmin r hr hout)
  have hClass (r : ℕ) (hr : r ∈ S) (hlo : r < min p 30000000001) :
      r ∈ availableSmallFactors ∨ r = 5 ∨ ∃ v ∈ S, r ∣ v + 1 := by
    have hrLt := hlo.trans_le (min_le_right p 30000000001)
    rcases Finset.mem_union.mp hr with hBaseMem | hOther
    · rcases classify_core r hBaseMem hrLt with ha | h5 | ⟨v, hv, hvd⟩
      · exact Or.inl ha
      · exact Or.inr (Or.inl h5)
      · exact Or.inr (Or.inr ⟨v, hBase hv, hvd⟩)
    · exact Or.inl (classify_other r (Finset.mem_filter.mp hOther).2 hrLt)
  have htSmall : t < min p 30000000001 := lt_min (by omega) (by omega)
  obtain ⟨i, j, D, hD, hform⟩ := small_cofactor_factorization hP E hm4 hS hCut hClass
    hp hOut ht htpos htSmall
  have hDpos : 0 < ∏ r ∈ D, r := by
    apply Finset.prod_pos
    intro r hr
    have h : ∀ q ∈ availableSmallFactors, 0 < q := by decide
    exact h r (hD hr)
  have htHalf : t < 30000000001 := htSmall.trans_le (min_le_right p 30000000001)
  have hDhi : ∏ r ∈ D, r ≤ 30000000000 :=
    Nat.le_of_lt_succ ((hform.symm ▸ Nat.le_mul_of_pos_left (∏ r ∈ D, r)
      (by positivity : 0 < 2 ^ i * 41 ^ j)).trans_lt htHalf)
  obtain ⟨a, ha⟩ := cofactor_choice hD hDhi
  have hbare : 2 ^ i * 41 ^ j < 30000000001 :=
    ((hform.symm ▸ Nat.le_mul_of_pos_right (2 ^ i * 41 ^ j) hDpos) :
      2 ^ i * 41 ^ j ≤ t).trans_lt htHalf
  obtain ⟨hi, hj⟩ := cofactor_exponents_below (k := 35) (l := 7) hbare (by decide) (by decide)
  have heq : 2 ^ (i + 1) * 41 ^ j * cofactors a = p + 1 := by
    rw [ha, pow_succ]
    calc 2 ^ i * 2 * 41 ^ j * ∏ r ∈ D, r = 2 * (2 ^ i * 41 ^ j * ∏ r ∈ D, r) := by ring
      _ = p + 1 := by rw [← hform]; simpa only [mul_one] using ht.symm
  have hpMember := prime_in_table (i + 1) ⟨j, hj⟩ a (Nat.succ_pos i) (by omega)
    heq hpLo hpHi hn142 (hP p hp).1
  exact hOut (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, hpMember⟩))

end OMA.Erdos1052Z41With26407
