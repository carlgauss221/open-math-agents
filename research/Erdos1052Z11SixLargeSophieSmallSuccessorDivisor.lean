import Erdos1052Z11NearEighteenBinaryHalfCatalog
import Erdos1052Z11NestedSophieDivisibility

namespace OMA.Erdos1052Z11SixLargeSophieSmallSuccessorDivisor

open OMA.Erdos1052Z11NearEighteenBinaryHalfCatalog (nearEighteenBinaryHalfIndices)
open OMA.Erdos1052Z11NestedSophieDivisibility (sophieMinus sophiePlus)

set_option maxRecDepth 16000
set_option maxHeartbeats 4500000
set_option exponentiation.threshold 5000

/-- The retained half-indices and divisors of the other block's half-successor.
The raw positive block is the multiple of 5 when the index is 1 modulo 8. -/
private def shortRows : List (ℕ × ℕ) :=
  [(2657,193), (2659,73), (2897,97), (2971,2593), (3011,7),
    (3041,193), (3083,7), (3217,577), (3251,7), (3761,97)]

private theorem short_rows_cover :
    nearEighteenBinaryHalfIndices.filter (fun s => decide (s ≤ 3985)) = shortRows.map Prod.fst := by
  decide +kernel

private def shortRowCheck (row : ℕ × ℕ) : Prop :=
  let s := row.1
  let d := row.2
  let A := if s % 8 = 1 then sophiePlus s else sophieMinus s
  let B := if s % 8 = 1 then sophieMinus s else sophiePlus s
  let R := (B + 1) / 2
  5 < A ∧ 5 ∣ A ∧ 1 < d ∧ d < 4096 ∧ d ∣ R ∧ d < R

private instance (row : ℕ × ℕ) : Decidable (shortRowCheck row) := by
  unfold shortRowCheck
  infer_instance

private theorem short_rows_checked : shortRows.all (fun row => decide (shortRowCheck row)) = true := by
  decide +kernel

private theorem not_prime_of_five_dvd {A : ℕ} (hGt : 5 < A) (hDvd : 5 ∣ A) : ¬ A.Prime := by
  intro hPrime
  rcases (Nat.dvd_prime hPrime).mp hDvd with hOne | hEq <;> omega

/-- For each raw Sophie sign in the short half-index window, the block is
composite or its half-successor has a proper divisor below `2^700`. -/
theorem sophie_raw_block_obstructions_at_3985 {s : ℕ}
    (hs : s ∈ nearEighteenBinaryHalfIndices) (hHi : s ≤ 3985) :
    (¬ (sophieMinus s).Prime ∨ ∃ d : ℕ, 1 < d ∧ d < 2 ^ 700 ∧
      d ∣ (sophieMinus s + 1) / 2 ∧ d < (sophieMinus s + 1) / 2) ∧
    (¬ (sophiePlus s).Prime ∨ ∃ d : ℕ, 1 < d ∧ d < 2 ^ 700 ∧
      d ∣ (sophiePlus s + 1) / 2 ∧ d < (sophiePlus s + 1) / 2) := by
  have hShort : s ∈ nearEighteenBinaryHalfIndices.filter (fun i => decide (i ≤ 3985)) :=
    List.mem_filter.mpr ⟨hs, decide_eq_true hHi⟩
  rw [short_rows_cover] at hShort
  obtain ⟨⟨i, d⟩, hi, hiEq⟩ := List.mem_map.mp hShort
  change i = s at hiEq
  subst i
  have hCheck := of_decide_eq_true (List.all_eq_true.mp short_rows_checked (s, d) hi)
  have hSmall : (4096 : ℕ) ≤ 2 ^ 700 := by decide +kernel
  by_cases hPlus : s % 8 = 1
  · simp only [shortRowCheck, if_pos hPlus] at hCheck
    obtain ⟨hGt, hDvd, hd, hdHi, hdDvd, hdProper⟩ := hCheck
    exact ⟨Or.inr ⟨d, hd, hdHi.trans_le hSmall, hdDvd, hdProper⟩,
      Or.inl (not_prime_of_five_dvd hGt hDvd)⟩
  · simp only [shortRowCheck, if_neg hPlus] at hCheck
    obtain ⟨hGt, hDvd, hd, hdHi, hdDvd, hdProper⟩ := hCheck
    exact ⟨Or.inl (not_prime_of_five_dvd hGt hDvd),
      Or.inr ⟨d, hd, hdHi.trans_le hSmall, hdDvd, hdProper⟩⟩

#print axioms sophie_raw_block_obstructions_at_3985

end OMA.Erdos1052Z11SixLargeSophieSmallSuccessorDivisor
