import Erdos1052Z11CompositeSeedBlocksAt2894
import Erdos1052Z11SeedIndexDataBelow3166
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11BinarySeedBlocksBelow3166

open OMA.Erdos1052Z11CompositeSeedBlocksAt2894
  (binaryHalvesAt2894 binary_sophie_composite_blocks_at_2894)
open OMA.Erdos1052Z11SeedIndexDataBelow3166 (additionalBinaryHalvesBelow3166 binaryHalvesBelow3166)
open private plusBlock minusBlock from Erdos1052Z11EarlyBinarySophieComposites
open private FermatCheck not_prime_of_fermat_check from Erdos1052Z11CompositeSeedBlocksThrough1294

set_option maxRecDepth 34000
set_option maxHeartbeats 23000000
set_option exponentiation.threshold 18000

private def AdditionalBinaryRow (s : ℕ) : Prop :=
  let A := plusBlock s
  let D := minusBlock s
  A * D = (2 ^ (2 * s) + 1) / 5 ∧
    (3 < A ∧ FermatCheck A 3 (s + 2)) ∧ (3 < D ∧ FermatCheck D 3 (s + 2))

private instance (s : ℕ) : Decidable (AdditionalBinaryRow s) := by
  unfold AdditionalBinaryRow FermatCheck
  infer_instance

private theorem binary_row_8377 : AdditionalBinaryRow 8377 := by decide +kernel
private theorem binary_row_8707 : AdditionalBinaryRow 8707 := by decide +kernel
private theorem binary_row_8803 : AdditionalBinaryRow 8803 := by decide +kernel

private theorem additional_binary_rows {s : ℕ} (hs : s ∈ additionalBinaryHalvesBelow3166) :
    AdditionalBinaryRow s := by
  simp only [additionalBinaryHalvesBelow3166, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  exacts [binary_row_8377, binary_row_8707, binary_row_8803]

/-- The binary seed blocks in the extended index list obey the same
compositeness bounds as those in the original list. -/
theorem binary_seed_blocks_below_3166 {m : ℕ}
    (hm4 : m % 4 = 2) (hs : m / 2 ∈ binaryHalvesBelow3166) :
    let s := m / 2
    ∃ A D : ℕ, A * D = (2 ^ m + 1) / 5 ∧ 1 < A ∧ 1 < D ∧ (¬ A.Prime ∨ ¬ D.Prime) ∧
      ((s ≠ 3041 ∧ s ≠ 5147 ∧ s ≠ 5323) → ¬ A.Prime ∧ ¬ D.Prime) := by
  let s := m / 2
  have hm : 2 * s = m := by dsimp only [s]; omega
  change s ∈ binaryHalvesAt2894 ++ additionalBinaryHalvesBelow3166 at hs
  rcases List.mem_append.mp hs with hOld | hNew
  · obtain ⟨A, D, hProd, hA, hD, hOneComposite, hBothComposite⟩ :=
      binary_sophie_composite_blocks_at_2894 hOld
    rw [hm] at hProd
    have hOne : (1 : ℕ) ≤ 10 ^ 361 := by decide +kernel
    exact ⟨A, D, hProd, hOne.trans_lt hA, hOne.trans_lt hD, hOneComposite, hBothComposite⟩
  · obtain ⟨hProd, ⟨hA, hACheck⟩, hD, hDCheck⟩ := additional_binary_rows hNew
    rw [hm] at hProd
    have hAComposite := not_prime_of_fermat_check (by decide) hA hACheck
    have hDComposite := not_prime_of_fermat_check (by decide) hD hDCheck
    have hOne : (1 : ℕ) ≤ 3 := by decide
    exact ⟨plusBlock s, minusBlock s, hProd, hOne.trans_lt hA, hOne.trans_lt hD,
      Or.inl hAComposite, fun _ => ⟨hAComposite, hDComposite⟩⟩

#print axioms binary_seed_blocks_below_3166

end OMA.Erdos1052Z11BinarySeedBlocksBelow3166
