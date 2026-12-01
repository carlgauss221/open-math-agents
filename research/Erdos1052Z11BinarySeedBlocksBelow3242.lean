import Erdos1052Z11BinarySeedBlocksBelow3166
import Erdos1052Z11SeedIndexDataBelow3242
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11BinarySeedBlocksBelow3242

open OMA.Erdos1052Z11BinarySeedBlocksBelow3166 (binary_seed_blocks_below_3166)
open OMA.Erdos1052Z11SeedIndexDataBelow3166 (binaryHalvesBelow3166)
open OMA.Erdos1052Z11SeedIndexDataBelow3242 (additionalBinaryHalvesBelow3242 binaryHalvesBelow3242)
open private plusBlock minusBlock from Erdos1052Z11EarlyBinarySophieComposites
open private FermatCheck not_prime_of_fermat_check from Erdos1052Z11CompositeSeedBlocksThrough1294

set_option maxRecDepth 34000
set_option maxHeartbeats 23000000
set_option exponentiation.threshold 20000

private def AdditionalBinaryRow (s : ℕ) : Prop :=
  let A := plusBlock s
  let D := minusBlock s
  A * D = (2 ^ (2 * s) + 1) / 5 ∧
    (3 < A ∧ FermatCheck A 3 (s + 2)) ∧ (3 < D ∧ FermatCheck D 3 (s + 2))

private instance (s : ℕ) : Decidable (AdditionalBinaryRow s) := by
  unfold AdditionalBinaryRow FermatCheck
  infer_instance

private theorem binary_row_8923 : AdditionalBinaryRow 8923 := by decide +kernel
private theorem binary_row_8929 : AdditionalBinaryRow 8929 := by decide +kernel
private theorem binary_row_9041 : AdditionalBinaryRow 9041 := by decide +kernel
private theorem binary_row_9049 : AdditionalBinaryRow 9049 := by decide +kernel

private theorem additional_binary_rows {s : ℕ} (hs : s ∈ additionalBinaryHalvesBelow3242) :
    AdditionalBinaryRow s := by
  simp only [additionalBinaryHalvesBelow3242, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  exacts [binary_row_8923, binary_row_8929, binary_row_9041, binary_row_9049]

/-- The binary seed blocks in the extended index list obey the same
compositeness bounds as those in the original list. -/
theorem binary_seed_blocks_below_3242 {m : ℕ}
    (hm4 : m % 4 = 2) (hs : m / 2 ∈ binaryHalvesBelow3242) :
    let s := m / 2
    ∃ A D : ℕ, A * D = (2 ^ m + 1) / 5 ∧ 1 < A ∧ 1 < D ∧ (¬ A.Prime ∨ ¬ D.Prime) ∧
      ((s ≠ 3041 ∧ s ≠ 5147 ∧ s ≠ 5323) → ¬ A.Prime ∧ ¬ D.Prime) := by
  let s := m / 2
  have hm : 2 * s = m := by dsimp only [s]; omega
  change s ∈ binaryHalvesBelow3166 ++ additionalBinaryHalvesBelow3242 at hs
  rcases List.mem_append.mp hs with hOld | hNew
  · exact binary_seed_blocks_below_3166 hm4 hOld
  · obtain ⟨hProd, ⟨hA, hACheck⟩, hD, hDCheck⟩ := additional_binary_rows hNew
    rw [hm] at hProd
    have hAComposite := not_prime_of_fermat_check (by decide) hA hACheck
    have hDComposite := not_prime_of_fermat_check (by decide) hD hDCheck
    have hOne : (1 : ℕ) ≤ 3 := by decide
    exact ⟨plusBlock s, minusBlock s, hProd, hOne.trans_lt hA, hOne.trans_lt hD,
      Or.inl hAComposite, fun _ => ⟨hAComposite, hDComposite⟩⟩

#print axioms binary_seed_blocks_below_3242

end OMA.Erdos1052Z11BinarySeedBlocksBelow3242
