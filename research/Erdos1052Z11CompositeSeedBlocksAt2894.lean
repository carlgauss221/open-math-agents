import Erdos1052Z11SeedIndexDataAt2894
import Erdos1052Z11CompositeSeedBlocksThrough1294
import Erdos1052Z11CompositeSeedBlocksThrough2558
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11CompositeSeedBlocksAt2894

open OMA.Erdos1052Z11SeedIndexDataThrough1294 (binaryHalvesThrough1294)
open OMA.Erdos1052Z11SeedIndexDataThrough2558 (binaryHalvesThrough2558)
open OMA.Erdos1052Z11CompositeSeedBlocksThrough1294 (binary_sophie_composite_blocks_through_1294)
open OMA.Erdos1052Z11CompositeSeedBlocksThrough2558 (binary_sophie_composite_blocks_through_2558)
open private plusBlock minusBlock from Erdos1052Z11EarlyBinarySophieComposites
open private FermatCheck not_prime_of_fermat_check from Erdos1052Z11CompositeSeedBlocksThrough1294

set_option maxRecDepth 34000
set_option maxHeartbeats 23000000
set_option exponentiation.threshold 18000

private def BinaryRowCheck (s : ℕ) : Prop :=
  let A := plusBlock s
  let B := minusBlock s
  A * B = (2 ^ (2 * s) + 1) / 5 ∧
    (10 ^ 361 < A ∧ FermatCheck A 3 (s + 2)) ∧ 10 ^ 361 < B ∧
    ((s ≠ 3041 ∧ s ≠ 5147 ∧ s ≠ 5323) → FermatCheck B 3 (s + 2))

private instance (s : ℕ) : Decidable (BinaryRowCheck s) := by
  unfold BinaryRowCheck FermatCheck
  infer_instance

private def additionalBinaryHalves : List ℕ :=
  [3041, 7433, 7529, 7561, 7691, 7699, 7817, 7873, 8089, 8171]

private theorem binary_row_3041 : BinaryRowCheck 3041 := by decide +kernel
private theorem binary_row_7433 : BinaryRowCheck 7433 := by decide +kernel
private theorem binary_row_7529 : BinaryRowCheck 7529 := by decide +kernel
private theorem binary_row_7561 : BinaryRowCheck 7561 := by decide +kernel
private theorem binary_row_7691 : BinaryRowCheck 7691 := by decide +kernel
private theorem binary_row_7699 : BinaryRowCheck 7699 := by decide +kernel
private theorem binary_row_7817 : BinaryRowCheck 7817 := by decide +kernel
private theorem binary_row_7873 : BinaryRowCheck 7873 := by decide +kernel
private theorem binary_row_8089 : BinaryRowCheck 8089 := by decide +kernel
private theorem binary_row_8171 : BinaryRowCheck 8171 := by decide +kernel


private theorem additional_binary_rows {s : ℕ} (hs : s ∈ additionalBinaryHalves) : BinaryRowCheck s := by
  simp only [additionalBinaryHalves, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [binary_row_3041, binary_row_7433, binary_row_7529, binary_row_7561, binary_row_7691, binary_row_7699, binary_row_7817, binary_row_7873, binary_row_8089, binary_row_8171]

/-- Both large normalized Sophie factors are composite except for the
unclassified minus factor at the three listed indices. -/
theorem binary_sophie_composite_blocks_at_2894 {s : ℕ} (hs : s ∈ binaryHalvesAt2894) :
    ∃ A B : ℕ, A * B = (2 ^ (2 * s) + 1) / 5 ∧
      10 ^ 361 < A ∧ 10 ^ 361 < B ∧ (¬ A.Prime ∨ ¬ B.Prime) ∧
      ((s ≠ 3041 ∧ s ≠ 5147 ∧ s ≠ 5323) → ¬ A.Prime ∧ ¬ B.Prime) := by
  have hCases := (by decide +kernel : ∀ t ∈ binaryHalvesAt2894,
    t ∈ binaryHalvesThrough1294 ∨ t ∈ binaryHalvesThrough2558 ∨ t ∈ additionalBinaryHalves) s hs
  rcases hCases with hPrior | hPrior | hNew
  · obtain ⟨A, B, hAB, hA, hB, hNA, hNB⟩ := binary_sophie_composite_blocks_through_1294 hPrior
    exact ⟨A, B, hAB, hA, hB, Or.inl hNA, fun _ => ⟨hNA, hNB⟩⟩
  · obtain ⟨A, B, hAB, hA, hB, hComposite, hBoth⟩ := binary_sophie_composite_blocks_through_2558 hPrior
    exact ⟨A, B, hAB, hA, hB, hComposite, fun hs => hBoth hs.2⟩
  obtain ⟨hProd, ⟨hALo, hAC⟩, hBLo, hBC⟩ := additional_binary_rows hNew
  have hBase : (3 : ℕ) ≤ 10 ^ 361 := by decide +kernel
  have hNA := not_prime_of_fermat_check (by decide) (hBase.trans_lt hALo) hAC
  exact ⟨plusBlock s, minusBlock s, hProd, hALo, hBLo, Or.inl hNA, fun hGood =>
    ⟨hNA, not_prime_of_fermat_check (by decide) (hBase.trans_lt hBLo) (hBC hGood)⟩⟩

/-- The normalized eleven seed at exponent 2894 has a base-two Fermat witness. -/
theorem eleven_seed_composite_at_2894 :
    let Y := (1 + (11 : ℕ) ^ 2894) / 122
    1 < Y ∧ ¬ Y.Prime := by
  let Y := (1 + (11 : ℕ) ^ 2894) / 122
  have hY : 2 < Y ∧ FermatCheck Y 2 10100 := by
    dsimp only [Y, FermatCheck]
    decide +kernel
  exact ⟨(by decide : (1 : ℕ) ≤ 2).trans_lt hY.1,
    not_prime_of_fermat_check (by decide) hY.1 hY.2⟩

#print axioms binary_sophie_composite_blocks_at_2894
#print axioms eleven_seed_composite_at_2894

end OMA.Erdos1052Z11CompositeSeedBlocksAt2894
