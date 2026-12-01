import Erdos1052Z11SeedIndexDataThrough2558
import Erdos1052Z11CompositeSeedBlocksThrough1954
import Erdos1052Z11ElevenPrefixAt2362
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11CompositeSeedBlocksThrough2558

open OMA.Erdos1052Z11SeedIndexDataThrough2558 (binaryHalvesThrough2558)
open OMA.Erdos1052Z11SeedIndexDataThrough1954 (binaryHalvesThrough1954)
open OMA.Erdos1052Z11CompositeSeedBlocksThrough1954 (binary_sophie_composite_blocks_through_1954)
open OMA.Erdos1052Z11ElevenPrefixAt2362 (eleven_seed_composite_at_2362)
open private plusBlock minusBlock from Erdos1052Z11EarlyBinarySophieComposites
open private FermatCheck not_prime_of_fermat_check from Erdos1052Z11CompositeSeedBlocksThrough1294

set_option maxRecDepth 32000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 15000

private def AdditionalBinaryRow (s : ℕ) : Prop :=
  let A := plusBlock s
  let B := minusBlock s
  A * B = (2 ^ (2 * s) + 1) / 5 ∧
    (10 ^ 361 < A ∧ FermatCheck A 3 (s + 2)) ∧ (10 ^ 361 < B ∧ FermatCheck B 3 (s + 2))

private instance (s : ℕ) : Decidable (AdditionalBinaryRow s) := by
  unfold AdditionalBinaryRow FermatCheck
  infer_instance

private theorem additional_binary_rows {s : ℕ} (hs : s ∈ binaryHalvesThrough2558.drop 12) :
    AdditionalBinaryRow s := by
  change s ∈ ([5827, 5939, 6067, 6163, 6299, 6323, 6529, 6553, 6563,
    6569, 6619, 6691, 6961, 7211, 7219, 7243, 7321] : List ℕ) at hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

/-- At least one normalized Sophie Germain block is composite at every
retained half-index. Outside 5147 and 5323 both are composite. -/
theorem binary_sophie_composite_blocks_through_2558 {s : ℕ} (hs : s ∈ binaryHalvesThrough2558) :
    ∃ A B : ℕ, A * B = (2 ^ (2 * s) + 1) / 5 ∧
      10 ^ 361 < A ∧ 10 ^ 361 < B ∧ (¬ A.Prime ∨ ¬ B.Prime) ∧
      ((s ≠ 5147 ∧ s ≠ 5323) → ¬ A.Prime ∧ ¬ B.Prime) := by
  have hCases := (by decide +kernel : ∀ k ∈ binaryHalvesThrough2558,
    k ∈ binaryHalvesThrough1954 ∨ k ∈ binaryHalvesThrough2558.drop 12) s hs
  rcases hCases with hOld | hNew
  · obtain ⟨A, B, hProd, hALo, hBLo, hComposite, hBoth⟩ :=
      binary_sophie_composite_blocks_through_1954 hOld
    have hNo5479 : s ≠ 5479 := fun hEq => (by decide +kernel : 5479 ∉ binaryHalvesThrough2558) (hEq ▸ hs)
    exact ⟨A, B, hProd, hALo, hBLo, hComposite, fun h => hBoth ⟨h.1, h.2, hNo5479⟩⟩
  · obtain ⟨hProd, hPlus, hMinus⟩ := additional_binary_rows hNew
    have hBase : (3 : ℕ) ≤ 10 ^ 361 := by decide +kernel
    have hNA := not_prime_of_fermat_check (by decide) (hBase.trans_lt hPlus.1) hPlus.2
    have hNB := not_prime_of_fermat_check (by decide) (hBase.trans_lt hMinus.1) hMinus.2
    exact ⟨plusBlock s, minusBlock s, hProd, hPlus.1, hMinus.1, Or.inl hNA, fun _ => ⟨hNA, hNB⟩⟩

private def ElevenRow (e : ℕ) : Prop :=
  let Y := (1 + 11 ^ e) / 122
  2 < Y ∧ FermatCheck Y 2 9000

private instance (e : ℕ) : Decidable (ElevenRow e) := by
  unfold ElevenRow FermatCheck
  infer_instance

/-- Each of the normalized eleven seeds in the window is composite. -/
theorem eleven_seed_composite_through_2558 {e : ℕ}
    (he : e = 2362 ∨ e = 2446 ∨ e = 2458 ∨ e = 2558) :
    let Y := (1 + 11 ^ e) / 122
    1 < Y ∧ ¬ Y.Prime := by
  rcases he with rfl | he
  · exact eleven_seed_composite_at_2362
  let Y := (1 + 11 ^ e) / 122
  change 1 < Y ∧ ¬ Y.Prime
  have hRow : ElevenRow e := by
    rcases he with rfl | rfl | rfl <;> decide +kernel
  obtain ⟨hY, hCheck⟩ : 2 < Y ∧ FermatCheck Y 2 9000 := hRow
  exact ⟨(by decide : (1 : ℕ) ≤ 2).trans_lt hY, not_prime_of_fermat_check (by decide) hY hCheck⟩

#print axioms binary_sophie_composite_blocks_through_2558
#print axioms eleven_seed_composite_through_2558

end OMA.Erdos1052Z11CompositeSeedBlocksThrough2558
