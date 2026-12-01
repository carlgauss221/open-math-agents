import Erdos1052Z11SeedIndexDataThrough1726
import Erdos1052Z11CompositeSeedBlocksThrough1294
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11CompositeSeedBlocksThrough1726

open OMA.Erdos1052Z11SeedIndexDataThrough1726 (binaryHalvesThrough1726)
open OMA.Erdos1052Z11SeedIndexDataThrough1294 (binaryHalvesThrough1294)
open OMA.Erdos1052Z11CompositeSeedBlocksThrough1294 (binary_sophie_composite_blocks_through_1294)
open private plusBlock minusBlock from Erdos1052Z11EarlyBinarySophieComposites
open private FermatCheck not_prime_of_fermat_check from Erdos1052Z11CompositeSeedBlocksThrough1294

set_option maxRecDepth 24000
set_option maxHeartbeats 9000000
set_option exponentiation.threshold 12000

private def additionalBinaryHalves : List ℕ :=
  [4093, 4153, 4243, 4339, 4463, 4561, 4861, 4871, 4903, 4957, 4967, 5021, 5023]

private def AdditionalBinaryRow (s : ℕ) : Prop :=
  let A := plusBlock s
  let B := minusBlock s
  A * B = (2 ^ (2 * s) + 1) / 5 ∧
    (10 ^ 361 < A ∧ FermatCheck A 3 (s + 2)) ∧ (10 ^ 361 < B ∧ FermatCheck B 3 (s + 2))

private instance (s : ℕ) : Decidable (AdditionalBinaryRow s) := by
  unfold AdditionalBinaryRow FermatCheck
  infer_instance

private theorem additional_binary_rows {s : ℕ} (hs : s ∈ additionalBinaryHalves) :
    AdditionalBinaryRow s := by
  simp only [additionalBinaryHalves, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

/-- Each surviving binary half-index has two composite normalized Sophie
Germain blocks exceeding the bound on the small exterior product. -/
theorem binary_sophie_composite_blocks_through_1726 {s : ℕ} (hs : s ∈ binaryHalvesThrough1726) :
    ∃ A B : ℕ, A * B = (2 ^ (2 * s) + 1) / 5 ∧
      10 ^ 361 < A ∧ 10 ^ 361 < B ∧ ¬ A.Prime ∧ ¬ B.Prime := by
  have hCases := (by decide +kernel : ∀ k ∈ binaryHalvesThrough1726,
    k ∈ binaryHalvesThrough1294 ∨ k ∈ additionalBinaryHalves) s hs
  rcases hCases with hOld | hNew
  · exact binary_sophie_composite_blocks_through_1294 hOld
  · obtain ⟨hProd, hPlus, hMinus⟩ := additional_binary_rows hNew
    have hBase : (3 : ℕ) ≤ 10 ^ 361 := by decide +kernel
    exact ⟨plusBlock s, minusBlock s, hProd, hPlus.1, hMinus.1,
      not_prime_of_fermat_check (by decide) (hBase.trans_lt hPlus.1) hPlus.2,
      not_prime_of_fermat_check (by decide) (hBase.trans_lt hMinus.1) hMinus.2⟩

private def ElevenRow (e : ℕ) : Prop :=
  let Y := (1 + 11 ^ e) / 122
  2 < Y ∧ FermatCheck Y 2 5800

private instance (e : ℕ) : Decidable (ElevenRow e) := by
  unfold ElevenRow FermatCheck
  infer_instance

/-- The three eleven seeds in the remaining window are composite. -/
theorem eleven_seed_composite_through_1726 {e : ℕ} (he : e = 1574 ∨ e = 1646 ∨ e = 1658) :
    let Y := (1 + 11 ^ e) / 122
    1 < Y ∧ ¬ Y.Prime := by
  let Y := (1 + 11 ^ e) / 122
  change 1 < Y ∧ ¬ Y.Prime
  have hRow : ElevenRow e := by
    rcases he with rfl | rfl | rfl <;> decide +kernel
  obtain ⟨hY, hCheck⟩ : 2 < Y ∧ FermatCheck Y 2 5800 := hRow
  exact ⟨(by decide : (1 : ℕ) ≤ 2).trans_lt hY, not_prime_of_fermat_check (by decide) hY hCheck⟩

#print axioms binary_sophie_composite_blocks_through_1726
#print axioms eleven_seed_composite_through_1726

end OMA.Erdos1052Z11CompositeSeedBlocksThrough1726
