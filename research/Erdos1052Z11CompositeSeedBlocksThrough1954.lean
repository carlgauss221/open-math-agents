import Erdos1052Z11SeedIndexDataThrough1954
import Erdos1052Z11CompositeSeedBlocksThrough1726
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11CompositeSeedBlocksThrough1954

open OMA.Erdos1052Z11SeedIndexDataThrough1954 (binaryHalvesThrough1954)
open OMA.Erdos1052Z11SeedIndexDataThrough1726 (binaryHalvesThrough1726)
open OMA.Erdos1052Z11CompositeSeedBlocksThrough1726 (binary_sophie_composite_blocks_through_1726)
open private plusBlock minusBlock from Erdos1052Z11EarlyBinarySophieComposites
open private FermatCheck not_prime_of_fermat_check from Erdos1052Z11CompositeSeedBlocksThrough1294

set_option maxRecDepth 24000
set_option maxHeartbeats 9000000
set_option exponentiation.threshold 12000

private def AdditionalBinaryRow (s : ℕ) : Prop :=
  let A := plusBlock s
  let B := minusBlock s
  A * B = (2 ^ (2 * s) + 1) / 5 ∧ 10 ^ 361 < A ∧ 10 ^ 361 < B ∧
    (((s = 5147 ∨ s = 5323) ∧ FermatCheck A 3 (s + 2)) ∨
      (s = 5479 ∧ FermatCheck B 3 (s + 2)) ∨
      (FermatCheck A 3 (s + 2) ∧ FermatCheck B 3 (s + 2)))

private instance (s : ℕ) : Decidable (AdditionalBinaryRow s) := by
  unfold AdditionalBinaryRow FermatCheck
  infer_instance

private theorem additional_binary_rows {s : ℕ} (hs : s ∈ binaryHalvesThrough1954.drop 19) :
    AdditionalBinaryRow s := by
  change s ∈ ([5081, 5101, 5147, 5227, 5279, 5323, 5381, 5399, 5419, 5471, 5479] : List ℕ) at hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

/-- At least one normalized Sophie Germain block is composite for every
retained half-index. Outside the three exceptional indices both are composite. -/
theorem binary_sophie_composite_blocks_through_1954 {s : ℕ} (hs : s ∈ binaryHalvesThrough1954) :
    ∃ A B : ℕ, A * B = (2 ^ (2 * s) + 1) / 5 ∧
      10 ^ 361 < A ∧ 10 ^ 361 < B ∧ (¬ A.Prime ∨ ¬ B.Prime) ∧
      ((s ≠ 5147 ∧ s ≠ 5323 ∧ s ≠ 5479) → ¬ A.Prime ∧ ¬ B.Prime) := by
  have hCases := (by decide +kernel : ∀ k ∈ binaryHalvesThrough1954,
    k ∈ binaryHalvesThrough1726 ∨ k ∈ binaryHalvesThrough1954.drop 19) s hs
  rcases hCases with hOld | hNew
  · obtain ⟨A, B, hProd, hALo, hBLo, hNA, hNB⟩ := binary_sophie_composite_blocks_through_1726 hOld
    exact ⟨A, B, hProd, hALo, hBLo, Or.inl hNA, fun _ => ⟨hNA, hNB⟩⟩
  · obtain ⟨hProd, hALo, hBLo, hCheck⟩ := additional_binary_rows hNew
    have hBase : (3 : ℕ) ≤ 10 ^ 361 := by decide +kernel
    have hNA (h : FermatCheck (plusBlock s) 3 (s + 2)) : ¬ (plusBlock s).Prime :=
      not_prime_of_fermat_check (by decide) (hBase.trans_lt hALo) h
    have hNB (h : FermatCheck (minusBlock s) 3 (s + 2)) : ¬ (minusBlock s).Prime :=
      not_prime_of_fermat_check (by decide) (hBase.trans_lt hBLo) h
    refine ⟨plusBlock s, minusBlock s, hProd, hALo, hBLo, ?_⟩
    rcases hCheck with ⟨hExc, hF⟩ | ⟨hExc, hF⟩ | ⟨hPlus, hMinus⟩
    · exact ⟨Or.inl (hNA hF), fun h => (hExc.elim h.1 h.2.1).elim⟩
    · exact ⟨Or.inr (hNB hF), fun h => (h.2.2 hExc).elim⟩
    · exact ⟨Or.inl (hNA hPlus), fun _ => ⟨hNA hPlus, hNB hMinus⟩⟩

private def ElevenRow (e : ℕ) : Prop :=
  let Y := (1 + 11 ^ e) / 122
  2 < Y ∧ FermatCheck Y 2 6800

private instance (e : ℕ) : Decidable (ElevenRow e) := by
  unfold ElevenRow FermatCheck
  infer_instance

/-- The normalized eleven seeds have base-two Fermat witnesses. -/
theorem eleven_seed_composite_through_1954 {e : ℕ} (he : e = 1906 ∨ e = 1954) :
    let Y := (1 + 11 ^ e) / 122
    1 < Y ∧ ¬ Y.Prime := by
  let Y := (1 + 11 ^ e) / 122
  change 1 < Y ∧ ¬ Y.Prime
  have hRow : ElevenRow e := by
    rcases he with rfl | rfl <;> decide +kernel
  obtain ⟨hY, hCheck⟩ : 2 < Y ∧ FermatCheck Y 2 6800 := hRow
  exact ⟨(by decide : (1 : ℕ) ≤ 2).trans_lt hY, not_prime_of_fermat_check (by decide) hY hCheck⟩

#print axioms binary_sophie_composite_blocks_through_1954
#print axioms eleven_seed_composite_through_1954

end OMA.Erdos1052Z11CompositeSeedBlocksThrough1954
