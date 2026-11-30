import Mathlib.Data.Nat.ModEq

namespace OMA.Erdos1052Z11ElevenChainResidueNumeric

/-- The seed and modulus used to rule out a three-link supplier chain in this row. -/
def elevenChainWindowRow (i : ℕ) : Prop :=
  let e := 838 + 4 * i
  let M := 2 ^ (7 * e / 4 - 15)
  let Y := (1 + 11 ^ e) / 122
  let B := (Y + M - 5) / (M - 4)
  5 ≤ M ∧ 0 < Y ∧ Y ≤ (M - 4) * B ∧ Y % M + 4 * B < M

instance (i : ℕ) : Decidable (elevenChainWindowRow i) := by
  unfold elevenChainWindowRow
  infer_instance

/-- Check a consecutive group of eleven exponent rows. -/
def elevenChainWindowCheck (start count : ℕ) : Bool :=
  (List.range count).all fun offset => decide (elevenChainWindowRow (start + offset))

theorem eleven_chain_window_row_of_check {start count i : ℕ}
    (hCheck : elevenChainWindowCheck start count = true) (hLo : start ≤ i)
    (hHi : i < start + count) : elevenChainWindowRow i := by
  have hOffset : i - start ∈ List.range count := List.mem_range.mpr (by omega)
  have hRow := List.all_eq_true.mp hCheck (i - start) hOffset
  rw [show start + (i - start) = i by omega] at hRow
  exact of_decide_eq_true hRow

#print axioms eleven_chain_window_row_of_check

end OMA.Erdos1052Z11ElevenChainResidueNumeric
