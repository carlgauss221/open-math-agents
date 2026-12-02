import Mathlib.Data.Fintype.Fin

namespace OMA.Erdos1052Z11TerminalWeightChecksThrough3554

set_option maxRecDepth 18000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 10000

/-- The terminal residue bound for every eleven exponent congruent to two
modulo four from 3202 through 3554. -/
theorem terminal_residues_through3554 :
    ∀ i : Fin 89,
      let Y := (1 + 11 ^ (3202 + 4 * i.val)) / 122
      let modulus : ℕ := 2 ^ 6148
      let B := (Y + modulus - 5) / (modulus - 4)
      5 ≤ modulus ∧ 0 < Y ∧ Y ≤ (modulus - 4) * B ∧ Y % modulus + 4 * B < modulus := by
  decide +kernel

#print axioms terminal_residues_through3554

end OMA.Erdos1052Z11TerminalWeightChecksThrough3554
