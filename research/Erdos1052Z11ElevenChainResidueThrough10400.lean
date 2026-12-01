import Erdos1052Z11ElevenChainResidueNumeric
import Mathlib.Tactic.IntervalCases

namespace OMA.Erdos1052Z11ElevenChainResidueThrough10400

open OMA.Erdos1052Z11ElevenChainResidueNumeric
  (elevenChainWindowRow elevenChainWindowCheck eleven_chain_window_row_of_check)

set_option maxRecDepth 24000
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 20000

private theorem extended_window_block_checked {block : ℕ} (hBlock : block < 11) :
    elevenChainWindowCheck (1079 + 128 * block) (min 128 (2391 - (1079 + 128 * block))) = true := by
  interval_cases block <;> decide +kernel

/-- Every exponent in this range with residue two modulo four passes the
terminal supplier residue test. -/
theorem eleven_residue_at_exponent_5154_to_10400 {e : ℕ}
    (heLo : 5154 ≤ e) (heHi : e < 10400) (he4 : e % 4 = 2) :
    let M := (2 : ℕ) ^ (7 * e / 4 - 15)
    let Y := (1 + 11 ^ e) / 122
    let B := (Y + M - 5) / (M - 4)
    5 ≤ M ∧ 0 < Y ∧ Y ≤ (M - 4) * B ∧ Y % M + 4 * B < M := by
  let i := (e - 838) / 4
  have heEq : 838 + 4 * i = e := by dsimp only [i]; omega
  have hiLo : 1079 ≤ i := by dsimp only [i]; omega
  have hiHi : i < 2391 := by dsimp only [i]; omega
  let block := (i - 1079) / 128
  let start := 1079 + 128 * block
  have hBlock : block < 11 := by dsimp only [block]; omega
  have hStart : start ≤ i := by dsimp only [start, block]; omega
  have hLocal : i - start < 128 := by dsimp only [start, block]; omega
  have hEnd : i < start + min 128 (2391 - start) := by
    have hOffset : i - start < min 128 (2391 - start) :=
      lt_min hLocal (by omega)
    omega
  have hRow : elevenChainWindowRow i :=
    eleven_chain_window_row_of_check (extended_window_block_checked hBlock) hStart hEnd
  simpa only [elevenChainWindowRow, heEq] using hRow

#print axioms eleven_residue_at_exponent_5154_to_10400

end OMA.Erdos1052Z11ElevenChainResidueThrough10400
