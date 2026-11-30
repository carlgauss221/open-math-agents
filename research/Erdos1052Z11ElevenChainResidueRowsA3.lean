import Erdos1052Z11ElevenChainResidueNumeric

namespace OMA.Erdos1052Z11ElevenChainResidueNumeric

set_option maxRecDepth 22000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 10000

private theorem window_180_210_checked :
    elevenChainWindowCheck 180 30 = true := by
  decide +kernel

private theorem window_210_240_checked :
    elevenChainWindowCheck 210 30 = true := by
  decide +kernel

private theorem window_240_270_checked :
    elevenChainWindowCheck 240 30 = true := by
  decide +kernel

theorem eleven_chain_window_rows_180_270 {i : ℕ} (hLo : 180 ≤ i) (hHi : i < 270) :
    elevenChainWindowRow i := by
  by_cases hFirst : i < 210
  · exact eleven_chain_window_row_of_check window_180_210_checked hLo hFirst
  by_cases hSecond : i < 240
  · exact eleven_chain_window_row_of_check window_210_240_checked (by omega) hSecond
  exact eleven_chain_window_row_of_check window_240_270_checked (by omega) hHi

#print axioms eleven_chain_window_rows_180_270

end OMA.Erdos1052Z11ElevenChainResidueNumeric
