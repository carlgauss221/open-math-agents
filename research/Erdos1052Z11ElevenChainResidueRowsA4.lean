import Erdos1052Z11ElevenChainResidueNumeric

namespace OMA.Erdos1052Z11ElevenChainResidueNumeric

set_option maxRecDepth 22000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 10000

private theorem window_270_300_checked :
    elevenChainWindowCheck 270 30 = true := by
  decide +kernel

private theorem window_300_330_checked :
    elevenChainWindowCheck 300 30 = true := by
  decide +kernel

private theorem window_330_360_checked :
    elevenChainWindowCheck 330 30 = true := by
  decide +kernel

theorem eleven_chain_window_rows_270_360 {i : ℕ} (hLo : 270 ≤ i) (hHi : i < 360) :
    elevenChainWindowRow i := by
  by_cases hFirst : i < 300
  · exact eleven_chain_window_row_of_check window_270_300_checked hLo hFirst
  by_cases hSecond : i < 330
  · exact eleven_chain_window_row_of_check window_300_330_checked (by omega) hSecond
  exact eleven_chain_window_row_of_check window_330_360_checked (by omega) hHi

#print axioms eleven_chain_window_rows_270_360

end OMA.Erdos1052Z11ElevenChainResidueNumeric
