import Erdos1052Z11ElevenChainResidueNumeric

namespace OMA.Erdos1052Z11ElevenChainResidueNumeric

set_option maxRecDepth 22000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 10000

private theorem window_90_120_checked :
    elevenChainWindowCheck 90 30 = true := by
  decide +kernel

private theorem window_120_150_checked :
    elevenChainWindowCheck 120 30 = true := by
  decide +kernel

private theorem window_150_180_checked :
    elevenChainWindowCheck 150 30 = true := by
  decide +kernel

theorem eleven_chain_window_rows_90_180 {i : ℕ} (hLo : 90 ≤ i) (hHi : i < 180) :
    elevenChainWindowRow i := by
  by_cases hFirst : i < 120
  · exact eleven_chain_window_row_of_check window_90_120_checked hLo hFirst
  by_cases hSecond : i < 150
  · exact eleven_chain_window_row_of_check window_120_150_checked (by omega) hSecond
  exact eleven_chain_window_row_of_check window_150_180_checked (by omega) hHi

#print axioms eleven_chain_window_rows_90_180

end OMA.Erdos1052Z11ElevenChainResidueNumeric
