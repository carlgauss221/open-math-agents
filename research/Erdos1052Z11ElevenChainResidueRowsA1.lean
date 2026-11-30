import Erdos1052Z11ElevenChainResidueNumeric

namespace OMA.Erdos1052Z11ElevenChainResidueNumeric

set_option maxRecDepth 22000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 10000

private theorem window_0_30_checked :
    elevenChainWindowCheck 0 30 = true := by
  decide +kernel

private theorem window_30_60_checked :
    elevenChainWindowCheck 30 30 = true := by
  decide +kernel

private theorem window_60_90_checked :
    elevenChainWindowCheck 60 30 = true := by
  decide +kernel

theorem eleven_chain_window_rows_0_90 {i : ℕ} (hHi : i < 90) :
    elevenChainWindowRow i := by
  by_cases hFirst : i < 30
  · exact eleven_chain_window_row_of_check window_0_30_checked (Nat.zero_le i) hFirst
  by_cases hSecond : i < 60
  · exact eleven_chain_window_row_of_check window_30_60_checked (by omega) hSecond
  exact eleven_chain_window_row_of_check window_60_90_checked (by omega) hHi

#print axioms eleven_chain_window_rows_0_90

end OMA.Erdos1052Z11ElevenChainResidueNumeric
