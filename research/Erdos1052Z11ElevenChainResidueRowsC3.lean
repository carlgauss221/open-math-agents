import Erdos1052Z11ElevenChainResidueNumeric

namespace OMA.Erdos1052Z11ElevenChainResidueNumeric

set_option maxRecDepth 24000
set_option maxHeartbeats 8500000
set_option exponentiation.threshold 10000

private theorem window_checked_960 :
    elevenChainWindowCheck 960 24 = true := by
  decide +kernel

private theorem window_checked_984 :
    elevenChainWindowCheck 984 24 = true := by
  decide +kernel

private theorem window_checked_1008 :
    elevenChainWindowCheck 1008 24 = true := by
  decide +kernel

private theorem window_checked_1032 :
    elevenChainWindowCheck 1032 24 = true := by
  decide +kernel

private theorem window_checked_1056 :
    elevenChainWindowCheck 1056 23 = true := by
  decide +kernel

theorem eleven_chain_window_rows_960_1079 {i : ℕ}
    (hLo : 960 ≤ i) (hi : i < 1079) : elevenChainWindowRow i := by
  by_cases h0 : i < 984
  · exact eleven_chain_window_row_of_check window_checked_960 hLo h0
  by_cases h1 : i < 1008
  · exact eleven_chain_window_row_of_check window_checked_984 (by omega) h1
  by_cases h2 : i < 1032
  · exact eleven_chain_window_row_of_check window_checked_1008 (by omega) h2
  by_cases h3 : i < 1056
  · exact eleven_chain_window_row_of_check window_checked_1032 (by omega) h3
  exact eleven_chain_window_row_of_check window_checked_1056 (by omega) hi

end OMA.Erdos1052Z11ElevenChainResidueNumeric
