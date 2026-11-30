import Erdos1052Z11ElevenChainResidueNumeric

namespace OMA.Erdos1052Z11ElevenChainResidueNumeric

set_option maxRecDepth 24000
set_option maxHeartbeats 8500000
set_option exponentiation.threshold 10000

private theorem window_checked_840 :
    elevenChainWindowCheck 840 24 = true := by
  decide +kernel

private theorem window_checked_864 :
    elevenChainWindowCheck 864 24 = true := by
  decide +kernel

private theorem window_checked_888 :
    elevenChainWindowCheck 888 24 = true := by
  decide +kernel

private theorem window_checked_912 :
    elevenChainWindowCheck 912 24 = true := by
  decide +kernel

private theorem window_checked_936 :
    elevenChainWindowCheck 936 24 = true := by
  decide +kernel

theorem eleven_chain_window_rows_840_960 {i : ℕ}
    (hLo : 840 ≤ i) (hi : i < 960) : elevenChainWindowRow i := by
  by_cases h0 : i < 864
  · exact eleven_chain_window_row_of_check window_checked_840 hLo h0
  by_cases h1 : i < 888
  · exact eleven_chain_window_row_of_check window_checked_864 (by omega) h1
  by_cases h2 : i < 912
  · exact eleven_chain_window_row_of_check window_checked_888 (by omega) h2
  by_cases h3 : i < 936
  · exact eleven_chain_window_row_of_check window_checked_912 (by omega) h3
  exact eleven_chain_window_row_of_check window_checked_936 (by omega) hi

end OMA.Erdos1052Z11ElevenChainResidueNumeric
