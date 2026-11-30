import Erdos1052Z11ElevenChainResidueRowsC1
import Erdos1052Z11ElevenChainResidueRowsC2
import Erdos1052Z11ElevenChainResidueRowsC3

namespace OMA.Erdos1052Z11ElevenChainResidueNumeric

/-- The rows with indices in the third part of the certified exponent window. -/
theorem eleven_chain_window_rows_720_1079 {i : ℕ} (hLo : 720 ≤ i) (hi : i < 1079) :
    elevenChainWindowRow i := by
  by_cases h1 : i < 840
  · exact eleven_chain_window_rows_720_840 hLo h1
  by_cases h2 : i < 960
  · exact eleven_chain_window_rows_840_960 (by omega) h2
  exact eleven_chain_window_rows_960_1079 (by omega) hi

#print axioms eleven_chain_window_rows_720_1079

end OMA.Erdos1052Z11ElevenChainResidueNumeric
