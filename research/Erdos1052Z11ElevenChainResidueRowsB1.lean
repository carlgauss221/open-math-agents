import Erdos1052Z11ElevenChainResidueNumeric

namespace OMA.Erdos1052Z11ElevenChainResidueNumeric

set_option maxRecDepth 24000
set_option maxHeartbeats 9000000
set_option exponentiation.threshold 10000

theorem eleven_chain_window_rows_360_384_checked :
    elevenChainWindowCheck 360 24 = true := by
  decide +kernel

theorem eleven_chain_window_rows_384_408_checked :
    elevenChainWindowCheck 384 24 = true := by
  decide +kernel

theorem eleven_chain_window_rows_408_432_checked :
    elevenChainWindowCheck 408 24 = true := by
  decide +kernel

end OMA.Erdos1052Z11ElevenChainResidueNumeric
