import Erdos1052Z11ElevenChainResidueNumeric

namespace OMA.Erdos1052Z11ElevenChainResidueNumeric

set_option maxRecDepth 24000
set_option maxHeartbeats 9000000
set_option exponentiation.threshold 10000

theorem eleven_chain_window_rows_432_456_checked :
    elevenChainWindowCheck 432 24 = true := by
  decide +kernel

theorem eleven_chain_window_rows_456_480_checked :
    elevenChainWindowCheck 456 24 = true := by
  decide +kernel

theorem eleven_chain_window_rows_480_504_checked :
    elevenChainWindowCheck 480 24 = true := by
  decide +kernel

end OMA.Erdos1052Z11ElevenChainResidueNumeric
