import Erdos1052Z11FarHeavySmallSeedAt2446Base

namespace OMA.Erdos1052Z11FarHeavySmallSeedAt2446

set_option maxRecDepth 24000
set_option maxHeartbeats 22000000
set_option exponentiation.threshold 6000

theorem heavy_rows_4_checked : heavyCheckRange 126 16 = true := by
  decide +kernel

end OMA.Erdos1052Z11FarHeavySmallSeedAt2446
