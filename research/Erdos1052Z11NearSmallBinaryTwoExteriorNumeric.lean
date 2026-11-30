import Erdos1052Z11NearSmallBinaryTwoExteriorArithmetic
import Erdos1052Z11NearNineResidueBucketData

namespace OMA.Erdos1052Z11NearSmallBinaryTwoExteriorChecks

open OMA.Erdos1052Z11NearNineResidueBuckets (nearNineResidueBucket)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6500000 in
set_option exponentiation.threshold 5500 in
theorem near_two_exterior_checked : nearTwoExteriorCheck nearNineResidueBucket = true := by
  decide +kernel

end OMA.Erdos1052Z11NearSmallBinaryTwoExteriorChecks
