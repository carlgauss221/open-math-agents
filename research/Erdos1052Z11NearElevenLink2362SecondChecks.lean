import Erdos1052Z11NearElevenLink2362Kernel
import Erdos1052Z11NearElevenLink1138Parts

namespace OMA.Erdos1052Z11NearElevenLink2362

open OMA.Erdos1052Z11NearElevenLink1138 (secondElevenParts)

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 6000

theorem near_eleven_2362_second_checked :
    nearEleven2362TreeCheck secondElevenParts = true := by
  decide +kernel

#print axioms near_eleven_2362_second_checked

end OMA.Erdos1052Z11NearElevenLink2362
