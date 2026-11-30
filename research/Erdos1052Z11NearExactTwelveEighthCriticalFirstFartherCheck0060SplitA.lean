import Erdos1052Z11NearExactTwelveEighthCriticalFloorCheck
import Erdos1052Z11NearExactTwelveEighthCriticalFirstFartherHeadData

namespace OMA.Erdos1052Z11NearExactTwelveEighthCritical
open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)
open OMA.Erdos1052Z11NearExactTwelveBeforeEighth (all_of_parent_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem firstFartherHeadBlock140OK :
    firstFartherHeadBlock140.all (criticalHeadCheck 57541523965341613 40509232342592651263) = true := by
  have hFast : firstFartherHeadBlock140.all (floorHeadCheck 57541523965341613 40509232342592651263) = true := by
    decide +kernel
  exact critical_head_list_of_floor hFast

theorem firstFartherHeadBlock141OK :
    firstFartherHeadBlock141.all (criticalHeadCheck 57541523965341613 40509232342592651263) = true := by
  have hFast : firstFartherHeadBlock141.all (floorHeadCheck 57541523965341613 40509232342592651263) = true := by
    decide +kernel
  exact critical_head_list_of_floor hFast

theorem firstFartherHeadBlock142OK :
    firstFartherHeadBlock142.all (criticalHeadCheck 57541523965341613 40509232342592651263) = true := by
  have hFast : firstFartherHeadBlock142.all (floorHeadCheck 57541523965341613 40509232342592651263) = true := by
    decide +kernel
  exact critical_head_list_of_floor hFast


end OMA.Erdos1052Z11NearExactTwelveEighthCritical
