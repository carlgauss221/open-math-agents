import Erdos1052Z11NearExactTwelveEighthCriticalFloorCheck
import Erdos1052Z11NearExactTwelveEighthCriticalFirstNearHeadData

namespace OMA.Erdos1052Z11NearExactTwelveEighthCritical
open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)
open OMA.Erdos1052Z11NearExactTwelveBeforeEighth (all_of_parent_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem firstNearHeadBlock360OK :
    firstNearHeadBlock360.all (criticalHeadCheck 57541523965341613 25364273089539473407) = true := by
  have hFast : firstNearHeadBlock360.all (floorHeadCheck 57541523965341613 25364273089539473407) = true := by
    decide +kernel
  exact critical_head_list_of_floor hFast

theorem firstNearHeadBlock361OK :
    firstNearHeadBlock361.all (criticalHeadCheck 57541523965341613 25364273089539473407) = true := by
  have hFast : firstNearHeadBlock361.all (floorHeadCheck 57541523965341613 25364273089539473407) = true := by
    decide +kernel
  exact critical_head_list_of_floor hFast

theorem firstNearHeadBlock362OK :
    firstNearHeadBlock362.all (criticalHeadCheck 57541523965341613 25364273089539473407) = true := by
  have hFast : firstNearHeadBlock362.all (floorHeadCheck 57541523965341613 25364273089539473407) = true := by
    decide +kernel
  exact critical_head_list_of_floor hFast

theorem firstNearHeadBlock363OK :
    firstNearHeadBlock363.all (criticalHeadCheck 57541523965341613 25364273089539473407) = true := by
  have hFast : firstNearHeadBlock363.all (floorHeadCheck 57541523965341613 25364273089539473407) = true := by
    decide +kernel
  exact critical_head_list_of_floor hFast

theorem firstNearHeadBlock364OK :
    firstNearHeadBlock364.all (criticalHeadCheck 57541523965341613 25364273089539473407) = true := by
  have hFast : firstNearHeadBlock364.all (floorHeadCheck 57541523965341613 25364273089539473407) = true := by
    decide +kernel
  exact critical_head_list_of_floor hFast

theorem firstNearHeadBlock365OK :
    firstNearHeadBlock365.all (criticalHeadCheck 57541523965341613 25364273089539473407) = true := by
  have hFast : firstNearHeadBlock365.all (floorHeadCheck 57541523965341613 25364273089539473407) = true := by
    decide +kernel
  exact critical_head_list_of_floor hFast


end OMA.Erdos1052Z11NearExactTwelveEighthCritical
