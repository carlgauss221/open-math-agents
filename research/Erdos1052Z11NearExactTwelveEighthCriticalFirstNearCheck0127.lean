import Erdos1052Z11NearExactTwelveEighthCriticalFloorCheck
import Erdos1052Z11NearExactTwelveEighthCriticalFirstNearHeadData

namespace OMA.Erdos1052Z11NearExactTwelveEighthCritical
open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)
open OMA.Erdos1052Z11NearExactTwelveBeforeEighth (all_of_parent_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem firstNearHeadBlock260OK :
    firstNearHeadBlock260.all (criticalHeadCheck 57541523965341613 25364273089539473407) = true := by
  have hFast : firstNearHeadBlock260.all (floorHeadCheck 57541523965341613 25364273089539473407) = true := by
    decide +kernel
  exact critical_head_list_of_floor hFast

theorem firstNearHeadBlock261OK :
    firstNearHeadBlock261.all (criticalHeadCheck 57541523965341613 25364273089539473407) = true := by
  have hFast : firstNearHeadBlock261.all (floorHeadCheck 57541523965341613 25364273089539473407) = true := by
    decide +kernel
  exact critical_head_list_of_floor hFast

theorem firstNearHeadBlock262OK :
    firstNearHeadBlock262.all (criticalHeadCheck 57541523965341613 25364273089539473407) = true := by
  have hFast : firstNearHeadBlock262.all (floorHeadCheck 57541523965341613 25364273089539473407) = true := by
    decide +kernel
  exact critical_head_list_of_floor hFast

theorem firstNearHeadBlock263OK :
    firstNearHeadBlock263.all (criticalHeadCheck 57541523965341613 25364273089539473407) = true := by
  have hFast : firstNearHeadBlock263.all (floorHeadCheck 57541523965341613 25364273089539473407) = true := by
    decide +kernel
  exact critical_head_list_of_floor hFast

theorem firstNearHeadBlock264OK :
    firstNearHeadBlock264.all (criticalHeadCheck 57541523965341613 25364273089539473407) = true := by
  have hFast : firstNearHeadBlock264.all (floorHeadCheck 57541523965341613 25364273089539473407) = true := by
    decide +kernel
  exact critical_head_list_of_floor hFast


end OMA.Erdos1052Z11NearExactTwelveEighthCritical
