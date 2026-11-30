import Erdos1052Z11NearExactTwelveEighthCriticalFloorCheck
import Erdos1052Z11NearExactTwelveEighthCriticalFirstNearHeadData

namespace OMA.Erdos1052Z11NearExactTwelveEighthCritical
open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)
open OMA.Erdos1052Z11NearExactTwelveBeforeEighth (all_of_parent_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem firstNearHeadBlock176OK :
    firstNearHeadBlock176.all (criticalHeadCheck 57541523965341613 25364273089539473407) = true := by
  have hFast : firstNearHeadBlock176.all (floorHeadCheck 57541523965341613 25364273089539473407) = true := by
    decide +kernel
  exact critical_head_list_of_floor hFast

theorem firstNearHeadBlock177OK :
    firstNearHeadBlock177.all (criticalHeadCheck 57541523965341613 25364273089539473407) = true := by
  have hFast : firstNearHeadBlock177.all (floorHeadCheck 57541523965341613 25364273089539473407) = true := by
    decide +kernel
  exact critical_head_list_of_floor hFast

theorem firstNearHeadBlock178OK :
    firstNearHeadBlock178.all (criticalHeadCheck 57541523965341613 25364273089539473407) = true := by
  have hFast : firstNearHeadBlock178.all (floorHeadCheck 57541523965341613 25364273089539473407) = true := by
    decide +kernel
  exact critical_head_list_of_floor hFast

theorem firstNearHeadBlock179OK :
    firstNearHeadBlock179.all (criticalHeadCheck 57541523965341613 25364273089539473407) = true := by
  have hFast : firstNearHeadBlock179.all (floorHeadCheck 57541523965341613 25364273089539473407) = true := by
    decide +kernel
  exact critical_head_list_of_floor hFast

theorem firstNearHeadBlock180OK :
    firstNearHeadBlock180.all (criticalHeadCheck 57541523965341613 25364273089539473407) = true := by
  have hFast : firstNearHeadBlock180.all (floorHeadCheck 57541523965341613 25364273089539473407) = true := by
    decide +kernel
  exact critical_head_list_of_floor hFast


end OMA.Erdos1052Z11NearExactTwelveEighthCritical
