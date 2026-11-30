import Erdos1052Z11NearExactTwelveEighthCriticalFloorCheck
import Erdos1052Z11NearExactTwelveEighthCriticalSecondNearHeadData

namespace OMA.Erdos1052Z11NearExactTwelveEighthCritical
open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)
open OMA.Erdos1052Z11NearExactTwelveBeforeEighth (all_of_parent_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem secondNearHeadBlock183OK :
    secondNearHeadBlock183.all (criticalHeadCheck 57541523968855453 25364273089539473407) = true := by
  have hFast : secondNearHeadBlock183.all (floorHeadCheck 57541523968855453 25364273089539473407) = true := by
    decide +kernel
  exact critical_head_list_of_floor hFast

theorem secondNearHeadBlock184OK :
    secondNearHeadBlock184.all (criticalHeadCheck 57541523968855453 25364273089539473407) = true := by
  have hFast : secondNearHeadBlock184.all (floorHeadCheck 57541523968855453 25364273089539473407) = true := by
    decide +kernel
  exact critical_head_list_of_floor hFast

theorem secondNearHeadBlock185OK :
    secondNearHeadBlock185.all (criticalHeadCheck 57541523968855453 25364273089539473407) = true := by
  have hFast : secondNearHeadBlock185.all (floorHeadCheck 57541523968855453 25364273089539473407) = true := by
    decide +kernel
  exact critical_head_list_of_floor hFast

theorem secondNearHeadBlock186OK :
    secondNearHeadBlock186.all (criticalHeadCheck 57541523968855453 25364273089539473407) = true := by
  have hFast : secondNearHeadBlock186.all (floorHeadCheck 57541523968855453 25364273089539473407) = true := by
    decide +kernel
  exact critical_head_list_of_floor hFast

theorem secondNearHeadBlock187OK :
    secondNearHeadBlock187.all (criticalHeadCheck 57541523968855453 25364273089539473407) = true := by
  have hFast : secondNearHeadBlock187.all (floorHeadCheck 57541523968855453 25364273089539473407) = true := by
    decide +kernel
  exact critical_head_list_of_floor hFast


end OMA.Erdos1052Z11NearExactTwelveEighthCritical
