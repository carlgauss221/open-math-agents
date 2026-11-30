import Erdos1052Z11NearExactTwelveEighthCriticalFloorCheck
import Erdos1052Z11NearExactTwelveEighthCriticalSecondNearHeadData

namespace OMA.Erdos1052Z11NearExactTwelveEighthCritical
open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)
open OMA.Erdos1052Z11NearExactTwelveBeforeEighth (all_of_parent_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem secondNearHeadBlock115OK :
    secondNearHeadBlock115.all (criticalHeadCheck 57541523968855453 25364273089539473407) = true := by
  have hFast : secondNearHeadBlock115.all (floorHeadCheck 57541523968855453 25364273089539473407) = true := by
    decide +kernel
  exact critical_head_list_of_floor hFast

theorem secondNearHeadBlock116OK :
    secondNearHeadBlock116.all (criticalHeadCheck 57541523968855453 25364273089539473407) = true := by
  have hFast : secondNearHeadBlock116.all (floorHeadCheck 57541523968855453 25364273089539473407) = true := by
    decide +kernel
  exact critical_head_list_of_floor hFast

theorem secondNearHeadBlock117OK :
    secondNearHeadBlock117.all (criticalHeadCheck 57541523968855453 25364273089539473407) = true := by
  have hFast : secondNearHeadBlock117.all (floorHeadCheck 57541523968855453 25364273089539473407) = true := by
    decide +kernel
  exact critical_head_list_of_floor hFast

theorem secondNearHeadBlock118OK :
    secondNearHeadBlock118.all (criticalHeadCheck 57541523968855453 25364273089539473407) = true := by
  have hFast : secondNearHeadBlock118.all (floorHeadCheck 57541523968855453 25364273089539473407) = true := by
    decide +kernel
  exact critical_head_list_of_floor hFast

theorem secondNearHeadBlock119OK :
    secondNearHeadBlock119.all (criticalHeadCheck 57541523968855453 25364273089539473407) = true := by
  have hFast : secondNearHeadBlock119.all (floorHeadCheck 57541523968855453 25364273089539473407) = true := by
    decide +kernel
  exact critical_head_list_of_floor hFast


end OMA.Erdos1052Z11NearExactTwelveEighthCritical
