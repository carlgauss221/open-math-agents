import Erdos1052Z11NearExactTwelveEighthCriticalFloorCheck
import Erdos1052Z11NearExactTwelveEighthCriticalSecondNearHeadData

namespace OMA.Erdos1052Z11NearExactTwelveEighthCritical
open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)
open OMA.Erdos1052Z11NearExactTwelveBeforeEighth (all_of_parent_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem secondNearHeadBlock246OK :
    secondNearHeadBlock246.all (criticalHeadCheck 57541523968855453 25364273089539473407) = true := by
  have hFast : secondNearHeadBlock246.all (floorHeadCheck 57541523968855453 25364273089539473407) = true := by
    decide +kernel
  exact critical_head_list_of_floor hFast

theorem secondNearHeadBlock247OK :
    secondNearHeadBlock247.all (criticalHeadCheck 57541523968855453 25364273089539473407) = true := by
  have hFast : secondNearHeadBlock247.all (floorHeadCheck 57541523968855453 25364273089539473407) = true := by
    decide +kernel
  exact critical_head_list_of_floor hFast

theorem secondNearHeadBlock248OK :
    secondNearHeadBlock248.all (criticalHeadCheck 57541523968855453 25364273089539473407) = true := by
  have hFast : secondNearHeadBlock248.all (floorHeadCheck 57541523968855453 25364273089539473407) = true := by
    decide +kernel
  exact critical_head_list_of_floor hFast

theorem secondNearHeadBlock249OK :
    secondNearHeadBlock249.all (criticalHeadCheck 57541523968855453 25364273089539473407) = true := by
  have hFast : secondNearHeadBlock249.all (floorHeadCheck 57541523968855453 25364273089539473407) = true := by
    decide +kernel
  exact critical_head_list_of_floor hFast

theorem secondNearHeadBlock250OK :
    secondNearHeadBlock250.all (criticalHeadCheck 57541523968855453 25364273089539473407) = true := by
  have hFast : secondNearHeadBlock250.all (floorHeadCheck 57541523968855453 25364273089539473407) = true := by
    decide +kernel
  exact critical_head_list_of_floor hFast


end OMA.Erdos1052Z11NearExactTwelveEighthCritical
