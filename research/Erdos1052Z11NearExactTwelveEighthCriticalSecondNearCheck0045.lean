import Erdos1052Z11NearExactTwelveEighthCriticalFloorCheck
import Erdos1052Z11NearExactTwelveEighthCriticalSecondNearHeadData

namespace OMA.Erdos1052Z11NearExactTwelveEighthCritical
open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)
open OMA.Erdos1052Z11NearExactTwelveBeforeEighth (all_of_parent_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem secondNearHeadBlock120OK :
    secondNearHeadBlock120.all (criticalHeadCheck 57541523968855453 25364273089539473407) = true := by
  have hFast : secondNearHeadBlock120.all (floorHeadCheck 57541523968855453 25364273089539473407) = true := by
    decide +kernel
  exact critical_head_list_of_floor hFast

theorem secondNearHeadBlock121OK :
    secondNearHeadBlock121.all (criticalHeadCheck 57541523968855453 25364273089539473407) = true := by
  have hFast : secondNearHeadBlock121.all (floorHeadCheck 57541523968855453 25364273089539473407) = true := by
    decide +kernel
  exact critical_head_list_of_floor hFast

theorem secondNearHeadBlock122OK :
    secondNearHeadBlock122.all (criticalHeadCheck 57541523968855453 25364273089539473407) = true := by
  have hFast : secondNearHeadBlock122.all (floorHeadCheck 57541523968855453 25364273089539473407) = true := by
    decide +kernel
  exact critical_head_list_of_floor hFast

theorem secondNearHeadBlock123OK :
    secondNearHeadBlock123.all (criticalHeadCheck 57541523968855453 25364273089539473407) = true := by
  have hFast : secondNearHeadBlock123.all (floorHeadCheck 57541523968855453 25364273089539473407) = true := by
    decide +kernel
  exact critical_head_list_of_floor hFast

theorem secondNearHeadBlock124S0 :
    (((criticalFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 314422407899058274303 574669824898593973831 (nearPrefixProducts 57541523968855453 25364273089539473407 [222800780807521697791,314422407899058274303,574669824898593973831])).drop 0).take 2).all (fun s => criticalAtFourth 57541523968855453 25364273089539473407 222800780807521697791 314422407899058274303 574669824898593973831 s (extendProducts (nearPrefixProducts 57541523968855453 25364273089539473407 [222800780807521697791,314422407899058274303,574669824898593973831]) s)) = true := by
  have hFast : (((criticalFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 314422407899058274303 574669824898593973831 (nearPrefixProducts 57541523968855453 25364273089539473407 [222800780807521697791,314422407899058274303,574669824898593973831])).drop 0).take 2).all (fun s => floorAtFourth 57541523968855453 25364273089539473407 222800780807521697791 314422407899058274303 574669824898593973831 s (extendProducts (nearPrefixProducts 57541523968855453 25364273089539473407 [222800780807521697791,314422407899058274303,574669824898593973831]) s)) = true := by
    decide +kernel
  exact critical_fourth_list_of_floor hFast


end OMA.Erdos1052Z11NearExactTwelveEighthCritical
