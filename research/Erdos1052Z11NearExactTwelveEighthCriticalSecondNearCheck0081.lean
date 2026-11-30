import Erdos1052Z11NearExactTwelveEighthCriticalFloorCheck
import Erdos1052Z11NearExactTwelveEighthCriticalSecondNearHeadData

namespace OMA.Erdos1052Z11NearExactTwelveEighthCritical
open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)
open OMA.Erdos1052Z11NearExactTwelveBeforeEighth (all_of_parent_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem secondNearHeadBlock226OK :
    secondNearHeadBlock226.all (criticalHeadCheck 57541523968855453 25364273089539473407) = true := by
  have hFast : secondNearHeadBlock226.all (floorHeadCheck 57541523968855453 25364273089539473407) = true := by
    decide +kernel
  exact critical_head_list_of_floor hFast

theorem secondNearHeadBlock227OK :
    secondNearHeadBlock227.all (criticalHeadCheck 57541523968855453 25364273089539473407) = true := by
  have hFast : secondNearHeadBlock227.all (floorHeadCheck 57541523968855453 25364273089539473407) = true := by
    decide +kernel
  exact critical_head_list_of_floor hFast

theorem secondNearHeadBlock228OK :
    secondNearHeadBlock228.all (criticalHeadCheck 57541523968855453 25364273089539473407) = true := by
  have hFast : secondNearHeadBlock228.all (floorHeadCheck 57541523968855453 25364273089539473407) = true := by
    decide +kernel
  exact critical_head_list_of_floor hFast

theorem secondNearHeadBlock229OK :
    secondNearHeadBlock229.all (criticalHeadCheck 57541523968855453 25364273089539473407) = true := by
  have hFast : secondNearHeadBlock229.all (floorHeadCheck 57541523968855453 25364273089539473407) = true := by
    decide +kernel
  exact critical_head_list_of_floor hFast

theorem secondNearHeadBlock230S0 :
    (((criticalFourthChoices 57541523968855453 25364273089539473407 383634630657928331263 421232720687428272127 487300670404803166207 (nearPrefixProducts 57541523968855453 25364273089539473407 [383634630657928331263,421232720687428272127,487300670404803166207])).drop 0).take 3).all (fun s => criticalAtFourth 57541523968855453 25364273089539473407 383634630657928331263 421232720687428272127 487300670404803166207 s (extendProducts (nearPrefixProducts 57541523968855453 25364273089539473407 [383634630657928331263,421232720687428272127,487300670404803166207]) s)) = true := by
  have hFast : (((criticalFourthChoices 57541523968855453 25364273089539473407 383634630657928331263 421232720687428272127 487300670404803166207 (nearPrefixProducts 57541523968855453 25364273089539473407 [383634630657928331263,421232720687428272127,487300670404803166207])).drop 0).take 3).all (fun s => floorAtFourth 57541523968855453 25364273089539473407 383634630657928331263 421232720687428272127 487300670404803166207 s (extendProducts (nearPrefixProducts 57541523968855453 25364273089539473407 [383634630657928331263,421232720687428272127,487300670404803166207]) s)) = true := by
    decide +kernel
  exact critical_fourth_list_of_floor hFast


end OMA.Erdos1052Z11NearExactTwelveEighthCritical
