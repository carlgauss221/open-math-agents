import Erdos1052Z11NearExactTwelveEighthCriticalFloorCheck
import Erdos1052Z11NearExactTwelveEighthCriticalSecondNearCheck0076SplitA
import Erdos1052Z11NearExactTwelveEighthCriticalSecondNearHeadData

namespace OMA.Erdos1052Z11NearExactTwelveEighthCritical
open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)
open OMA.Erdos1052Z11NearExactTwelveBeforeEighth (all_of_parent_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem secondNearHeadBlock209Complete :
    criticalHeadCheck 57541523968855453 25364273089539473407 (314422407899058274303, 487300670404803166207, 527497616439822516223) = true := by
  unfold criticalHeadCheck
  change ((criticalFourthChoices 57541523968855453 25364273089539473407 314422407899058274303 487300670404803166207 527497616439822516223 (nearPrefixProducts 57541523968855453 25364273089539473407 [314422407899058274303,487300670404803166207,527497616439822516223])).drop 0).all (fun s => criticalAtFourth 57541523968855453 25364273089539473407 314422407899058274303 487300670404803166207 527497616439822516223 s (extendProducts (nearPrefixProducts 57541523968855453 25364273089539473407 [314422407899058274303,487300670404803166207,527497616439822516223]) s)) = true
  refine all_of_parent_slice secondNearHeadBlock209S0 ?_
  change ((criticalFourthChoices 57541523968855453 25364273089539473407 314422407899058274303 487300670404803166207 527497616439822516223 (nearPrefixProducts 57541523968855453 25364273089539473407 [314422407899058274303,487300670404803166207,527497616439822516223])).drop 6).all (fun s => criticalAtFourth 57541523968855453 25364273089539473407 314422407899058274303 487300670404803166207 527497616439822516223 s (extendProducts (nearPrefixProducts 57541523968855453 25364273089539473407 [314422407899058274303,487300670404803166207,527497616439822516223]) s)) = true
  refine all_of_parent_slice secondNearHeadBlock209S1 ?_
  change ((criticalFourthChoices 57541523968855453 25364273089539473407 314422407899058274303 487300670404803166207 527497616439822516223 (nearPrefixProducts 57541523968855453 25364273089539473407 [314422407899058274303,487300670404803166207,527497616439822516223])).drop 8).all (fun s => criticalAtFourth 57541523968855453 25364273089539473407 314422407899058274303 487300670404803166207 527497616439822516223 s (extendProducts (nearPrefixProducts 57541523968855453 25364273089539473407 [314422407899058274303,487300670404803166207,527497616439822516223]) s)) = true
  decide +kernel

theorem secondNearHeadBlock209OK :
    secondNearHeadBlock209.all (criticalHeadCheck 57541523968855453 25364273089539473407) = true := by
  simp only [secondNearHeadBlock209, List.all_cons, List.all_nil, secondNearHeadBlock209Complete, Bool.and_self]

theorem secondNearHeadBlock210OK :
    secondNearHeadBlock210.all (criticalHeadCheck 57541523968855453 25364273089539473407) = true := by
  have hFast : secondNearHeadBlock210.all (floorHeadCheck 57541523968855453 25364273089539473407) = true := by
    decide +kernel
  exact critical_head_list_of_floor hFast

theorem secondNearHeadBlock211OK :
    secondNearHeadBlock211.all (criticalHeadCheck 57541523968855453 25364273089539473407) = true := by
  have hFast : secondNearHeadBlock211.all (floorHeadCheck 57541523968855453 25364273089539473407) = true := by
    decide +kernel
  exact critical_head_list_of_floor hFast

theorem secondNearHeadBlock212OK :
    secondNearHeadBlock212.all (criticalHeadCheck 57541523968855453 25364273089539473407) = true := by
  have hFast : secondNearHeadBlock212.all (floorHeadCheck 57541523968855453 25364273089539473407) = true := by
    decide +kernel
  exact critical_head_list_of_floor hFast


end OMA.Erdos1052Z11NearExactTwelveEighthCritical
