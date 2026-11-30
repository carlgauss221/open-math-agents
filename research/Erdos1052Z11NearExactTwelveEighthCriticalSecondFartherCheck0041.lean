import Erdos1052Z11NearExactTwelveEighthCriticalFloorCheck
import Erdos1052Z11NearExactTwelveEighthCriticalSecondFartherHeadData

namespace OMA.Erdos1052Z11NearExactTwelveEighthCritical
open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)
open OMA.Erdos1052Z11NearExactTwelveBeforeEighth (all_of_parent_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem secondFartherHeadBlock121OK :
    secondFartherHeadBlock121.all (criticalHeadCheck 57541523968855453 40509232342592651263) = true := by
  have hFast : secondFartherHeadBlock121.all (floorHeadCheck 57541523968855453 40509232342592651263) = true := by
    decide +kernel
  exact critical_head_list_of_floor hFast

theorem secondFartherHeadBlock122OK :
    secondFartherHeadBlock122.all (criticalHeadCheck 57541523968855453 40509232342592651263) = true := by
  have hFast : secondFartherHeadBlock122.all (floorHeadCheck 57541523968855453 40509232342592651263) = true := by
    decide +kernel
  exact critical_head_list_of_floor hFast

theorem secondFartherHeadBlock123OK :
    secondFartherHeadBlock123.all (criticalHeadCheck 57541523968855453 40509232342592651263) = true := by
  have hFast : secondFartherHeadBlock123.all (floorHeadCheck 57541523968855453 40509232342592651263) = true := by
    decide +kernel
  exact critical_head_list_of_floor hFast


end OMA.Erdos1052Z11NearExactTwelveEighthCritical
