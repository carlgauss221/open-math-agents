import Erdos1052Z11NearMixedSecondNearCheck006
import Erdos1052Z11NearModuloTraversal
import Erdos1052Z11NearSquareSecondNearHeads

namespace OMA.Erdos1052Z11NearSquareNumerics

open OMA.Erdos1052Z11NearSquareEarlyTraversal (squareHeads squareFourthChoices squareFifthChoices)
open OMA.Erdos1052Z11NearModuloTraversal
  (thresholdProfileCheck thresholdHeadCheck thresholdHeadFourthCheck thresholdAtFifth thresholdAtFourth)
open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)
open OMA.Erdos1052Z11NearExactTwelveBeforeEighth (all_of_parent_slice)

set_option maxRecDepth 45000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem modularSecondNearHeads36Row1Fourth1 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 314422407899058274303 2721148123422585257983 (nearPrefixProducts 57541523968855453 25364273089539473407 [177917354031751407391,314422407899058274303,2721148123422585257983])).drop 3).take 7).all (thresholdHeadFourthCheck 57541523968855453 25364273089539473407 (177917354031751407391,314422407899058274303,2721148123422585257983)) = true := by
  decide +kernel

theorem modularSecondNearHeads36Row1Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (177917354031751407391,314422407899058274303,2721148123422585257983) = true := by
  unfold thresholdHeadCheck
  change ((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 314422407899058274303 2721148123422585257983 (nearPrefixProducts 57541523968855453 25364273089539473407 [177917354031751407391,314422407899058274303,2721148123422585257983])).drop 0).all (thresholdHeadFourthCheck 57541523968855453 25364273089539473407 (177917354031751407391,314422407899058274303,2721148123422585257983)) = true
  refine all_of_parent_slice modularSecondNearHeads36Row1Fourth0 ?_
  change ((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 314422407899058274303 2721148123422585257983 (nearPrefixProducts 57541523968855453 25364273089539473407 [177917354031751407391,314422407899058274303,2721148123422585257983])).drop 3).all (thresholdHeadFourthCheck 57541523968855453 25364273089539473407 (177917354031751407391,314422407899058274303,2721148123422585257983)) = true
  refine all_of_parent_slice modularSecondNearHeads36Row1Fourth1 ?_
  change ((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 314422407899058274303 2721148123422585257983 (nearPrefixProducts 57541523968855453 25364273089539473407 [177917354031751407391,314422407899058274303,2721148123422585257983])).drop 10).all (thresholdHeadFourthCheck 57541523968855453 25364273089539473407 (177917354031751407391,314422407899058274303,2721148123422585257983)) = true
  decide +kernel

theorem modularSecondNearHeads36Checked :
    squareSecondNearHeads36.all (thresholdHeadCheck 57541523968855453 25364273089539473407) = true := by
  simp only [squareSecondNearHeads36, List.all_cons, List.all_nil, modularSecondNearHeads36Row0Complete, modularSecondNearHeads36Row1Complete, Bool.and_self]

theorem modularSecondNearHeads37Row0Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (177917354031751407391,314422407899058274303,3011361496229313396223) = true := by
  decide +kernel

theorem modularSecondNearHeads37Row1Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (177917354031751407391,314422407899058274303,4380161736887551497871) = true := by
  decide +kernel

theorem modularSecondNearHeads37Row2Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (177917354031751407391,314422407899058274303,4633559988187553595391) = true := by
  decide +kernel

theorem modularSecondNearHeads37Row3Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (177917354031751407391,314422407899058274303,6586324892829310687651) = true := by
  decide +kernel

theorem modularSecondNearHeads37Row4Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (177917354031751407391,314422407899058274303,8439961874473915773151) = true := by
  decide +kernel

theorem modularSecondNearHeads37Row5Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (177917354031751407391,314422407899058274303,9803234355530954362111) = true := by
  decide +kernel

theorem modularSecondNearHeads37Row6Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (177917354031751407391,314422407899058274303,10884592478940280645777) = true := by
  decide +kernel

theorem modularSecondNearHeads37Row7Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (177917354031751407391,314422407899058274303,10953302443211727306751) = true := by
  decide +kernel

theorem modularSecondNearHeads37Row8Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (177917354031751407391,314422407899058274303,10970302006087645134847) = true := by
  decide +kernel

theorem modularSecondNearHeads37Checked :
    squareSecondNearHeads37.all (thresholdHeadCheck 57541523968855453 25364273089539473407) = true := by
  simp only [squareSecondNearHeads37, List.all_cons, List.all_nil, modularSecondNearHeads37Row0Complete, modularSecondNearHeads37Row1Complete, modularSecondNearHeads37Row2Complete, modularSecondNearHeads37Row3Complete, modularSecondNearHeads37Row4Complete, modularSecondNearHeads37Row5Complete, modularSecondNearHeads37Row6Complete, modularSecondNearHeads37Row7Complete, modularSecondNearHeads37Row8Complete, Bool.and_self]


end OMA.Erdos1052Z11NearSquareNumerics
