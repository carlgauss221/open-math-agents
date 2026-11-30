import Erdos1052Z11NearMixedSecondNearCheck053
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

theorem modularSecondNearHeads84Row19Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (177917354031751407391,1197513616878056488663,1371287748987116736511) = true := by
  decide +kernel

theorem modularSecondNearHeads84Row20Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (177917354031751407391,1197513616878056488663,1534538522631621049663) = true := by
  decide +kernel

theorem modularSecondNearHeads84Row21Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (177917354031751407391,1197513616878056488663,1545350439897193424527) = true := by
  decide +kernel

theorem modularSecondNearHeads84Row22Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (177917354031751407391,1197513616878056488663,1684930904856882839551) = true := by
  decide +kernel

theorem modularSecondNearHeads84Row23Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (177917354031751407391,1197513616878056488663,1729323243444820508671) = true := by
  decide +kernel

theorem modularSecondNearHeads84Checked :
    squareSecondNearHeads84.all (thresholdHeadCheck 57541523968855453 25364273089539473407) = true := by
  simp only [squareSecondNearHeads84, List.all_cons, List.all_nil, modularSecondNearHeads84Row0Complete, modularSecondNearHeads84Row1Complete, modularSecondNearHeads84Row2Complete, modularSecondNearHeads84Row3Complete, modularSecondNearHeads84Row4Complete, modularSecondNearHeads84Row5Complete, modularSecondNearHeads84Row6Complete, modularSecondNearHeads84Row7Complete, modularSecondNearHeads84Row8Complete, modularSecondNearHeads84Row9Complete, modularSecondNearHeads84Row10Complete, modularSecondNearHeads84Row11Complete, modularSecondNearHeads84Row12Complete, modularSecondNearHeads84Row13Complete, modularSecondNearHeads84Row14Complete, modularSecondNearHeads84Row15Complete, modularSecondNearHeads84Row16Complete, modularSecondNearHeads84Row17Complete, modularSecondNearHeads84Row18Complete, modularSecondNearHeads84Row19Complete, modularSecondNearHeads84Row20Complete, modularSecondNearHeads84Row21Complete, modularSecondNearHeads84Row22Complete, modularSecondNearHeads84Row23Complete, Bool.and_self]

theorem modularSecondNearHeads85Checked :
    squareSecondNearHeads85.all (thresholdHeadCheck 57541523968855453 25364273089539473407) = true := by
  decide +kernel

theorem modularSecondNearHeads86Checked :
    squareSecondNearHeads86.all (thresholdHeadCheck 57541523968855453 25364273089539473407) = true := by
  decide +kernel

theorem modularSecondNearHeads87Row0Fourth0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 314422407899058274303 574669824898593973831 (nearPrefixProducts 57541523968855453 25364273089539473407 [222800780807521697791,314422407899058274303,574669824898593973831])).drop 0).take 2).all (thresholdHeadFourthCheck 57541523968855453 25364273089539473407 (222800780807521697791,314422407899058274303,574669824898593973831)) = true := by
  decide +kernel

theorem modularSecondNearHeads87Row0Fourth1 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 314422407899058274303 574669824898593973831 (nearPrefixProducts 57541523968855453 25364273089539473407 [222800780807521697791,314422407899058274303,574669824898593973831])).drop 2).take 7).all (thresholdHeadFourthCheck 57541523968855453 25364273089539473407 (222800780807521697791,314422407899058274303,574669824898593973831)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearSquareNumerics
