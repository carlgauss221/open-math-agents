import Erdos1052Z11NearMixedSecondNearCheck050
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

theorem modularSecondNearHeads81Row3Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (177917354031751407391,648147725985517666303,1545350439897193424527) = true := by
  decide +kernel

theorem modularSecondNearHeads81Row4Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (177917354031751407391,648147725985517666303,1684930904856882839551) = true := by
  decide +kernel

theorem modularSecondNearHeads81Row5Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (177917354031751407391,648147725985517666303,1729323243444820508671) = true := by
  decide +kernel

theorem modularSecondNearHeads81Row6Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (177917354031751407391,648147725985517666303,1994594657339799240703) = true := by
  decide +kernel

theorem modularSecondNearHeads81Row7Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (177917354031751407391,648147725985517666303,2190080839788595206463) = true := by
  decide +kernel

theorem modularSecondNearHeads81Row8Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (177917354031751407391,648147725985517666303,2721148123422585257983) = true := by
  decide +kernel

theorem modularSecondNearHeads81Row9Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (177917354031751407391,648147725985517666303,3011361496229313396223) = true := by
  decide +kernel

theorem modularSecondNearHeads81Checked :
    squareSecondNearHeads81.all (thresholdHeadCheck 57541523968855453 25364273089539473407) = true := by
  simp only [squareSecondNearHeads81, List.all_cons, List.all_nil, modularSecondNearHeads81Row0Complete, modularSecondNearHeads81Row1Complete, modularSecondNearHeads81Row2Complete, modularSecondNearHeads81Row3Complete, modularSecondNearHeads81Row4Complete, modularSecondNearHeads81Row5Complete, modularSecondNearHeads81Row6Complete, modularSecondNearHeads81Row7Complete, modularSecondNearHeads81Row8Complete, modularSecondNearHeads81Row9Complete, Bool.and_self]

theorem modularSecondNearHeads82Row0Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (177917354031751407391,891203123142730227457,921302829984080986111) = true := by
  decide +kernel

theorem modularSecondNearHeads82Row1Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (177917354031751407391,891203123142730227457,935394667426513682431) = true := by
  decide +kernel

theorem modularSecondNearHeads82Row2Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (177917354031751407391,891203123142730227457,942757631008264484863) = true := by
  decide +kernel

theorem modularSecondNearHeads82Row3Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (177917354031751407391,891203123142730227457,1197513616878056488663) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearSquareNumerics
