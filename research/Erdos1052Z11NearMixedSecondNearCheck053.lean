import Erdos1052Z11NearMixedSecondNearCheck052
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

theorem modularSecondNearHeads83Row4Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (177917354031751407391,921302829984080986111,1545350439897193424527) = true := by
  decide +kernel

theorem modularSecondNearHeads83Row5Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (177917354031751407391,921302829984080986111,1684930904856882839551) = true := by
  decide +kernel

theorem modularSecondNearHeads83Row6Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (177917354031751407391,921302829984080986111,1729323243444820508671) = true := by
  decide +kernel

theorem modularSecondNearHeads83Row7Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (177917354031751407391,921302829984080986111,1994594657339799240703) = true := by
  decide +kernel

theorem modularSecondNearHeads83Row8Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (177917354031751407391,921302829984080986111,2190080839788595206463) = true := by
  decide +kernel

theorem modularSecondNearHeads83Row9Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (177917354031751407391,921302829984080986111,2721148123422585257983) = true := by
  decide +kernel

theorem modularSecondNearHeads83Row10Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (177917354031751407391,921302829984080986111,3011361496229313396223) = true := by
  decide +kernel

theorem modularSecondNearHeads83Checked :
    squareSecondNearHeads83.all (thresholdHeadCheck 57541523968855453 25364273089539473407) = true := by
  simp only [squareSecondNearHeads83, List.all_cons, List.all_nil, modularSecondNearHeads83Row0Complete, modularSecondNearHeads83Row1Complete, modularSecondNearHeads83Row2Complete, modularSecondNearHeads83Row3Complete, modularSecondNearHeads83Row4Complete, modularSecondNearHeads83Row5Complete, modularSecondNearHeads83Row6Complete, modularSecondNearHeads83Row7Complete, modularSecondNearHeads83Row8Complete, modularSecondNearHeads83Row9Complete, modularSecondNearHeads83Row10Complete, Bool.and_self]

theorem modularSecondNearHeads84Row0Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (177917354031751407391,935394667426513682431,942757631008264484863) = true := by
  decide +kernel

theorem modularSecondNearHeads84Row1Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (177917354031751407391,935394667426513682431,1197513616878056488663) = true := by
  decide +kernel

theorem modularSecondNearHeads84Row2Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (177917354031751407391,935394667426513682431,1371287748987116736511) = true := by
  decide +kernel

theorem modularSecondNearHeads84Row3Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (177917354031751407391,935394667426513682431,1534538522631621049663) = true := by
  decide +kernel

theorem modularSecondNearHeads84Row4Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (177917354031751407391,935394667426513682431,1545350439897193424527) = true := by
  decide +kernel

theorem modularSecondNearHeads84Row5Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (177917354031751407391,935394667426513682431,1684930904856882839551) = true := by
  decide +kernel

theorem modularSecondNearHeads84Row6Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (177917354031751407391,935394667426513682431,1729323243444820508671) = true := by
  decide +kernel

theorem modularSecondNearHeads84Row7Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (177917354031751407391,935394667426513682431,1994594657339799240703) = true := by
  decide +kernel

theorem modularSecondNearHeads84Row8Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (177917354031751407391,935394667426513682431,2190080839788595206463) = true := by
  decide +kernel

theorem modularSecondNearHeads84Row9Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (177917354031751407391,935394667426513682431,3011361496229313396223) = true := by
  decide +kernel

theorem modularSecondNearHeads84Row10Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (177917354031751407391,942757631008264484863,1197513616878056488663) = true := by
  decide +kernel

theorem modularSecondNearHeads84Row11Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (177917354031751407391,942757631008264484863,1371287748987116736511) = true := by
  decide +kernel

theorem modularSecondNearHeads84Row12Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (177917354031751407391,942757631008264484863,1534538522631621049663) = true := by
  decide +kernel

theorem modularSecondNearHeads84Row13Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (177917354031751407391,942757631008264484863,1545350439897193424527) = true := by
  decide +kernel

theorem modularSecondNearHeads84Row14Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (177917354031751407391,942757631008264484863,1684930904856882839551) = true := by
  decide +kernel

theorem modularSecondNearHeads84Row15Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (177917354031751407391,942757631008264484863,1729323243444820508671) = true := by
  decide +kernel

theorem modularSecondNearHeads84Row16Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (177917354031751407391,942757631008264484863,2190080839788595206463) = true := by
  decide +kernel

theorem modularSecondNearHeads84Row17Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (177917354031751407391,942757631008264484863,2721148123422585257983) = true := by
  decide +kernel

theorem modularSecondNearHeads84Row18Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (177917354031751407391,942757631008264484863,3011361496229313396223) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearSquareNumerics
