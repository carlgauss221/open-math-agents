import Erdos1052Z11NearMixedSecondNearCheck051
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

theorem modularSecondNearHeads82Row4Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (177917354031751407391,891203123142730227457,1371287748987116736511) = true := by
  decide +kernel

theorem modularSecondNearHeads82Row5Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (177917354031751407391,891203123142730227457,1534538522631621049663) = true := by
  decide +kernel

theorem modularSecondNearHeads82Row6Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (177917354031751407391,891203123142730227457,1545350439897193424527) = true := by
  decide +kernel

theorem modularSecondNearHeads82Row7Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (177917354031751407391,891203123142730227457,1684930904856882839551) = true := by
  decide +kernel

theorem modularSecondNearHeads82Row8Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (177917354031751407391,891203123142730227457,1729323243444820508671) = true := by
  decide +kernel

theorem modularSecondNearHeads82Row9Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (177917354031751407391,891203123142730227457,1994594657339799240703) = true := by
  decide +kernel

theorem modularSecondNearHeads82Row10Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (177917354031751407391,891203123142730227457,2190080839788595206463) = true := by
  decide +kernel

theorem modularSecondNearHeads82Row11Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (177917354031751407391,891203123142730227457,2721148123422585257983) = true := by
  decide +kernel

theorem modularSecondNearHeads82Checked :
    squareSecondNearHeads82.all (thresholdHeadCheck 57541523968855453 25364273089539473407) = true := by
  simp only [squareSecondNearHeads82, List.all_cons, List.all_nil, modularSecondNearHeads82Row0Complete, modularSecondNearHeads82Row1Complete, modularSecondNearHeads82Row2Complete, modularSecondNearHeads82Row3Complete, modularSecondNearHeads82Row4Complete, modularSecondNearHeads82Row5Complete, modularSecondNearHeads82Row6Complete, modularSecondNearHeads82Row7Complete, modularSecondNearHeads82Row8Complete, modularSecondNearHeads82Row9Complete, modularSecondNearHeads82Row10Complete, modularSecondNearHeads82Row11Complete, Bool.and_self]

theorem modularSecondNearHeads83Row0Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (177917354031751407391,921302829984080986111,935394667426513682431) = true := by
  decide +kernel

theorem modularSecondNearHeads83Row1Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (177917354031751407391,921302829984080986111,942757631008264484863) = true := by
  decide +kernel

theorem modularSecondNearHeads83Row2Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (177917354031751407391,921302829984080986111,1371287748987116736511) = true := by
  decide +kernel

theorem modularSecondNearHeads83Row3Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (177917354031751407391,921302829984080986111,1534538522631621049663) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearSquareNumerics
