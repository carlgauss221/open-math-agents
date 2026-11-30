import Erdos1052Z11NearMixedSecondNearCheck118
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

theorem modularSecondNearHeads151Row1Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (383634630657928331263,527497616439822516223,648147725985517666303) = true := by
  decide +kernel

theorem modularSecondNearHeads151Row2Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (383634630657928331263,527497616439822516223,891203123142730227457) = true := by
  decide +kernel

theorem modularSecondNearHeads151Row3Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (383634630657928331263,527497616439822516223,921302829984080986111) = true := by
  decide +kernel

theorem modularSecondNearHeads151Row4Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (383634630657928331263,527497616439822516223,935394667426513682431) = true := by
  decide +kernel

theorem modularSecondNearHeads151Row5Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (383634630657928331263,527497616439822516223,942757631008264484863) = true := by
  decide +kernel

theorem modularSecondNearHeads151Row6Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (383634630657928331263,527497616439822516223,1197513616878056488663) = true := by
  decide +kernel

theorem modularSecondNearHeads151Row7Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (383634630657928331263,527497616439822516223,1534538522631621049663) = true := by
  decide +kernel

theorem modularSecondNearHeads151Row8Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (383634630657928331263,527497616439822516223,1545350439897193424527) = true := by
  decide +kernel

theorem modularSecondNearHeads151Row9Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (383634630657928331263,527497616439822516223,1684930904856882839551) = true := by
  decide +kernel

theorem modularSecondNearHeads151Row10Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (383634630657928331263,527497616439822516223,1729323243444820508671) = true := by
  decide +kernel

theorem modularSecondNearHeads151Row11Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (383634630657928331263,574669824898593973831,648147725985517666303) = true := by
  decide +kernel

theorem modularSecondNearHeads151Checked :
    squareSecondNearHeads151.all (thresholdHeadCheck 57541523968855453 25364273089539473407) = true := by
  simp only [squareSecondNearHeads151, List.all_cons, List.all_nil, modularSecondNearHeads151Row0Complete, modularSecondNearHeads151Row1Complete, modularSecondNearHeads151Row2Complete, modularSecondNearHeads151Row3Complete, modularSecondNearHeads151Row4Complete, modularSecondNearHeads151Row5Complete, modularSecondNearHeads151Row6Complete, modularSecondNearHeads151Row7Complete, modularSecondNearHeads151Row8Complete, modularSecondNearHeads151Row9Complete, modularSecondNearHeads151Row10Complete, modularSecondNearHeads151Row11Complete, Bool.and_self]

theorem modularSecondNearHeads152Row0Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (383634630657928331263,574669824898593973831,921302829984080986111) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearSquareNumerics
