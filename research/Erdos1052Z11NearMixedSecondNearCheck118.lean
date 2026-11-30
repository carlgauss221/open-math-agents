import Erdos1052Z11NearMixedSecondNearCheck117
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

theorem modularSecondNearHeads150Row1Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (383634630657928331263,487300670404803166207,574669824898593973831) = true := by
  decide +kernel

theorem modularSecondNearHeads150Row2Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (383634630657928331263,487300670404803166207,648147725985517666303) = true := by
  decide +kernel

theorem modularSecondNearHeads150Row3Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (383634630657928331263,487300670404803166207,891203123142730227457) = true := by
  decide +kernel

theorem modularSecondNearHeads150Row4Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (383634630657928331263,487300670404803166207,935394667426513682431) = true := by
  decide +kernel

theorem modularSecondNearHeads150Row5Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (383634630657928331263,487300670404803166207,942757631008264484863) = true := by
  decide +kernel

theorem modularSecondNearHeads150Row6Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (383634630657928331263,487300670404803166207,1371287748987116736511) = true := by
  decide +kernel

theorem modularSecondNearHeads150Row7Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (383634630657928331263,487300670404803166207,1534538522631621049663) = true := by
  decide +kernel

theorem modularSecondNearHeads150Row8Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (383634630657928331263,487300670404803166207,1545350439897193424527) = true := by
  decide +kernel

theorem modularSecondNearHeads150Row9Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (383634630657928331263,487300670404803166207,1684930904856882839551) = true := by
  decide +kernel

theorem modularSecondNearHeads150Row10Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (383634630657928331263,487300670404803166207,1729323243444820508671) = true := by
  decide +kernel

theorem modularSecondNearHeads150Checked :
    squareSecondNearHeads150.all (thresholdHeadCheck 57541523968855453 25364273089539473407) = true := by
  simp only [squareSecondNearHeads150, List.all_cons, List.all_nil, modularSecondNearHeads150Row0Complete, modularSecondNearHeads150Row1Complete, modularSecondNearHeads150Row2Complete, modularSecondNearHeads150Row3Complete, modularSecondNearHeads150Row4Complete, modularSecondNearHeads150Row5Complete, modularSecondNearHeads150Row6Complete, modularSecondNearHeads150Row7Complete, modularSecondNearHeads150Row8Complete, modularSecondNearHeads150Row9Complete, modularSecondNearHeads150Row10Complete, Bool.and_self]

theorem modularSecondNearHeads151Row0Complete :
    thresholdHeadCheck 57541523968855453 25364273089539473407 (383634630657928331263,527497616439822516223,574669824898593973831) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearSquareNumerics
