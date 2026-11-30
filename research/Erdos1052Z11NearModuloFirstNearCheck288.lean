import Erdos1052Z11NearModuloFirstNearCheck287
import Erdos1052Z11NearModuloTraversal
import Erdos1052Z11NearSquareFirstNearHeads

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

theorem squareFirstNearHeads255Row1Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (383634630657928331263,527497616439822516223,842465452428012702013) = true := by
  decide +kernel

theorem squareFirstNearHeads255Row2Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (383634630657928331263,527497616439822516223,921302829984080986111) = true := by
  decide +kernel

theorem squareFirstNearHeads255Row3Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (383634630657928331263,527497616439822516223,935394667426513682431) = true := by
  decide +kernel

theorem squareFirstNearHeads255Row4Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (383634630657928331263,527497616439822516223,942757631008264484863) = true := by
  decide +kernel

theorem squareFirstNearHeads255Row5Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (383634630657928331263,527497616439822516223,1197513616878056488663) = true := by
  decide +kernel

theorem squareFirstNearHeads255Row6Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (383634630657928331263,527497616439822516223,1534538522631621049663) = true := by
  decide +kernel

theorem squareFirstNearHeads255Row7Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (383634630657928331263,527497616439822516223,1545350439897193424527) = true := by
  decide +kernel

theorem squareFirstNearHeads255Row8Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (383634630657928331263,527497616439822516223,1684930904856882839551) = true := by
  decide +kernel

theorem squareFirstNearHeads255Row9Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (383634630657928331263,527497616439822516223,1729323243444820508671) = true := by
  decide +kernel

theorem squareFirstNearHeads255Checked :
    squareFirstNearHeads255.all (thresholdHeadCheck 57541523965341613 25364273089539473407) = true := by
  simp only [squareFirstNearHeads255, List.all_cons, List.all_nil, squareFirstNearHeads255Row0Complete, squareFirstNearHeads255Row1Complete, squareFirstNearHeads255Row2Complete, squareFirstNearHeads255Row3Complete, squareFirstNearHeads255Row4Complete, squareFirstNearHeads255Row5Complete, squareFirstNearHeads255Row6Complete, squareFirstNearHeads255Row7Complete, squareFirstNearHeads255Row8Complete, squareFirstNearHeads255Row9Complete, Bool.and_self]

theorem squareFirstNearHeads256Row0Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (383634630657928331263,574669824898593973831,648147725985517666303) = true := by
  decide +kernel

theorem squareFirstNearHeads256Row1Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (383634630657928331263,574669824898593973831,842465452428012702013) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearSquareNumerics
