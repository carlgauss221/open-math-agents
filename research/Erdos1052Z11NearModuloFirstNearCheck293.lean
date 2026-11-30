import Erdos1052Z11NearModuloFirstNearCheck292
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

theorem squareFirstNearHeads260Row3Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (421232720687428272127,498650091216252698623,935394667426513682431) = true := by
  decide +kernel

theorem squareFirstNearHeads260Row4Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (421232720687428272127,498650091216252698623,942757631008264484863) = true := by
  decide +kernel

theorem squareFirstNearHeads260Row5Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (421232720687428272127,498650091216252698623,1197513616878056488663) = true := by
  decide +kernel

theorem squareFirstNearHeads260Row6Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (421232720687428272127,498650091216252698623,1371287748987116736511) = true := by
  decide +kernel

theorem squareFirstNearHeads260Row7Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (421232720687428272127,498650091216252698623,1534538522631621049663) = true := by
  decide +kernel

theorem squareFirstNearHeads260Row8Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (421232720687428272127,498650091216252698623,1545350439897193424527) = true := by
  decide +kernel

theorem squareFirstNearHeads260Row9Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (421232720687428272127,498650091216252698623,1684930904856882839551) = true := by
  decide +kernel

theorem squareFirstNearHeads260Row10Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (421232720687428272127,498650091216252698623,1729323243444820508671) = true := by
  decide +kernel

theorem squareFirstNearHeads260Row11Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (421232720687428272127,527497616439822516223,574669824898593973831) = true := by
  decide +kernel

theorem squareFirstNearHeads260Checked :
    squareFirstNearHeads260.all (thresholdHeadCheck 57541523965341613 25364273089539473407) = true := by
  simp only [squareFirstNearHeads260, List.all_cons, List.all_nil, squareFirstNearHeads260Row0Complete, squareFirstNearHeads260Row1Complete, squareFirstNearHeads260Row2Complete, squareFirstNearHeads260Row3Complete, squareFirstNearHeads260Row4Complete, squareFirstNearHeads260Row5Complete, squareFirstNearHeads260Row6Complete, squareFirstNearHeads260Row7Complete, squareFirstNearHeads260Row8Complete, squareFirstNearHeads260Row9Complete, squareFirstNearHeads260Row10Complete, squareFirstNearHeads260Row11Complete, Bool.and_self]

theorem squareFirstNearHeads261Row0Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (421232720687428272127,527497616439822516223,648147725985517666303) = true := by
  decide +kernel

theorem squareFirstNearHeads261Row1Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (421232720687428272127,527497616439822516223,842465452428012702013) = true := by
  decide +kernel

theorem squareFirstNearHeads261Row2Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (421232720687428272127,527497616439822516223,921302829984080986111) = true := by
  decide +kernel

theorem squareFirstNearHeads261Row3Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (421232720687428272127,527497616439822516223,935394667426513682431) = true := by
  decide +kernel

theorem squareFirstNearHeads261Row4Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (421232720687428272127,527497616439822516223,942757631008264484863) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearSquareNumerics
