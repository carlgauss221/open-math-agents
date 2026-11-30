import Erdos1052Z11NearModuloFirstNearCheck294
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

theorem squareFirstNearHeads262Row9Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (421232720687428272127,842465452428012702013,935394667426513682431) = true := by
  decide +kernel

theorem squareFirstNearHeads262Row10Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (421232720687428272127,842465452428012702013,942757631008264484863) = true := by
  decide +kernel

theorem squareFirstNearHeads262Row11Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (421232720687428272127,842465452428012702013,1197513616878056488663) = true := by
  decide +kernel

theorem squareFirstNearHeads262Row12Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (421232720687428272127,842465452428012702013,1371287748987116736511) = true := by
  decide +kernel

theorem squareFirstNearHeads262Row13Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (421232720687428272127,921302829984080986111,935394667426513682431) = true := by
  decide +kernel

theorem squareFirstNearHeads262Row14Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (421232720687428272127,921302829984080986111,942757631008264484863) = true := by
  decide +kernel

theorem squareFirstNearHeads262Row15Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (421232720687428272127,921302829984080986111,1371287748987116736511) = true := by
  decide +kernel

theorem squareFirstNearHeads262Row16Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (421232720687428272127,935394667426513682431,942757631008264484863) = true := by
  decide +kernel

theorem squareFirstNearHeads262Row17Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (421232720687428272127,935394667426513682431,1197513616878056488663) = true := by
  decide +kernel

theorem squareFirstNearHeads262Row18Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (421232720687428272127,935394667426513682431,1371287748987116736511) = true := by
  decide +kernel

theorem squareFirstNearHeads262Row19Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (421232720687428272127,942757631008264484863,1197513616878056488663) = true := by
  decide +kernel

theorem squareFirstNearHeads262Row20Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (421232720687428272127,942757631008264484863,1371287748987116736511) = true := by
  decide +kernel

theorem squareFirstNearHeads262Row21Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (421232720687428272127,1197513616878056488663,1371287748987116736511) = true := by
  decide +kernel

theorem squareFirstNearHeads262Row22Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (487300670404803166207,498650091216252698623,527497616439822516223) = true := by
  decide +kernel

theorem squareFirstNearHeads262Row23Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (487300670404803166207,498650091216252698623,574669824898593973831) = true := by
  decide +kernel

theorem squareFirstNearHeads262Checked :
    squareFirstNearHeads262.all (thresholdHeadCheck 57541523965341613 25364273089539473407) = true := by
  simp only [squareFirstNearHeads262, List.all_cons, List.all_nil, squareFirstNearHeads262Row0Complete, squareFirstNearHeads262Row1Complete, squareFirstNearHeads262Row2Complete, squareFirstNearHeads262Row3Complete, squareFirstNearHeads262Row4Complete, squareFirstNearHeads262Row5Complete, squareFirstNearHeads262Row6Complete, squareFirstNearHeads262Row7Complete, squareFirstNearHeads262Row8Complete, squareFirstNearHeads262Row9Complete, squareFirstNearHeads262Row10Complete, squareFirstNearHeads262Row11Complete, squareFirstNearHeads262Row12Complete, squareFirstNearHeads262Row13Complete, squareFirstNearHeads262Row14Complete, squareFirstNearHeads262Row15Complete, squareFirstNearHeads262Row16Complete, squareFirstNearHeads262Row17Complete, squareFirstNearHeads262Row18Complete, squareFirstNearHeads262Row19Complete, squareFirstNearHeads262Row20Complete, squareFirstNearHeads262Row21Complete, squareFirstNearHeads262Row22Complete, squareFirstNearHeads262Row23Complete, Bool.and_self]

theorem squareFirstNearHeads263Row0Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (487300670404803166207,498650091216252698623,648147725985517666303) = true := by
  decide +kernel

theorem squareFirstNearHeads263Row1Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (487300670404803166207,498650091216252698623,935394667426513682431) = true := by
  decide +kernel

theorem squareFirstNearHeads263Row2Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (487300670404803166207,498650091216252698623,942757631008264484863) = true := by
  decide +kernel

theorem squareFirstNearHeads263Row3Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (487300670404803166207,498650091216252698623,1371287748987116736511) = true := by
  decide +kernel

theorem squareFirstNearHeads263Row4Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (487300670404803166207,498650091216252698623,1534538522631621049663) = true := by
  decide +kernel

theorem squareFirstNearHeads263Row5Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (487300670404803166207,498650091216252698623,1545350439897193424527) = true := by
  decide +kernel

theorem squareFirstNearHeads263Row6Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (487300670404803166207,527497616439822516223,574669824898593973831) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearSquareNumerics
