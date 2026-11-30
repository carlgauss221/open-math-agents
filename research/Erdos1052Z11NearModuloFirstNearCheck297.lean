import Erdos1052Z11NearModuloFirstNearCheck296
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

theorem squareFirstNearHeads264Row9Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (498650091216252698623,527497616439822516223,921302829984080986111) = true := by
  decide +kernel

theorem squareFirstNearHeads264Row10Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (498650091216252698623,527497616439822516223,935394667426513682431) = true := by
  decide +kernel

theorem squareFirstNearHeads264Row11Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (498650091216252698623,527497616439822516223,942757631008264484863) = true := by
  decide +kernel

theorem squareFirstNearHeads264Row12Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (498650091216252698623,527497616439822516223,1197513616878056488663) = true := by
  decide +kernel

theorem squareFirstNearHeads264Row13Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (498650091216252698623,527497616439822516223,1534538522631621049663) = true := by
  decide +kernel

theorem squareFirstNearHeads264Row14Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (498650091216252698623,527497616439822516223,1545350439897193424527) = true := by
  decide +kernel

theorem squareFirstNearHeads264Row15Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (498650091216252698623,574669824898593973831,648147725985517666303) = true := by
  decide +kernel

theorem squareFirstNearHeads264Row16Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (498650091216252698623,574669824898593973831,921302829984080986111) = true := by
  decide +kernel

theorem squareFirstNearHeads264Row17Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (498650091216252698623,574669824898593973831,942757631008264484863) = true := by
  decide +kernel

theorem squareFirstNearHeads264Row18Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (498650091216252698623,574669824898593973831,1197513616878056488663) = true := by
  decide +kernel

theorem squareFirstNearHeads264Row19Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (498650091216252698623,574669824898593973831,1371287748987116736511) = true := by
  decide +kernel

theorem squareFirstNearHeads264Row20Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (498650091216252698623,574669824898593973831,1534538522631621049663) = true := by
  decide +kernel

theorem squareFirstNearHeads264Row21Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (498650091216252698623,574669824898593973831,1545350439897193424527) = true := by
  decide +kernel

theorem squareFirstNearHeads264Row22Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (498650091216252698623,574669824898593973831,1149339649797187947661) = true := by
  decide +kernel

theorem squareFirstNearHeads264Row23Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (498650091216252698623,648147725985517666303,921302829984080986111) = true := by
  decide +kernel

theorem squareFirstNearHeads264Checked :
    squareFirstNearHeads264.all (thresholdHeadCheck 57541523965341613 25364273089539473407) = true := by
  simp only [squareFirstNearHeads264, List.all_cons, List.all_nil, squareFirstNearHeads264Row0Complete, squareFirstNearHeads264Row1Complete, squareFirstNearHeads264Row2Complete, squareFirstNearHeads264Row3Complete, squareFirstNearHeads264Row4Complete, squareFirstNearHeads264Row5Complete, squareFirstNearHeads264Row6Complete, squareFirstNearHeads264Row7Complete, squareFirstNearHeads264Row8Complete, squareFirstNearHeads264Row9Complete, squareFirstNearHeads264Row10Complete, squareFirstNearHeads264Row11Complete, squareFirstNearHeads264Row12Complete, squareFirstNearHeads264Row13Complete, squareFirstNearHeads264Row14Complete, squareFirstNearHeads264Row15Complete, squareFirstNearHeads264Row16Complete, squareFirstNearHeads264Row17Complete, squareFirstNearHeads264Row18Complete, squareFirstNearHeads264Row19Complete, squareFirstNearHeads264Row20Complete, squareFirstNearHeads264Row21Complete, squareFirstNearHeads264Row22Complete, squareFirstNearHeads264Row23Complete, Bool.and_self]

theorem squareFirstNearHeads265Row0Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (498650091216252698623,648147725985517666303,935394667426513682431) = true := by
  decide +kernel

theorem squareFirstNearHeads265Row1Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (498650091216252698623,648147725985517666303,942757631008264484863) = true := by
  decide +kernel

theorem squareFirstNearHeads265Row2Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (498650091216252698623,648147725985517666303,1197513616878056488663) = true := by
  decide +kernel

theorem squareFirstNearHeads265Row3Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (498650091216252698623,648147725985517666303,1371287748987116736511) = true := by
  decide +kernel

theorem squareFirstNearHeads265Row4Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (498650091216252698623,921302829984080986111,935394667426513682431) = true := by
  decide +kernel

theorem squareFirstNearHeads265Row5Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (498650091216252698623,921302829984080986111,942757631008264484863) = true := by
  decide +kernel

theorem squareFirstNearHeads265Row6Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (498650091216252698623,921302829984080986111,1371287748987116736511) = true := by
  decide +kernel

theorem squareFirstNearHeads265Row7Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (498650091216252698623,935394667426513682431,942757631008264484863) = true := by
  decide +kernel

theorem squareFirstNearHeads265Row8Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (498650091216252698623,935394667426513682431,1197513616878056488663) = true := by
  decide +kernel

theorem squareFirstNearHeads265Row9Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (498650091216252698623,935394667426513682431,1371287748987116736511) = true := by
  decide +kernel

theorem squareFirstNearHeads265Row10Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (498650091216252698623,942757631008264484863,1197513616878056488663) = true := by
  decide +kernel

theorem squareFirstNearHeads265Row11Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (498650091216252698623,942757631008264484863,1371287748987116736511) = true := by
  decide +kernel

theorem squareFirstNearHeads265Row12Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (527497616439822516223,574669824898593973831,648147725985517666303) = true := by
  decide +kernel

theorem squareFirstNearHeads265Row13Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (527497616439822516223,574669824898593973831,842465452428012702013) = true := by
  decide +kernel

theorem squareFirstNearHeads265Row14Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (527497616439822516223,574669824898593973831,921302829984080986111) = true := by
  decide +kernel

theorem squareFirstNearHeads265Row15Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (527497616439822516223,574669824898593973831,942757631008264484863) = true := by
  decide +kernel

theorem squareFirstNearHeads265Row16Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (527497616439822516223,574669824898593973831,1197513616878056488663) = true := by
  decide +kernel

theorem squareFirstNearHeads265Row17Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (527497616439822516223,574669824898593973831,1534538522631621049663) = true := by
  decide +kernel

theorem squareFirstNearHeads265Row18Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (527497616439822516223,574669824898593973831,1545350439897193424527) = true := by
  decide +kernel

theorem squareFirstNearHeads265Row19Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (527497616439822516223,574669824898593973831,1149339649797187947661) = true := by
  decide +kernel

theorem squareFirstNearHeads265Row20Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (527497616439822516223,648147725985517666303,842465452428012702013) = true := by
  decide +kernel

theorem squareFirstNearHeads265Row21Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (527497616439822516223,648147725985517666303,921302829984080986111) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearSquareNumerics
