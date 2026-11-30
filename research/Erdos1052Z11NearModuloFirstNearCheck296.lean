import Erdos1052Z11NearModuloFirstNearCheck295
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

theorem squareFirstNearHeads263Row7Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (487300670404803166207,527497616439822516223,648147725985517666303) = true := by
  decide +kernel

theorem squareFirstNearHeads263Row8Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (487300670404803166207,527497616439822516223,842465452428012702013) = true := by
  decide +kernel

theorem squareFirstNearHeads263Row9Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (487300670404803166207,527497616439822516223,935394667426513682431) = true := by
  decide +kernel

theorem squareFirstNearHeads263Row10Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (487300670404803166207,527497616439822516223,942757631008264484863) = true := by
  decide +kernel

theorem squareFirstNearHeads263Row11Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (487300670404803166207,527497616439822516223,1534538522631621049663) = true := by
  decide +kernel

theorem squareFirstNearHeads263Row12Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (487300670404803166207,527497616439822516223,1545350439897193424527) = true := by
  decide +kernel

theorem squareFirstNearHeads263Row13Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (487300670404803166207,574669824898593973831,648147725985517666303) = true := by
  decide +kernel

theorem squareFirstNearHeads263Row14Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (487300670404803166207,574669824898593973831,842465452428012702013) = true := by
  decide +kernel

theorem squareFirstNearHeads263Row15Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (487300670404803166207,574669824898593973831,942757631008264484863) = true := by
  decide +kernel

theorem squareFirstNearHeads263Row16Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (487300670404803166207,574669824898593973831,1371287748987116736511) = true := by
  decide +kernel

theorem squareFirstNearHeads263Row17Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (487300670404803166207,574669824898593973831,1534538522631621049663) = true := by
  decide +kernel

theorem squareFirstNearHeads263Row18Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (487300670404803166207,574669824898593973831,1545350439897193424527) = true := by
  decide +kernel

theorem squareFirstNearHeads263Row19Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (487300670404803166207,574669824898593973831,1149339649797187947661) = true := by
  decide +kernel

theorem squareFirstNearHeads263Row20Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (487300670404803166207,648147725985517666303,842465452428012702013) = true := by
  decide +kernel

theorem squareFirstNearHeads263Row21Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (487300670404803166207,648147725985517666303,935394667426513682431) = true := by
  decide +kernel

theorem squareFirstNearHeads263Row22Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (487300670404803166207,648147725985517666303,942757631008264484863) = true := by
  decide +kernel

theorem squareFirstNearHeads263Row23Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (487300670404803166207,648147725985517666303,1371287748987116736511) = true := by
  decide +kernel

theorem squareFirstNearHeads263Checked :
    squareFirstNearHeads263.all (thresholdHeadCheck 57541523965341613 25364273089539473407) = true := by
  simp only [squareFirstNearHeads263, List.all_cons, List.all_nil, squareFirstNearHeads263Row0Complete, squareFirstNearHeads263Row1Complete, squareFirstNearHeads263Row2Complete, squareFirstNearHeads263Row3Complete, squareFirstNearHeads263Row4Complete, squareFirstNearHeads263Row5Complete, squareFirstNearHeads263Row6Complete, squareFirstNearHeads263Row7Complete, squareFirstNearHeads263Row8Complete, squareFirstNearHeads263Row9Complete, squareFirstNearHeads263Row10Complete, squareFirstNearHeads263Row11Complete, squareFirstNearHeads263Row12Complete, squareFirstNearHeads263Row13Complete, squareFirstNearHeads263Row14Complete, squareFirstNearHeads263Row15Complete, squareFirstNearHeads263Row16Complete, squareFirstNearHeads263Row17Complete, squareFirstNearHeads263Row18Complete, squareFirstNearHeads263Row19Complete, squareFirstNearHeads263Row20Complete, squareFirstNearHeads263Row21Complete, squareFirstNearHeads263Row22Complete, squareFirstNearHeads263Row23Complete, Bool.and_self]

theorem squareFirstNearHeads264Row0Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (487300670404803166207,648147725985517666303,1534538522631621049663) = true := by
  decide +kernel

theorem squareFirstNearHeads264Row1Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (487300670404803166207,842465452428012702013,935394667426513682431) = true := by
  decide +kernel

theorem squareFirstNearHeads264Row2Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (487300670404803166207,842465452428012702013,942757631008264484863) = true := by
  decide +kernel

theorem squareFirstNearHeads264Row3Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (487300670404803166207,842465452428012702013,1371287748987116736511) = true := by
  decide +kernel

theorem squareFirstNearHeads264Row4Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (487300670404803166207,935394667426513682431,942757631008264484863) = true := by
  decide +kernel

theorem squareFirstNearHeads264Row5Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (487300670404803166207,935394667426513682431,1371287748987116736511) = true := by
  decide +kernel

theorem squareFirstNearHeads264Row6Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (487300670404803166207,942757631008264484863,1371287748987116736511) = true := by
  decide +kernel

theorem squareFirstNearHeads264Row7Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (498650091216252698623,527497616439822516223,574669824898593973831) = true := by
  decide +kernel

theorem squareFirstNearHeads264Row8Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (498650091216252698623,527497616439822516223,648147725985517666303) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearSquareNumerics
