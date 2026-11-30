import Erdos1052Z11NearModuloFirstNearCheck293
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

theorem squareFirstNearHeads261Row5Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (421232720687428272127,527497616439822516223,1197513616878056488663) = true := by
  decide +kernel

theorem squareFirstNearHeads261Row6Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (421232720687428272127,527497616439822516223,1534538522631621049663) = true := by
  decide +kernel

theorem squareFirstNearHeads261Row7Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (421232720687428272127,527497616439822516223,1545350439897193424527) = true := by
  decide +kernel

theorem squareFirstNearHeads261Row8Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (421232720687428272127,527497616439822516223,1684930904856882839551) = true := by
  decide +kernel

theorem squareFirstNearHeads261Row9Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (421232720687428272127,527497616439822516223,1729323243444820508671) = true := by
  decide +kernel

theorem squareFirstNearHeads261Row10Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (421232720687428272127,574669824898593973831,648147725985517666303) = true := by
  decide +kernel

theorem squareFirstNearHeads261Row11Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (421232720687428272127,574669824898593973831,842465452428012702013) = true := by
  decide +kernel

theorem squareFirstNearHeads261Row12Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (421232720687428272127,574669824898593973831,921302829984080986111) = true := by
  decide +kernel

theorem squareFirstNearHeads261Row13Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (421232720687428272127,574669824898593973831,942757631008264484863) = true := by
  decide +kernel

theorem squareFirstNearHeads261Row14Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (421232720687428272127,574669824898593973831,1197513616878056488663) = true := by
  decide +kernel

theorem squareFirstNearHeads261Row15Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (421232720687428272127,574669824898593973831,1371287748987116736511) = true := by
  decide +kernel

theorem squareFirstNearHeads261Row16Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (421232720687428272127,574669824898593973831,1534538522631621049663) = true := by
  decide +kernel

theorem squareFirstNearHeads261Row17Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (421232720687428272127,574669824898593973831,1545350439897193424527) = true := by
  decide +kernel

theorem squareFirstNearHeads261Row18Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (421232720687428272127,574669824898593973831,1684930904856882839551) = true := by
  decide +kernel

theorem squareFirstNearHeads261Row19Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (421232720687428272127,574669824898593973831,1149339649797187947661) = true := by
  decide +kernel

theorem squareFirstNearHeads261Checked :
    squareFirstNearHeads261.all (thresholdHeadCheck 57541523965341613 25364273089539473407) = true := by
  simp only [squareFirstNearHeads261, List.all_cons, List.all_nil, squareFirstNearHeads261Row0Complete, squareFirstNearHeads261Row1Complete, squareFirstNearHeads261Row2Complete, squareFirstNearHeads261Row3Complete, squareFirstNearHeads261Row4Complete, squareFirstNearHeads261Row5Complete, squareFirstNearHeads261Row6Complete, squareFirstNearHeads261Row7Complete, squareFirstNearHeads261Row8Complete, squareFirstNearHeads261Row9Complete, squareFirstNearHeads261Row10Complete, squareFirstNearHeads261Row11Complete, squareFirstNearHeads261Row12Complete, squareFirstNearHeads261Row13Complete, squareFirstNearHeads261Row14Complete, squareFirstNearHeads261Row15Complete, squareFirstNearHeads261Row16Complete, squareFirstNearHeads261Row17Complete, squareFirstNearHeads261Row18Complete, squareFirstNearHeads261Row19Complete, Bool.and_self]

theorem squareFirstNearHeads262Row0Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (421232720687428272127,648147725985517666303,842465452428012702013) = true := by
  decide +kernel

theorem squareFirstNearHeads262Row1Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (421232720687428272127,648147725985517666303,921302829984080986111) = true := by
  decide +kernel

theorem squareFirstNearHeads262Row2Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (421232720687428272127,648147725985517666303,935394667426513682431) = true := by
  decide +kernel

theorem squareFirstNearHeads262Row3Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (421232720687428272127,648147725985517666303,942757631008264484863) = true := by
  decide +kernel

theorem squareFirstNearHeads262Row4Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (421232720687428272127,648147725985517666303,1197513616878056488663) = true := by
  decide +kernel

theorem squareFirstNearHeads262Row5Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (421232720687428272127,648147725985517666303,1371287748987116736511) = true := by
  decide +kernel

theorem squareFirstNearHeads262Row6Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (421232720687428272127,648147725985517666303,1534538522631621049663) = true := by
  decide +kernel

theorem squareFirstNearHeads262Row7Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (421232720687428272127,648147725985517666303,1545350439897193424527) = true := by
  decide +kernel

theorem squareFirstNearHeads262Row8Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (421232720687428272127,842465452428012702013,921302829984080986111) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearSquareNumerics
