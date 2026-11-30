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

theorem squareFirstNearHeads205Row0Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (222800780807521697791,842465452428012702013,935394667426513682431) = true := by
  decide +kernel

theorem squareFirstNearHeads205Row1Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (222800780807521697791,842465452428012702013,942757631008264484863) = true := by
  decide +kernel

theorem squareFirstNearHeads205Row2Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (222800780807521697791,842465452428012702013,1197513616878056488663) = true := by
  decide +kernel

theorem squareFirstNearHeads205Row3Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (222800780807521697791,842465452428012702013,1371287748987116736511) = true := by
  decide +kernel

theorem squareFirstNearHeads205Row4Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (222800780807521697791,842465452428012702013,1534538522631621049663) = true := by
  decide +kernel

theorem squareFirstNearHeads205Row5Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (222800780807521697791,842465452428012702013,1545350439897193424527) = true := by
  decide +kernel

theorem squareFirstNearHeads205Row6Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (222800780807521697791,842465452428012702013,1684930904856882839551) = true := by
  decide +kernel

theorem squareFirstNearHeads205Row7Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (222800780807521697791,842465452428012702013,1729323243444820508671) = true := by
  decide +kernel

theorem squareFirstNearHeads205Row8Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (222800780807521697791,842465452428012702013,1994594657339799240703) = true := by
  decide +kernel

theorem squareFirstNearHeads205Row9Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (222800780807521697791,842465452428012702013,2190080839788595206463) = true := by
  decide +kernel

theorem squareFirstNearHeads205Row10Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (222800780807521697791,921302829984080986111,935394667426513682431) = true := by
  decide +kernel

theorem squareFirstNearHeads205Row11Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (222800780807521697791,921302829984080986111,942757631008264484863) = true := by
  decide +kernel

theorem squareFirstNearHeads205Row12Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (222800780807521697791,921302829984080986111,1371287748987116736511) = true := by
  decide +kernel

theorem squareFirstNearHeads205Row13Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (222800780807521697791,921302829984080986111,1534538522631621049663) = true := by
  decide +kernel

theorem squareFirstNearHeads205Row14Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (222800780807521697791,921302829984080986111,1545350439897193424527) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearSquareNumerics
