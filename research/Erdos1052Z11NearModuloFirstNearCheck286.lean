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

theorem squareFirstNearHeads254Row0Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (383634630657928331263,498650091216252698623,648147725985517666303) = true := by
  decide +kernel

theorem squareFirstNearHeads254Row1Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (383634630657928331263,498650091216252698623,921302829984080986111) = true := by
  decide +kernel

theorem squareFirstNearHeads254Row2Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (383634630657928331263,498650091216252698623,935394667426513682431) = true := by
  decide +kernel

theorem squareFirstNearHeads254Row3Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (383634630657928331263,498650091216252698623,942757631008264484863) = true := by
  decide +kernel

theorem squareFirstNearHeads254Row4Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (383634630657928331263,498650091216252698623,1197513616878056488663) = true := by
  decide +kernel

theorem squareFirstNearHeads254Row5Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (383634630657928331263,498650091216252698623,1371287748987116736511) = true := by
  decide +kernel

theorem squareFirstNearHeads254Row6Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (383634630657928331263,498650091216252698623,1534538522631621049663) = true := by
  decide +kernel

theorem squareFirstNearHeads254Row7Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (383634630657928331263,498650091216252698623,1545350439897193424527) = true := by
  decide +kernel

theorem squareFirstNearHeads254Row8Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (383634630657928331263,498650091216252698623,1684930904856882839551) = true := by
  decide +kernel

theorem squareFirstNearHeads254Row9Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (383634630657928331263,498650091216252698623,1729323243444820508671) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearSquareNumerics
