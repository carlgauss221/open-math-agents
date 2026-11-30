import Erdos1052Z11NearModuloFirstNearCheck274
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

theorem squareFirstNearHeads242Row9Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (342821937246779184127,498650091216252698623,574669824898593973831) = true := by
  decide +kernel

theorem squareFirstNearHeads242Checked :
    squareFirstNearHeads242.all (thresholdHeadCheck 57541523965341613 25364273089539473407) = true := by
  simp only [squareFirstNearHeads242, List.all_cons, List.all_nil, squareFirstNearHeads242Row0Complete, squareFirstNearHeads242Row1Complete, squareFirstNearHeads242Row2Complete, squareFirstNearHeads242Row3Complete, squareFirstNearHeads242Row4Complete, squareFirstNearHeads242Row5Complete, squareFirstNearHeads242Row6Complete, squareFirstNearHeads242Row7Complete, squareFirstNearHeads242Row8Complete, squareFirstNearHeads242Row9Complete, Bool.and_self]

theorem squareFirstNearHeads243Row0Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (342821937246779184127,498650091216252698623,648147725985517666303) = true := by
  decide +kernel

theorem squareFirstNearHeads243Row1Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (342821937246779184127,498650091216252698623,921302829984080986111) = true := by
  decide +kernel

theorem squareFirstNearHeads243Row2Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (342821937246779184127,498650091216252698623,935394667426513682431) = true := by
  decide +kernel

theorem squareFirstNearHeads243Row3Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (342821937246779184127,498650091216252698623,942757631008264484863) = true := by
  decide +kernel

theorem squareFirstNearHeads243Row4Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (342821937246779184127,498650091216252698623,1197513616878056488663) = true := by
  decide +kernel

theorem squareFirstNearHeads243Row5Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (342821937246779184127,498650091216252698623,1534538522631621049663) = true := by
  decide +kernel

theorem squareFirstNearHeads243Row6Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (342821937246779184127,498650091216252698623,1545350439897193424527) = true := by
  decide +kernel

theorem squareFirstNearHeads243Row7Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (342821937246779184127,498650091216252698623,1684930904856882839551) = true := by
  decide +kernel

theorem squareFirstNearHeads243Row8Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (342821937246779184127,498650091216252698623,1729323243444820508671) = true := by
  decide +kernel

theorem squareFirstNearHeads243Row9Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (342821937246779184127,498650091216252698623,1994594657339799240703) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearSquareNumerics
