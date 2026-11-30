import Erdos1052Z11NearModuloFirstNearCheck275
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

theorem squareFirstNearHeads243Row10Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (342821937246779184127,574669824898593973831,648147725985517666303) = true := by
  decide +kernel

theorem squareFirstNearHeads243Row11Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (342821937246779184127,574669824898593973831,842465452428012702013) = true := by
  decide +kernel

theorem squareFirstNearHeads243Row12Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (342821937246779184127,574669824898593973831,921302829984080986111) = true := by
  decide +kernel

theorem squareFirstNearHeads243Row13Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (342821937246779184127,574669824898593973831,942757631008264484863) = true := by
  decide +kernel

theorem squareFirstNearHeads243Row14Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (342821937246779184127,574669824898593973831,1197513616878056488663) = true := by
  decide +kernel

theorem squareFirstNearHeads243Row15Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (342821937246779184127,574669824898593973831,1534538522631621049663) = true := by
  decide +kernel

theorem squareFirstNearHeads243Row16Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (342821937246779184127,574669824898593973831,1545350439897193424527) = true := by
  decide +kernel

theorem squareFirstNearHeads243Row17Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (342821937246779184127,574669824898593973831,1684930904856882839551) = true := by
  decide +kernel

theorem squareFirstNearHeads243Row18Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (342821937246779184127,574669824898593973831,1729323243444820508671) = true := by
  decide +kernel

theorem squareFirstNearHeads243Checked :
    squareFirstNearHeads243.all (thresholdHeadCheck 57541523965341613 25364273089539473407) = true := by
  simp only [squareFirstNearHeads243, List.all_cons, List.all_nil, squareFirstNearHeads243Row0Complete, squareFirstNearHeads243Row1Complete, squareFirstNearHeads243Row2Complete, squareFirstNearHeads243Row3Complete, squareFirstNearHeads243Row4Complete, squareFirstNearHeads243Row5Complete, squareFirstNearHeads243Row6Complete, squareFirstNearHeads243Row7Complete, squareFirstNearHeads243Row8Complete, squareFirstNearHeads243Row9Complete, squareFirstNearHeads243Row10Complete, squareFirstNearHeads243Row11Complete, squareFirstNearHeads243Row12Complete, squareFirstNearHeads243Row13Complete, squareFirstNearHeads243Row14Complete, squareFirstNearHeads243Row15Complete, squareFirstNearHeads243Row16Complete, squareFirstNearHeads243Row17Complete, squareFirstNearHeads243Row18Complete, Bool.and_self]

theorem squareFirstNearHeads244Row0Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (342821937246779184127,574669824898593973831,1149339649797187947661) = true := by
  decide +kernel

theorem squareFirstNearHeads244Row1Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (342821937246779184127,648147725985517666303,842465452428012702013) = true := by
  decide +kernel

theorem squareFirstNearHeads244Row2Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (342821937246779184127,648147725985517666303,921302829984080986111) = true := by
  decide +kernel

theorem squareFirstNearHeads244Row3Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (342821937246779184127,648147725985517666303,935394667426513682431) = true := by
  decide +kernel

theorem squareFirstNearHeads244Row4Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (342821937246779184127,648147725985517666303,942757631008264484863) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearSquareNumerics
