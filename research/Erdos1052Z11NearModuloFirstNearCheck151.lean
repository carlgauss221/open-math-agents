import Erdos1052Z11NearModuloFirstNearCheck150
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

theorem squareFirstNearHeads129Row1Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (177917354031751407391,574669824898593973831,1197513616878056488663) = true := by
  decide +kernel

theorem squareFirstNearHeads129Checked :
    squareFirstNearHeads129.all (thresholdHeadCheck 57541523965341613 25364273089539473407) = true := by
  simp only [squareFirstNearHeads129, List.all_cons, List.all_nil, squareFirstNearHeads129Row0Complete, squareFirstNearHeads129Row1Complete, Bool.and_self]

theorem squareFirstNearHeads130Row0Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (177917354031751407391,574669824898593973831,1371287748987116736511) = true := by
  decide +kernel

theorem squareFirstNearHeads130Row1Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (177917354031751407391,574669824898593973831,1534538522631621049663) = true := by
  decide +kernel

theorem squareFirstNearHeads130Row2Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (177917354031751407391,574669824898593973831,1545350439897193424527) = true := by
  decide +kernel

theorem squareFirstNearHeads130Row3Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (177917354031751407391,574669824898593973831,1684930904856882839551) = true := by
  decide +kernel

theorem squareFirstNearHeads130Row4Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (177917354031751407391,574669824898593973831,1729323243444820508671) = true := by
  decide +kernel

theorem squareFirstNearHeads130Row5Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (177917354031751407391,574669824898593973831,1994594657339799240703) = true := by
  decide +kernel

theorem squareFirstNearHeads130Row6Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (177917354031751407391,574669824898593973831,2190080839788595206463) = true := by
  decide +kernel

theorem squareFirstNearHeads130Row7Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (177917354031751407391,574669824898593973831,2450808588881491496767) = true := by
  decide +kernel

theorem squareFirstNearHeads130Checked :
    squareFirstNearHeads130.all (thresholdHeadCheck 57541523965341613 25364273089539473407) = true := by
  simp only [squareFirstNearHeads130, List.all_cons, List.all_nil, squareFirstNearHeads130Row0Complete, squareFirstNearHeads130Row1Complete, squareFirstNearHeads130Row2Complete, squareFirstNearHeads130Row3Complete, squareFirstNearHeads130Row4Complete, squareFirstNearHeads130Row5Complete, squareFirstNearHeads130Row6Complete, squareFirstNearHeads130Row7Complete, Bool.and_self]


end OMA.Erdos1052Z11NearSquareNumerics
