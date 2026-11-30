import Erdos1052Z11NearModuloFirstNearCheck165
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

theorem squareFirstNearHeads142Row9Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (177917354031751407391,942757631008264484863,1197513616878056488663) = true := by
  decide +kernel

theorem squareFirstNearHeads142Row10Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (177917354031751407391,942757631008264484863,1371287748987116736511) = true := by
  decide +kernel

theorem squareFirstNearHeads142Row11Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (177917354031751407391,942757631008264484863,1534538522631621049663) = true := by
  decide +kernel

theorem squareFirstNearHeads142Row12Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (177917354031751407391,942757631008264484863,1545350439897193424527) = true := by
  decide +kernel

theorem squareFirstNearHeads142Row13Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (177917354031751407391,942757631008264484863,1684930904856882839551) = true := by
  decide +kernel

theorem squareFirstNearHeads142Row14Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (177917354031751407391,942757631008264484863,1729323243444820508671) = true := by
  decide +kernel

theorem squareFirstNearHeads142Row15Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (177917354031751407391,942757631008264484863,2190080839788595206463) = true := by
  decide +kernel

theorem squareFirstNearHeads142Row16Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (177917354031751407391,942757631008264484863,2450808588881491496767) = true := by
  decide +kernel

theorem squareFirstNearHeads142Row17Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (177917354031751407391,942757631008264484863,2721148123422585257983) = true := by
  decide +kernel

theorem squareFirstNearHeads142Row18Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (177917354031751407391,942757631008264484863,3011361496229313396223) = true := by
  decide +kernel

theorem squareFirstNearHeads142Row19Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (177917354031751407391,1197513616878056488663,1371287748987116736511) = true := by
  decide +kernel

theorem squareFirstNearHeads142Row20Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (177917354031751407391,1197513616878056488663,1534538522631621049663) = true := by
  decide +kernel

theorem squareFirstNearHeads142Row21Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (177917354031751407391,1197513616878056488663,1545350439897193424527) = true := by
  decide +kernel

theorem squareFirstNearHeads142Row22Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (177917354031751407391,1197513616878056488663,1684930904856882839551) = true := by
  decide +kernel

theorem squareFirstNearHeads142Row23Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (177917354031751407391,1197513616878056488663,1729323243444820508671) = true := by
  decide +kernel

theorem squareFirstNearHeads142Checked :
    squareFirstNearHeads142.all (thresholdHeadCheck 57541523965341613 25364273089539473407) = true := by
  simp only [squareFirstNearHeads142, List.all_cons, List.all_nil, squareFirstNearHeads142Row0Complete, squareFirstNearHeads142Row1Complete, squareFirstNearHeads142Row2Complete, squareFirstNearHeads142Row3Complete, squareFirstNearHeads142Row4Complete, squareFirstNearHeads142Row5Complete, squareFirstNearHeads142Row6Complete, squareFirstNearHeads142Row7Complete, squareFirstNearHeads142Row8Complete, squareFirstNearHeads142Row9Complete, squareFirstNearHeads142Row10Complete, squareFirstNearHeads142Row11Complete, squareFirstNearHeads142Row12Complete, squareFirstNearHeads142Row13Complete, squareFirstNearHeads142Row14Complete, squareFirstNearHeads142Row15Complete, squareFirstNearHeads142Row16Complete, squareFirstNearHeads142Row17Complete, squareFirstNearHeads142Row18Complete, squareFirstNearHeads142Row19Complete, squareFirstNearHeads142Row20Complete, squareFirstNearHeads142Row21Complete, squareFirstNearHeads142Row22Complete, squareFirstNearHeads142Row23Complete, Bool.and_self]


end OMA.Erdos1052Z11NearSquareNumerics
