import Erdos1052Z11NearModuloFirstNearCheck159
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

theorem squareFirstNearHeads136Row1Fourth1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 648147725985517666303 1371287748987116736511 (nearPrefixProducts 57541523965341613 25364273089539473407 [177917354031751407391,648147725985517666303,1371287748987116736511])).drop 3).take 8).all (thresholdHeadFourthCheck 57541523965341613 25364273089539473407 (177917354031751407391,648147725985517666303,1371287748987116736511)) = true := by
  decide +kernel

theorem squareFirstNearHeads136Row1Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (177917354031751407391,648147725985517666303,1371287748987116736511) = true := by
  unfold thresholdHeadCheck
  change ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 648147725985517666303 1371287748987116736511 (nearPrefixProducts 57541523965341613 25364273089539473407 [177917354031751407391,648147725985517666303,1371287748987116736511])).drop 0).all (thresholdHeadFourthCheck 57541523965341613 25364273089539473407 (177917354031751407391,648147725985517666303,1371287748987116736511)) = true
  refine all_of_parent_slice squareFirstNearHeads136Row1Fourth0 ?_
  change ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 648147725985517666303 1371287748987116736511 (nearPrefixProducts 57541523965341613 25364273089539473407 [177917354031751407391,648147725985517666303,1371287748987116736511])).drop 3).all (thresholdHeadFourthCheck 57541523965341613 25364273089539473407 (177917354031751407391,648147725985517666303,1371287748987116736511)) = true
  refine all_of_parent_slice squareFirstNearHeads136Row1Fourth1 ?_
  change ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 648147725985517666303 1371287748987116736511 (nearPrefixProducts 57541523965341613 25364273089539473407 [177917354031751407391,648147725985517666303,1371287748987116736511])).drop 11).all (thresholdHeadFourthCheck 57541523965341613 25364273089539473407 (177917354031751407391,648147725985517666303,1371287748987116736511)) = true
  decide +kernel

theorem squareFirstNearHeads136Checked :
    squareFirstNearHeads136.all (thresholdHeadCheck 57541523965341613 25364273089539473407) = true := by
  simp only [squareFirstNearHeads136, List.all_cons, List.all_nil, squareFirstNearHeads136Row0Complete, squareFirstNearHeads136Row1Complete, Bool.and_self]

theorem squareFirstNearHeads137Row0Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (177917354031751407391,648147725985517666303,1534538522631621049663) = true := by
  decide +kernel

theorem squareFirstNearHeads137Row1Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (177917354031751407391,648147725985517666303,1545350439897193424527) = true := by
  decide +kernel

theorem squareFirstNearHeads137Row2Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (177917354031751407391,648147725985517666303,1684930904856882839551) = true := by
  decide +kernel

theorem squareFirstNearHeads137Row3Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (177917354031751407391,648147725985517666303,1729323243444820508671) = true := by
  decide +kernel

theorem squareFirstNearHeads137Row4Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (177917354031751407391,648147725985517666303,1994594657339799240703) = true := by
  decide +kernel

theorem squareFirstNearHeads137Row5Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (177917354031751407391,648147725985517666303,2190080839788595206463) = true := by
  decide +kernel

theorem squareFirstNearHeads137Row6Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (177917354031751407391,648147725985517666303,2450808588881491496767) = true := by
  decide +kernel

theorem squareFirstNearHeads137Row7Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (177917354031751407391,648147725985517666303,2721148123422585257983) = true := by
  decide +kernel

theorem squareFirstNearHeads137Row8Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (177917354031751407391,648147725985517666303,3011361496229313396223) = true := by
  decide +kernel

theorem squareFirstNearHeads137Checked :
    squareFirstNearHeads137.all (thresholdHeadCheck 57541523965341613 25364273089539473407) = true := by
  simp only [squareFirstNearHeads137, List.all_cons, List.all_nil, squareFirstNearHeads137Row0Complete, squareFirstNearHeads137Row1Complete, squareFirstNearHeads137Row2Complete, squareFirstNearHeads137Row3Complete, squareFirstNearHeads137Row4Complete, squareFirstNearHeads137Row5Complete, squareFirstNearHeads137Row6Complete, squareFirstNearHeads137Row7Complete, squareFirstNearHeads137Row8Complete, Bool.and_self]


end OMA.Erdos1052Z11NearSquareNumerics
