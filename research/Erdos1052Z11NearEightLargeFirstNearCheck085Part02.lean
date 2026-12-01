import Erdos1052Z11NearEightLargeFirstNearCheck085Part00
import Erdos1052Z11NearEightLargeFirstNearCheck085Part01
import Erdos1052Z11NearEightLargeFirstNearCheck084
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearFifthDenominatorBaseProducts
import Erdos1052Z11NearSquareFirstNearHeads

namespace OMA.Erdos1052Z11NearEightLargePrefixTraversal

open OMA.Erdos1052Z11NearSquareNumerics
open OMA.Erdos1052Z11NearSquareEarlyTraversal
  (squareFourthChoices squareFifthChoices squareSixthChoices)
open OMA.Erdos1052Z11NearFifthDenominatorTraversal
open OMA.Erdos1052Z11NearEightLargeWindows (nearEightLargeMayFillGap)
open OMA.Erdos1052Z11NearEightLargeLateTraversal (nearEightLargeAtSixth)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)
open OMA.Erdos1052Z11NearExactTwelveBeforeEighth (all_of_parent_slice)
open OMA.Erdos1052Z11NearExactTwelveEighthCritical (verified_singleton_slice)

set_option maxRecDepth 45000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem nearEightLargeFirstNearBlock136Head1SplitS4 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 648147725985517666303 1371287748987116736511 ([177917354031751407391,648147725985517666303,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear)).drop 4).take 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 648147725985517666303 1371287748987116736511 ([177917354031751407391,648147725985517666303,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock136Head1SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 648147725985517666303 1371287748987116736511 ([177917354031751407391,648147725985517666303,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear)).drop 11).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 648147725985517666303 1371287748987116736511 ([177917354031751407391,648147725985517666303,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock136Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (177917354031751407391, 648147725985517666303, 1371287748987116736511) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock136Head1SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock136Head1SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock136Head1SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock136Head1SplitS3
    (all_of_parent_slice (i := 4) (k := 7) nearEightLargeFirstNearBlock136Head1SplitS4
    (nearEightLargeFirstNearBlock136Head1SplitTail)))))

theorem nearEightLargeFirstNearBlock136Head1 :
    ((squareFirstNearHeads136.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads136.drop 1).take 1 = [(177917354031751407391, 648147725985517666303, 1371287748987116736511)])
    nearEightLargeFirstNearBlock136Head1Split

theorem nearEightLargeFirstNearBlock136Tail :
    (squareFirstNearHeads136.drop 2).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock136 :
    squareFirstNearHeads136.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock136Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock136Head1
    (nearEightLargeFirstNearBlock136Tail))

theorem nearEightLargeFirstNearBlock137Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 648147725985517666303 1534538522631621049663 1545350439897193424527 (extendProducts ([177917354031751407391,648147725985517666303,1534538522631621049663].foldl extendProducts nearFifthBaseFirstNear) 1545350439897193424527)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 648147725985517666303 1534538522631621049663 1545350439897193424527 (extendProducts ([177917354031751407391,648147725985517666303,1534538522631621049663].foldl extendProducts nearFifthBaseFirstNear) 1545350439897193424527)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock137Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 648147725985517666303 1534538522631621049663 1545350439897193424527 (extendProducts ([177917354031751407391,648147725985517666303,1534538522631621049663].foldl extendProducts nearFifthBaseFirstNear) 1545350439897193424527)).drop 3).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 648147725985517666303 1534538522631621049663 1545350439897193424527 (extendProducts ([177917354031751407391,648147725985517666303,1534538522631621049663].foldl extendProducts nearFifthBaseFirstNear) 1545350439897193424527)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock137Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 648147725985517666303 1534538522631621049663 1545350439897193424527 (extendProducts ([177917354031751407391,648147725985517666303,1534538522631621049663].foldl extendProducts nearFifthBaseFirstNear) 1545350439897193424527)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 648147725985517666303 1534538522631621049663 1545350439897193424527 (extendProducts ([177917354031751407391,648147725985517666303,1534538522631621049663].foldl extendProducts nearFifthBaseFirstNear) 1545350439897193424527)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock137Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 648147725985517666303 1534538522631621049663 1545350439897193424527 (extendProducts ([177917354031751407391,648147725985517666303,1534538522631621049663].foldl extendProducts nearFifthBaseFirstNear) 1545350439897193424527) = true := by
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeFirstNearBlock137Head0SplitS0SplitT0
    (all_of_parent_slice (i := 3) (k := 6) nearEightLargeFirstNearBlock137Head0SplitS0SplitT1
    (nearEightLargeFirstNearBlock137Head0SplitS0SplitTail))

theorem nearEightLargeFirstNearBlock137Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 648147725985517666303 1534538522631621049663 ([177917354031751407391,648147725985517666303,1534538522631621049663].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 648147725985517666303 1534538522631621049663 ([177917354031751407391,648147725985517666303,1534538522631621049663].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 648147725985517666303 1534538522631621049663 ([177917354031751407391,648147725985517666303,1534538522631621049663].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1 = [1545350439897193424527])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock137Head0SplitS0Split)

theorem nearEightLargeFirstNearBlock137Head0SplitS1SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 648147725985517666303 1534538522631621049663 1684930904856882839551 (extendProducts ([177917354031751407391,648147725985517666303,1534538522631621049663].foldl extendProducts nearFifthBaseFirstNear) 1684930904856882839551)).drop 0).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 648147725985517666303 1534538522631621049663 1684930904856882839551 (extendProducts ([177917354031751407391,648147725985517666303,1534538522631621049663].foldl extendProducts nearFifthBaseFirstNear) 1684930904856882839551)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock137Head0SplitS1SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 648147725985517666303 1534538522631621049663 1684930904856882839551 (extendProducts ([177917354031751407391,648147725985517666303,1534538522631621049663].foldl extendProducts nearFifthBaseFirstNear) 1684930904856882839551)).drop 4).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 648147725985517666303 1534538522631621049663 1684930904856882839551 (extendProducts ([177917354031751407391,648147725985517666303,1534538522631621049663].foldl extendProducts nearFifthBaseFirstNear) 1684930904856882839551)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock137Head0SplitS1SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 648147725985517666303 1534538522631621049663 1684930904856882839551 (extendProducts ([177917354031751407391,648147725985517666303,1534538522631621049663].foldl extendProducts nearFifthBaseFirstNear) 1684930904856882839551)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 648147725985517666303 1534538522631621049663 1684930904856882839551 (extendProducts ([177917354031751407391,648147725985517666303,1534538522631621049663].foldl extendProducts nearFifthBaseFirstNear) 1684930904856882839551)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock137Head0SplitS1Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 648147725985517666303 1534538522631621049663 1684930904856882839551 (extendProducts ([177917354031751407391,648147725985517666303,1534538522631621049663].foldl extendProducts nearFifthBaseFirstNear) 1684930904856882839551) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeFirstNearBlock137Head0SplitS1SplitT0
    (all_of_parent_slice (i := 4) (k := 5) nearEightLargeFirstNearBlock137Head0SplitS1SplitT1
    (nearEightLargeFirstNearBlock137Head0SplitS1SplitTail))

theorem nearEightLargeFirstNearBlock137Head0SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 648147725985517666303 1534538522631621049663 ([177917354031751407391,648147725985517666303,1534538522631621049663].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 648147725985517666303 1534538522631621049663 ([177917354031751407391,648147725985517666303,1534538522631621049663].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 648147725985517666303 1534538522631621049663 ([177917354031751407391,648147725985517666303,1534538522631621049663].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 1 = [1684930904856882839551])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock137Head0SplitS1Split)

theorem nearEightLargeFirstNearBlock137Head0SplitS2 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 648147725985517666303 1534538522631621049663 ([177917354031751407391,648147725985517666303,1534538522631621049663].foldl extendProducts nearFifthBaseFirstNear)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 648147725985517666303 1534538522631621049663 ([177917354031751407391,648147725985517666303,1534538522631621049663].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
