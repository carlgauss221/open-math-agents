import Erdos1052Z11NearEightLargeFirstNearCheck085Part00
import Erdos1052Z11NearEightLargeFirstNearCheck085Part01
import Erdos1052Z11NearEightLargeFirstNearCheck085Part02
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

theorem nearEightLargeFirstNearBlock137Head0SplitS3 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 648147725985517666303 1534538522631621049663 ([177917354031751407391,648147725985517666303,1534538522631621049663].foldl extendProducts nearFifthBaseFirstNear)).drop 3).take 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 648147725985517666303 1534538522631621049663 ([177917354031751407391,648147725985517666303,1534538522631621049663].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock137Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 648147725985517666303 1534538522631621049663 ([177917354031751407391,648147725985517666303,1534538522631621049663].foldl extendProducts nearFifthBaseFirstNear)).drop 10).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 648147725985517666303 1534538522631621049663 ([177917354031751407391,648147725985517666303,1534538522631621049663].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock137Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (177917354031751407391, 648147725985517666303, 1534538522631621049663) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock137Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock137Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock137Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 7) nearEightLargeFirstNearBlock137Head0SplitS3
    (nearEightLargeFirstNearBlock137Head0SplitTail))))

theorem nearEightLargeFirstNearBlock137Head0 :
    ((squareFirstNearHeads137.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads137.drop 0).take 1 = [(177917354031751407391, 648147725985517666303, 1534538522631621049663)])
    nearEightLargeFirstNearBlock137Head0Split

theorem nearEightLargeFirstNearBlock137Head1SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 648147725985517666303 1545350439897193424527 ([177917354031751407391,648147725985517666303,1545350439897193424527].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 648147725985517666303 1545350439897193424527 ([177917354031751407391,648147725985517666303,1545350439897193424527].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock137Head1SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 648147725985517666303 1545350439897193424527 ([177917354031751407391,648147725985517666303,1545350439897193424527].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 648147725985517666303 1545350439897193424527 ([177917354031751407391,648147725985517666303,1545350439897193424527].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock137Head1SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 648147725985517666303 1545350439897193424527 ([177917354031751407391,648147725985517666303,1545350439897193424527].foldl extendProducts nearFifthBaseFirstNear)).drop 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 648147725985517666303 1545350439897193424527 ([177917354031751407391,648147725985517666303,1545350439897193424527].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock137Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (177917354031751407391, 648147725985517666303, 1545350439897193424527) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock137Head1SplitS0
    (all_of_parent_slice (i := 1) (k := 7) nearEightLargeFirstNearBlock137Head1SplitS1
    (nearEightLargeFirstNearBlock137Head1SplitTail))

theorem nearEightLargeFirstNearBlock137Head1 :
    ((squareFirstNearHeads137.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads137.drop 1).take 1 = [(177917354031751407391, 648147725985517666303, 1545350439897193424527)])
    nearEightLargeFirstNearBlock137Head1Split

theorem nearEightLargeFirstNearBlock137Head2SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 648147725985517666303 1684930904856882839551 ([177917354031751407391,648147725985517666303,1684930904856882839551].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 648147725985517666303 1684930904856882839551 ([177917354031751407391,648147725985517666303,1684930904856882839551].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock137Head2SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 648147725985517666303 1684930904856882839551 ([177917354031751407391,648147725985517666303,1684930904856882839551].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 648147725985517666303 1684930904856882839551 ([177917354031751407391,648147725985517666303,1684930904856882839551].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock137Head2SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 648147725985517666303 1684930904856882839551 ([177917354031751407391,648147725985517666303,1684930904856882839551].foldl extendProducts nearFifthBaseFirstNear)).drop 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 648147725985517666303 1684930904856882839551 ([177917354031751407391,648147725985517666303,1684930904856882839551].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock137Head2Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (177917354031751407391, 648147725985517666303, 1684930904856882839551) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock137Head2SplitS0
    (all_of_parent_slice (i := 1) (k := 7) nearEightLargeFirstNearBlock137Head2SplitS1
    (nearEightLargeFirstNearBlock137Head2SplitTail))

theorem nearEightLargeFirstNearBlock137Head2 :
    ((squareFirstNearHeads137.drop 2).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads137.drop 2).take 1 = [(177917354031751407391, 648147725985517666303, 1684930904856882839551)])
    nearEightLargeFirstNearBlock137Head2Split

end OMA.Erdos1052Z11NearEightLargePrefixTraversal
