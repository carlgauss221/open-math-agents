import Erdos1052Z11NearEightLargeFirstNearCheck078Part00
import Erdos1052Z11NearEightLargeFirstNearCheck077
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

theorem nearEightLargeFirstNearBlock124Head1SplitS3 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 527497616439822516223 1534538522631621049663 ([177917354031751407391,527497616439822516223,1534538522631621049663].foldl extendProducts nearFifthBaseFirstNear)).drop 3).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 527497616439822516223 1534538522631621049663 ([177917354031751407391,527497616439822516223,1534538522631621049663].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock124Head1SplitS4 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 527497616439822516223 1534538522631621049663 ([177917354031751407391,527497616439822516223,1534538522631621049663].foldl extendProducts nearFifthBaseFirstNear)).drop 4).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 527497616439822516223 1534538522631621049663 ([177917354031751407391,527497616439822516223,1534538522631621049663].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock124Head1SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 527497616439822516223 1534538522631621049663 ([177917354031751407391,527497616439822516223,1534538522631621049663].foldl extendProducts nearFifthBaseFirstNear)).drop 10).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 527497616439822516223 1534538522631621049663 ([177917354031751407391,527497616439822516223,1534538522631621049663].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock124Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (177917354031751407391, 527497616439822516223, 1534538522631621049663) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock124Head1SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock124Head1SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock124Head1SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock124Head1SplitS3
    (all_of_parent_slice (i := 4) (k := 6) nearEightLargeFirstNearBlock124Head1SplitS4
    (nearEightLargeFirstNearBlock124Head1SplitTail)))))

theorem nearEightLargeFirstNearBlock124Head1 :
    ((squareFirstNearHeads124.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads124.drop 1).take 1 = [(177917354031751407391, 527497616439822516223, 1534538522631621049663)])
    nearEightLargeFirstNearBlock124Head1Split

theorem nearEightLargeFirstNearBlock124Tail :
    (squareFirstNearHeads124.drop 2).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock124 :
    squareFirstNearHeads124.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock124Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock124Head1
    (nearEightLargeFirstNearBlock124Tail))

theorem nearEightLargeFirstNearBlock125Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 527497616439822516223 1545350439897193424527 1684930904856882839551 (extendProducts ([177917354031751407391,527497616439822516223,1545350439897193424527].foldl extendProducts nearFifthBaseFirstNear) 1684930904856882839551)).drop 0).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 527497616439822516223 1545350439897193424527 1684930904856882839551 (extendProducts ([177917354031751407391,527497616439822516223,1545350439897193424527].foldl extendProducts nearFifthBaseFirstNear) 1684930904856882839551)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock125Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 527497616439822516223 1545350439897193424527 1684930904856882839551 (extendProducts ([177917354031751407391,527497616439822516223,1545350439897193424527].foldl extendProducts nearFifthBaseFirstNear) 1684930904856882839551)).drop 4).take 7).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 527497616439822516223 1545350439897193424527 1684930904856882839551 (extendProducts ([177917354031751407391,527497616439822516223,1545350439897193424527].foldl extendProducts nearFifthBaseFirstNear) 1684930904856882839551)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock125Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 527497616439822516223 1545350439897193424527 1684930904856882839551 (extendProducts ([177917354031751407391,527497616439822516223,1545350439897193424527].foldl extendProducts nearFifthBaseFirstNear) 1684930904856882839551)).drop 11).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 527497616439822516223 1545350439897193424527 1684930904856882839551 (extendProducts ([177917354031751407391,527497616439822516223,1545350439897193424527].foldl extendProducts nearFifthBaseFirstNear) 1684930904856882839551)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock125Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 527497616439822516223 1545350439897193424527 1684930904856882839551 (extendProducts ([177917354031751407391,527497616439822516223,1545350439897193424527].foldl extendProducts nearFifthBaseFirstNear) 1684930904856882839551) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeFirstNearBlock125Head0SplitS0SplitT0
    (all_of_parent_slice (i := 4) (k := 7) nearEightLargeFirstNearBlock125Head0SplitS0SplitT1
    (nearEightLargeFirstNearBlock125Head0SplitS0SplitTail))

theorem nearEightLargeFirstNearBlock125Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 527497616439822516223 1545350439897193424527 ([177917354031751407391,527497616439822516223,1545350439897193424527].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 527497616439822516223 1545350439897193424527 ([177917354031751407391,527497616439822516223,1545350439897193424527].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 527497616439822516223 1545350439897193424527 ([177917354031751407391,527497616439822516223,1545350439897193424527].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1 = [1684930904856882839551])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock125Head0SplitS0Split)

theorem nearEightLargeFirstNearBlock125Head0SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 527497616439822516223 1545350439897193424527 ([177917354031751407391,527497616439822516223,1545350439897193424527].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 527497616439822516223 1545350439897193424527 ([177917354031751407391,527497616439822516223,1545350439897193424527].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
