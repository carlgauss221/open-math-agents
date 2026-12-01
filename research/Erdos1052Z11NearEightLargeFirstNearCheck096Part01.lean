import Erdos1052Z11NearEightLargeFirstNearCheck096Part00
import Erdos1052Z11NearEightLargeFirstNearCheck095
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

theorem nearEightLargeFirstNearBlock153Head0SplitS3 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 1534538522631621049663 ([222800780807521697791,314422407899058274303,1534538522631621049663].foldl extendProducts nearFifthBaseFirstNear)).drop 3).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 1534538522631621049663 ([222800780807521697791,314422407899058274303,1534538522631621049663].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock153Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 1534538522631621049663 ([222800780807521697791,314422407899058274303,1534538522631621049663].foldl extendProducts nearFifthBaseFirstNear)).drop 9).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 1534538522631621049663 ([222800780807521697791,314422407899058274303,1534538522631621049663].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock153Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (222800780807521697791, 314422407899058274303, 1534538522631621049663) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock153Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock153Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock153Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 6) nearEightLargeFirstNearBlock153Head0SplitS3
    (nearEightLargeFirstNearBlock153Head0SplitTail))))

theorem nearEightLargeFirstNearBlock153Head0 :
    ((squareFirstNearHeads153.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads153.drop 0).take 1 = [(222800780807521697791, 314422407899058274303, 1534538522631621049663)])
    nearEightLargeFirstNearBlock153Head0Split

theorem nearEightLargeFirstNearBlock153Head1SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 1684930904856882839551 1994594657339799240703 (extendProducts ([222800780807521697791,314422407899058274303,1684930904856882839551].foldl extendProducts nearFifthBaseFirstNear) 1994594657339799240703)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 1684930904856882839551 1994594657339799240703 (extendProducts ([222800780807521697791,314422407899058274303,1684930904856882839551].foldl extendProducts nearFifthBaseFirstNear) 1994594657339799240703)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock153Head1SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 1684930904856882839551 1994594657339799240703 (extendProducts ([222800780807521697791,314422407899058274303,1684930904856882839551].foldl extendProducts nearFifthBaseFirstNear) 1994594657339799240703)).drop 3).take 7).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 1684930904856882839551 1994594657339799240703 (extendProducts ([222800780807521697791,314422407899058274303,1684930904856882839551].foldl extendProducts nearFifthBaseFirstNear) 1994594657339799240703)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock153Head1SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 1684930904856882839551 1994594657339799240703 (extendProducts ([222800780807521697791,314422407899058274303,1684930904856882839551].foldl extendProducts nearFifthBaseFirstNear) 1994594657339799240703)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 1684930904856882839551 1994594657339799240703 (extendProducts ([222800780807521697791,314422407899058274303,1684930904856882839551].foldl extendProducts nearFifthBaseFirstNear) 1994594657339799240703)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock153Head1SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 1684930904856882839551 1994594657339799240703 (extendProducts ([222800780807521697791,314422407899058274303,1684930904856882839551].foldl extendProducts nearFifthBaseFirstNear) 1994594657339799240703) = true := by
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeFirstNearBlock153Head1SplitS0SplitT0
    (all_of_parent_slice (i := 3) (k := 7) nearEightLargeFirstNearBlock153Head1SplitS0SplitT1
    (nearEightLargeFirstNearBlock153Head1SplitS0SplitTail))

theorem nearEightLargeFirstNearBlock153Head1SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 1684930904856882839551 ([222800780807521697791,314422407899058274303,1684930904856882839551].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 1684930904856882839551 ([222800780807521697791,314422407899058274303,1684930904856882839551].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 1684930904856882839551 ([222800780807521697791,314422407899058274303,1684930904856882839551].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1 = [1994594657339799240703])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock153Head1SplitS0Split)

theorem nearEightLargeFirstNearBlock153Head1SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 1684930904856882839551 ([222800780807521697791,314422407899058274303,1684930904856882839551].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 1684930904856882839551 ([222800780807521697791,314422407899058274303,1684930904856882839551].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock153Head1SplitS2 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 1684930904856882839551 ([222800780807521697791,314422407899058274303,1684930904856882839551].foldl extendProducts nearFifthBaseFirstNear)).drop 2).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 1684930904856882839551 ([222800780807521697791,314422407899058274303,1684930904856882839551].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock153Head1SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 1684930904856882839551 ([222800780807521697791,314422407899058274303,1684930904856882839551].foldl extendProducts nearFifthBaseFirstNear)).drop 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 1684930904856882839551 ([222800780807521697791,314422407899058274303,1684930904856882839551].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock153Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (222800780807521697791, 314422407899058274303, 1684930904856882839551) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock153Head1SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock153Head1SplitS1
    (all_of_parent_slice (i := 2) (k := 6) nearEightLargeFirstNearBlock153Head1SplitS2
    (nearEightLargeFirstNearBlock153Head1SplitTail)))

theorem nearEightLargeFirstNearBlock153Head1 :
    ((squareFirstNearHeads153.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads153.drop 1).take 1 = [(222800780807521697791, 314422407899058274303, 1684930904856882839551)])
    nearEightLargeFirstNearBlock153Head1Split


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
