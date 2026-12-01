import Erdos1052Z11NearEightLargeSecondNearCheck068Part00
import Erdos1052Z11NearEightLargeSecondNearCheck068Part01
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondNearCheck067
import Erdos1052Z11NearFifthDenominatorBaseProducts
import Erdos1052Z11NearSquareSecondNearHeads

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

theorem nearEightLargeSecondNearBlock119Head4SplitS4 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 527497616439822516223 574669824898593973831 ([222800780807521697791,527497616439822516223,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)).drop 5).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 527497616439822516223 574669824898593973831 ([222800780807521697791,527497616439822516223,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock119Head4SplitS5 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 527497616439822516223 574669824898593973831 ([222800780807521697791,527497616439822516223,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)).drop 6).take 4).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 527497616439822516223 574669824898593973831 ([222800780807521697791,527497616439822516223,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock119Head4SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 527497616439822516223 574669824898593973831 ([222800780807521697791,527497616439822516223,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)).drop 10).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 527497616439822516223 574669824898593973831 ([222800780807521697791,527497616439822516223,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock119Head4Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (222800780807521697791, 527497616439822516223, 574669824898593973831) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock119Head4SplitS0
    (all_of_parent_slice (i := 1) (k := 2) nearEightLargeSecondNearBlock119Head4SplitS1
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondNearBlock119Head4SplitS2
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeSecondNearBlock119Head4SplitS3
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeSecondNearBlock119Head4SplitS4
    (all_of_parent_slice (i := 6) (k := 4) nearEightLargeSecondNearBlock119Head4SplitS5
    (nearEightLargeSecondNearBlock119Head4SplitTail))))))

theorem nearEightLargeSecondNearBlock119Head4 :
    ((squareSecondNearHeads119.drop 9).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads119.drop 9).take 1 = [(222800780807521697791, 527497616439822516223, 574669824898593973831)])
    nearEightLargeSecondNearBlock119Head4Split

theorem nearEightLargeSecondNearBlock119Tail :
    (squareSecondNearHeads119.drop 10).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock119 :
    squareSecondNearHeads119.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock119Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock119Head1
    (all_of_parent_slice (i := 2) (k := 2) nearEightLargeSecondNearBlock119Head2
    (all_of_parent_slice (i := 4) (k := 5) nearEightLargeSecondNearBlock119Head3
    (all_of_parent_slice (i := 9) (k := 1) nearEightLargeSecondNearBlock119Head4
    (nearEightLargeSecondNearBlock119Tail)))))

theorem nearEightLargeSecondNearBlock120Head0SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 527497616439822516223 648147725985517666303 ([222800780807521697791,527497616439822516223,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 527497616439822516223 648147725985517666303 ([222800780807521697791,527497616439822516223,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock120Head0SplitS1SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 527497616439822516223 648147725985517666303 921302829984080986111 (extendProducts ([222800780807521697791,527497616439822516223,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear) 921302829984080986111)).drop 0).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 527497616439822516223 648147725985517666303 921302829984080986111 (extendProducts ([222800780807521697791,527497616439822516223,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear) 921302829984080986111)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock120Head0SplitS1SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 527497616439822516223 648147725985517666303 921302829984080986111 (extendProducts ([222800780807521697791,527497616439822516223,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear) 921302829984080986111)).drop 5).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 527497616439822516223 648147725985517666303 921302829984080986111 (extendProducts ([222800780807521697791,527497616439822516223,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear) 921302829984080986111)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock120Head0SplitS1SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 527497616439822516223 648147725985517666303 921302829984080986111 (extendProducts ([222800780807521697791,527497616439822516223,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear) 921302829984080986111)).drop 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 527497616439822516223 648147725985517666303 921302829984080986111 (extendProducts ([222800780807521697791,527497616439822516223,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear) 921302829984080986111)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock120Head0SplitS1Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 527497616439822516223 648147725985517666303 921302829984080986111 (extendProducts ([222800780807521697791,527497616439822516223,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear) 921302829984080986111) = true := by
  exact all_of_parent_slice (i := 0) (k := 5) nearEightLargeSecondNearBlock120Head0SplitS1SplitT0
    (all_of_parent_slice (i := 5) (k := 3) nearEightLargeSecondNearBlock120Head0SplitS1SplitT1
    (nearEightLargeSecondNearBlock120Head0SplitS1SplitTail))

theorem nearEightLargeSecondNearBlock120Head0SplitS1 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 527497616439822516223 648147725985517666303 ([222800780807521697791,527497616439822516223,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 527497616439822516223 648147725985517666303 ([222800780807521697791,527497616439822516223,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 527497616439822516223 648147725985517666303 ([222800780807521697791,527497616439822516223,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)).drop 1).take 1 = [921302829984080986111])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock120Head0SplitS1Split)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
