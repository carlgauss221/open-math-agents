import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondNearCheck068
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

theorem nearEightLargeSecondNearBlock120Head0SplitS6SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 527497616439822516223 648147725985517666303 1545350439897193424527 (extendProducts ([222800780807521697791,527497616439822516223,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear) 1545350439897193424527)).drop 0).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 527497616439822516223 648147725985517666303 1545350439897193424527 (extendProducts ([222800780807521697791,527497616439822516223,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear) 1545350439897193424527)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock120Head0SplitS6SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 527497616439822516223 648147725985517666303 1545350439897193424527 (extendProducts ([222800780807521697791,527497616439822516223,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear) 1545350439897193424527)).drop 5).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 527497616439822516223 648147725985517666303 1545350439897193424527 (extendProducts ([222800780807521697791,527497616439822516223,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear) 1545350439897193424527)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock120Head0SplitS6SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 527497616439822516223 648147725985517666303 1545350439897193424527 (extendProducts ([222800780807521697791,527497616439822516223,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear) 1545350439897193424527)).drop 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 527497616439822516223 648147725985517666303 1545350439897193424527 (extendProducts ([222800780807521697791,527497616439822516223,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear) 1545350439897193424527)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock120Head0SplitS6Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 527497616439822516223 648147725985517666303 1545350439897193424527 (extendProducts ([222800780807521697791,527497616439822516223,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear) 1545350439897193424527) = true := by
  exact all_of_parent_slice (i := 0) (k := 5) nearEightLargeSecondNearBlock120Head0SplitS6SplitT0
    (all_of_parent_slice (i := 5) (k := 3) nearEightLargeSecondNearBlock120Head0SplitS6SplitT1
    (nearEightLargeSecondNearBlock120Head0SplitS6SplitTail))

theorem nearEightLargeSecondNearBlock120Head0SplitS6 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 527497616439822516223 648147725985517666303 ([222800780807521697791,527497616439822516223,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)).drop 6).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 527497616439822516223 648147725985517666303 ([222800780807521697791,527497616439822516223,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 527497616439822516223 648147725985517666303 ([222800780807521697791,527497616439822516223,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)).drop 6).take 1 = [1545350439897193424527])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock120Head0SplitS6Split)

theorem nearEightLargeSecondNearBlock120Head0SplitS7 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 527497616439822516223 648147725985517666303 ([222800780807521697791,527497616439822516223,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)).drop 7).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 527497616439822516223 648147725985517666303 ([222800780807521697791,527497616439822516223,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock120Head0SplitS8 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 527497616439822516223 648147725985517666303 ([222800780807521697791,527497616439822516223,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)).drop 8).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 527497616439822516223 648147725985517666303 ([222800780807521697791,527497616439822516223,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock120Head0SplitS9 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 527497616439822516223 648147725985517666303 ([222800780807521697791,527497616439822516223,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)).drop 9).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 527497616439822516223 648147725985517666303 ([222800780807521697791,527497616439822516223,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock120Head0SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 527497616439822516223 648147725985517666303 ([222800780807521697791,527497616439822516223,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)).drop 15).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 527497616439822516223 648147725985517666303 ([222800780807521697791,527497616439822516223,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock120Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (222800780807521697791, 527497616439822516223, 648147725985517666303) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock120Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock120Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock120Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondNearBlock120Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeSecondNearBlock120Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeSecondNearBlock120Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 1) nearEightLargeSecondNearBlock120Head0SplitS6
    (all_of_parent_slice (i := 7) (k := 1) nearEightLargeSecondNearBlock120Head0SplitS7
    (all_of_parent_slice (i := 8) (k := 1) nearEightLargeSecondNearBlock120Head0SplitS8
    (all_of_parent_slice (i := 9) (k := 6) nearEightLargeSecondNearBlock120Head0SplitS9
    (nearEightLargeSecondNearBlock120Head0SplitTail))))))))))

theorem nearEightLargeSecondNearBlock120Head0 :
    ((squareSecondNearHeads120.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads120.drop 0).take 1 = [(222800780807521697791, 527497616439822516223, 648147725985517666303)])
    nearEightLargeSecondNearBlock120Head0Split

theorem nearEightLargeSecondNearBlock120Tail :
    (squareSecondNearHeads120.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock120 :
    squareSecondNearHeads120.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock120Head0
    (nearEightLargeSecondNearBlock120Tail)

theorem nearEightLargeSecondNearBlock121Head0SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 527497616439822516223 891203123142730227457 ([222800780807521697791,527497616439822516223,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 527497616439822516223 891203123142730227457 ([222800780807521697791,527497616439822516223,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
