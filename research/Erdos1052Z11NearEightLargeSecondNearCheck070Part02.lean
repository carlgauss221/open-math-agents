import Erdos1052Z11NearEightLargeSecondNearCheck070Part00
import Erdos1052Z11NearEightLargeSecondNearCheck070Part01
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondNearCheck069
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

theorem nearEightLargeSecondNearBlock122Head3SplitS3 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 574669824898593973831 648147725985517666303 ([222800780807521697791,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)).drop 3).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 574669824898593973831 648147725985517666303 ([222800780807521697791,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock122Head3SplitS4 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 574669824898593973831 648147725985517666303 ([222800780807521697791,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)).drop 4).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 574669824898593973831 648147725985517666303 ([222800780807521697791,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock122Head3SplitS5 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 574669824898593973831 648147725985517666303 ([222800780807521697791,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)).drop 6).take 4).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 574669824898593973831 648147725985517666303 ([222800780807521697791,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock122Head3SplitS6SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 574669824898593973831 648147725985517666303 1149339649797187947661 (extendProducts ([222800780807521697791,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear) 1149339649797187947661)).drop 0).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 574669824898593973831 648147725985517666303 1149339649797187947661 (extendProducts ([222800780807521697791,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear) 1149339649797187947661)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock122Head3SplitS6SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 574669824898593973831 648147725985517666303 1149339649797187947661 (extendProducts ([222800780807521697791,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear) 1149339649797187947661)).drop 2).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 574669824898593973831 648147725985517666303 1149339649797187947661 (extendProducts ([222800780807521697791,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear) 1149339649797187947661)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock122Head3SplitS6SplitT2 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 574669824898593973831 648147725985517666303 1149339649797187947661 (extendProducts ([222800780807521697791,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear) 1149339649797187947661)).drop 5).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 574669824898593973831 648147725985517666303 1149339649797187947661 (extendProducts ([222800780807521697791,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear) 1149339649797187947661)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock122Head3SplitS6SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 574669824898593973831 648147725985517666303 1149339649797187947661 (extendProducts ([222800780807521697791,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear) 1149339649797187947661)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 574669824898593973831 648147725985517666303 1149339649797187947661 (extendProducts ([222800780807521697791,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear) 1149339649797187947661)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock122Head3SplitS6Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 574669824898593973831 648147725985517666303 1149339649797187947661 (extendProducts ([222800780807521697791,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear) 1149339649797187947661) = true := by
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeSecondNearBlock122Head3SplitS6SplitT0
    (all_of_parent_slice (i := 2) (k := 3) nearEightLargeSecondNearBlock122Head3SplitS6SplitT1
    (all_of_parent_slice (i := 5) (k := 4) nearEightLargeSecondNearBlock122Head3SplitS6SplitT2
    (nearEightLargeSecondNearBlock122Head3SplitS6SplitTail)))

theorem nearEightLargeSecondNearBlock122Head3SplitS6 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 574669824898593973831 648147725985517666303 ([222800780807521697791,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)).drop 10).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 574669824898593973831 648147725985517666303 ([222800780807521697791,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 574669824898593973831 648147725985517666303 ([222800780807521697791,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)).drop 10).take 1 = [1149339649797187947661])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock122Head3SplitS6Split)

theorem nearEightLargeSecondNearBlock122Head3SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 574669824898593973831 648147725985517666303 ([222800780807521697791,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)).drop 11).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 574669824898593973831 648147725985517666303 ([222800780807521697791,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock122Head3Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (222800780807521697791, 574669824898593973831, 648147725985517666303) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock122Head3SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock122Head3SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock122Head3SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondNearBlock122Head3SplitS3
    (all_of_parent_slice (i := 4) (k := 2) nearEightLargeSecondNearBlock122Head3SplitS4
    (all_of_parent_slice (i := 6) (k := 4) nearEightLargeSecondNearBlock122Head3SplitS5
    (all_of_parent_slice (i := 10) (k := 1) nearEightLargeSecondNearBlock122Head3SplitS6
    (nearEightLargeSecondNearBlock122Head3SplitTail)))))))

theorem nearEightLargeSecondNearBlock122Head3 :
    ((squareSecondNearHeads122.drop 8).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads122.drop 8).take 1 = [(222800780807521697791, 574669824898593973831, 648147725985517666303)])
    nearEightLargeSecondNearBlock122Head3Split


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
