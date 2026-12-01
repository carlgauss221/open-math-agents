import Erdos1052Z11NearEightLargeSecondNearCheck071Part00
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondNearCheck070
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

theorem nearEightLargeSecondNearBlock123Head5SplitS1SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 648147725985517666303 891203123142730227457 935394667426513682431 (extendProducts ([222800780807521697791,648147725985517666303,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear) 935394667426513682431)).drop 0).take 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 648147725985517666303 891203123142730227457 935394667426513682431 (extendProducts ([222800780807521697791,648147725985517666303,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear) 935394667426513682431)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock123Head5SplitS1SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 648147725985517666303 891203123142730227457 935394667426513682431 (extendProducts ([222800780807521697791,648147725985517666303,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear) 935394667426513682431)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 648147725985517666303 891203123142730227457 935394667426513682431 (extendProducts ([222800780807521697791,648147725985517666303,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear) 935394667426513682431)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock123Head5SplitS1Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 648147725985517666303 891203123142730227457 935394667426513682431 (extendProducts ([222800780807521697791,648147725985517666303,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear) 935394667426513682431) = true := by
  exact all_of_parent_slice (i := 0) (k := 9) nearEightLargeSecondNearBlock123Head5SplitS1SplitT0
    (nearEightLargeSecondNearBlock123Head5SplitS1SplitTail)

theorem nearEightLargeSecondNearBlock123Head5SplitS1 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 648147725985517666303 891203123142730227457 ([222800780807521697791,648147725985517666303,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 648147725985517666303 891203123142730227457 ([222800780807521697791,648147725985517666303,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 648147725985517666303 891203123142730227457 ([222800780807521697791,648147725985517666303,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)).drop 1).take 1 = [935394667426513682431])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock123Head5SplitS1Split)

theorem nearEightLargeSecondNearBlock123Head5SplitS2 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 648147725985517666303 891203123142730227457 ([222800780807521697791,648147725985517666303,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 648147725985517666303 891203123142730227457 ([222800780807521697791,648147725985517666303,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock123Head5SplitS3 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 648147725985517666303 891203123142730227457 ([222800780807521697791,648147725985517666303,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)).drop 3).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 648147725985517666303 891203123142730227457 ([222800780807521697791,648147725985517666303,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock123Head5SplitS4 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 648147725985517666303 891203123142730227457 ([222800780807521697791,648147725985517666303,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)).drop 4).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 648147725985517666303 891203123142730227457 ([222800780807521697791,648147725985517666303,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock123Head5SplitS5 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 648147725985517666303 891203123142730227457 ([222800780807521697791,648147725985517666303,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)).drop 6).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 648147725985517666303 891203123142730227457 ([222800780807521697791,648147725985517666303,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock123Head5SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 648147725985517666303 891203123142730227457 ([222800780807521697791,648147725985517666303,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)).drop 12).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 648147725985517666303 891203123142730227457 ([222800780807521697791,648147725985517666303,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock123Head5Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (222800780807521697791, 648147725985517666303, 891203123142730227457) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock123Head5SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock123Head5SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock123Head5SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondNearBlock123Head5SplitS3
    (all_of_parent_slice (i := 4) (k := 2) nearEightLargeSecondNearBlock123Head5SplitS4
    (all_of_parent_slice (i := 6) (k := 6) nearEightLargeSecondNearBlock123Head5SplitS5
    (nearEightLargeSecondNearBlock123Head5SplitTail))))))

theorem nearEightLargeSecondNearBlock123Head5 :
    ((squareSecondNearHeads123.drop 10).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads123.drop 10).take 1 = [(222800780807521697791, 648147725985517666303, 891203123142730227457)])
    nearEightLargeSecondNearBlock123Head5Split

theorem nearEightLargeSecondNearBlock123Tail :
    (squareSecondNearHeads123.drop 11).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock123 :
    squareSecondNearHeads123.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock123Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock123Head1
    (all_of_parent_slice (i := 2) (k := 2) nearEightLargeSecondNearBlock123Head2
    (all_of_parent_slice (i := 4) (k := 5) nearEightLargeSecondNearBlock123Head3
    (all_of_parent_slice (i := 9) (k := 1) nearEightLargeSecondNearBlock123Head4
    (all_of_parent_slice (i := 10) (k := 1) nearEightLargeSecondNearBlock123Head5
    (nearEightLargeSecondNearBlock123Tail))))))


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
