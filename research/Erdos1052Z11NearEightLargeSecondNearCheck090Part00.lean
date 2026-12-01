import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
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

theorem nearEightLargeSecondNearBlock152Head0 :
    ((squareSecondNearHeads152.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock152Head1 :
    ((squareSecondNearHeads152.drop 1).take 7).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock152Head2 :
    ((squareSecondNearHeads152.drop 8).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock152Head3SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 383634630657928331263 648147725985517666303 891203123142730227457 ([383634630657928331263,648147725985517666303,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 383634630657928331263 648147725985517666303 891203123142730227457 ([383634630657928331263,648147725985517666303,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock152Head3SplitS1 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 383634630657928331263 648147725985517666303 891203123142730227457 ([383634630657928331263,648147725985517666303,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)).drop 1).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 383634630657928331263 648147725985517666303 891203123142730227457 ([383634630657928331263,648147725985517666303,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock152Head3SplitS2 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 383634630657928331263 648147725985517666303 891203123142730227457 ([383634630657928331263,648147725985517666303,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)).drop 3).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 383634630657928331263 648147725985517666303 891203123142730227457 ([383634630657928331263,648147725985517666303,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock152Head3SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 383634630657928331263 648147725985517666303 891203123142730227457 ([383634630657928331263,648147725985517666303,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)).drop 9).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 383634630657928331263 648147725985517666303 891203123142730227457 ([383634630657928331263,648147725985517666303,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock152Head3Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (383634630657928331263, 648147725985517666303, 891203123142730227457) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock152Head3SplitS0
    (all_of_parent_slice (i := 1) (k := 2) nearEightLargeSecondNearBlock152Head3SplitS1
    (all_of_parent_slice (i := 3) (k := 6) nearEightLargeSecondNearBlock152Head3SplitS2
    (nearEightLargeSecondNearBlock152Head3SplitTail)))

theorem nearEightLargeSecondNearBlock152Head3 :
    ((squareSecondNearHeads152.drop 9).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads152.drop 9).take 1 = [(383634630657928331263, 648147725985517666303, 891203123142730227457)])
    nearEightLargeSecondNearBlock152Head3Split


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
