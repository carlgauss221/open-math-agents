import Erdos1052Z11NearEightLargeSecondNearCheck087Part00
import Erdos1052Z11NearEightLargeSecondNearCheck087Part01
import Erdos1052Z11NearEightLargeSecondNearCheck087Part02
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondNearCheck086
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

theorem nearEightLargeSecondNearBlock149Head0SplitS6 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 383634630657928331263 421232720687428272127 648147725985517666303 ([383634630657928331263,421232720687428272127,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)).drop 8).take 4).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 383634630657928331263 421232720687428272127 648147725985517666303 ([383634630657928331263,421232720687428272127,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock149Head0SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 383634630657928331263 421232720687428272127 648147725985517666303 ([383634630657928331263,421232720687428272127,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)).drop 12).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 383634630657928331263 421232720687428272127 648147725985517666303 ([383634630657928331263,421232720687428272127,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock149Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (383634630657928331263, 421232720687428272127, 648147725985517666303) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock149Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock149Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock149Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondNearBlock149Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeSecondNearBlock149Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 3) nearEightLargeSecondNearBlock149Head0SplitS5
    (all_of_parent_slice (i := 8) (k := 4) nearEightLargeSecondNearBlock149Head0SplitS6
    (nearEightLargeSecondNearBlock149Head0SplitTail)))))))

theorem nearEightLargeSecondNearBlock149Head0 :
    ((squareSecondNearHeads149.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads149.drop 0).take 1 = [(383634630657928331263, 421232720687428272127, 648147725985517666303)])
    nearEightLargeSecondNearBlock149Head0Split

theorem nearEightLargeSecondNearBlock149Head1SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 383634630657928331263 421232720687428272127 891203123142730227457 ([383634630657928331263,421232720687428272127,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 383634630657928331263 421232720687428272127 891203123142730227457 ([383634630657928331263,421232720687428272127,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock149Head1SplitS1 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 383634630657928331263 421232720687428272127 891203123142730227457 ([383634630657928331263,421232720687428272127,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 383634630657928331263 421232720687428272127 891203123142730227457 ([383634630657928331263,421232720687428272127,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock149Head1SplitS2 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 383634630657928331263 421232720687428272127 891203123142730227457 ([383634630657928331263,421232720687428272127,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)).drop 2).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 383634630657928331263 421232720687428272127 891203123142730227457 ([383634630657928331263,421232720687428272127,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock149Head1SplitS3 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 383634630657928331263 421232720687428272127 891203123142730227457 ([383634630657928331263,421232720687428272127,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)).drop 4).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 383634630657928331263 421232720687428272127 891203123142730227457 ([383634630657928331263,421232720687428272127,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock149Head1SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 383634630657928331263 421232720687428272127 891203123142730227457 ([383634630657928331263,421232720687428272127,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)).drop 10).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 383634630657928331263 421232720687428272127 891203123142730227457 ([383634630657928331263,421232720687428272127,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock149Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (383634630657928331263, 421232720687428272127, 891203123142730227457) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock149Head1SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock149Head1SplitS1
    (all_of_parent_slice (i := 2) (k := 2) nearEightLargeSecondNearBlock149Head1SplitS2
    (all_of_parent_slice (i := 4) (k := 6) nearEightLargeSecondNearBlock149Head1SplitS3
    (nearEightLargeSecondNearBlock149Head1SplitTail))))

theorem nearEightLargeSecondNearBlock149Head1 :
    ((squareSecondNearHeads149.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads149.drop 1).take 1 = [(383634630657928331263, 421232720687428272127, 891203123142730227457)])
    nearEightLargeSecondNearBlock149Head1Split

theorem nearEightLargeSecondNearBlock149Head2SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 383634630657928331263 421232720687428272127 921302829984080986111 ([383634630657928331263,421232720687428272127,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 383634630657928331263 421232720687428272127 921302829984080986111 ([383634630657928331263,421232720687428272127,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearEightLargePrefixTraversal
