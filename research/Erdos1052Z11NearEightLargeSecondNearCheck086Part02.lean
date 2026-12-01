import Erdos1052Z11NearEightLargeSecondNearCheck086Part00
import Erdos1052Z11NearEightLargeSecondNearCheck086Part01
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondNearCheck085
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

theorem nearEightLargeSecondNearBlock147Head1SplitS4SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 383634630657928331263 421232720687428272127 487300670404803166207 935394667426513682431 (extendProducts ([383634630657928331263,421232720687428272127,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear) 935394667426513682431)).drop 0).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 383634630657928331263 421232720687428272127 487300670404803166207 935394667426513682431 (extendProducts ([383634630657928331263,421232720687428272127,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear) 935394667426513682431)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock147Head1SplitS4SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 383634630657928331263 421232720687428272127 487300670404803166207 935394667426513682431 (extendProducts ([383634630657928331263,421232720687428272127,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear) 935394667426513682431)).drop 6).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 383634630657928331263 421232720687428272127 487300670404803166207 935394667426513682431 (extendProducts ([383634630657928331263,421232720687428272127,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear) 935394667426513682431)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock147Head1SplitS4SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 383634630657928331263 421232720687428272127 487300670404803166207 935394667426513682431 (extendProducts ([383634630657928331263,421232720687428272127,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear) 935394667426513682431)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 383634630657928331263 421232720687428272127 487300670404803166207 935394667426513682431 (extendProducts ([383634630657928331263,421232720687428272127,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear) 935394667426513682431)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock147Head1SplitS4Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 383634630657928331263 421232720687428272127 487300670404803166207 935394667426513682431 (extendProducts ([383634630657928331263,421232720687428272127,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear) 935394667426513682431) = true := by
  exact all_of_parent_slice (i := 0) (k := 6) nearEightLargeSecondNearBlock147Head1SplitS4SplitT0
    (all_of_parent_slice (i := 6) (k := 4) nearEightLargeSecondNearBlock147Head1SplitS4SplitT1
    (nearEightLargeSecondNearBlock147Head1SplitS4SplitTail))

theorem nearEightLargeSecondNearBlock147Head1SplitS4 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 383634630657928331263 421232720687428272127 487300670404803166207 ([383634630657928331263,421232720687428272127,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear)).drop 4).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 383634630657928331263 421232720687428272127 487300670404803166207 ([383634630657928331263,421232720687428272127,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 383634630657928331263 421232720687428272127 487300670404803166207 ([383634630657928331263,421232720687428272127,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear)).drop 4).take 1 = [935394667426513682431])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock147Head1SplitS4Split)

theorem nearEightLargeSecondNearBlock147Head1SplitS5 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 383634630657928331263 421232720687428272127 487300670404803166207 ([383634630657928331263,421232720687428272127,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear)).drop 5).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 383634630657928331263 421232720687428272127 487300670404803166207 ([383634630657928331263,421232720687428272127,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock147Head1SplitS6 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 383634630657928331263 421232720687428272127 487300670404803166207 ([383634630657928331263,421232720687428272127,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear)).drop 6).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 383634630657928331263 421232720687428272127 487300670404803166207 ([383634630657928331263,421232720687428272127,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock147Head1SplitS7 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 383634630657928331263 421232720687428272127 487300670404803166207 ([383634630657928331263,421232720687428272127,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear)).drop 7).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 383634630657928331263 421232720687428272127 487300670404803166207 ([383634630657928331263,421232720687428272127,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock147Head1SplitS8 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 383634630657928331263 421232720687428272127 487300670404803166207 ([383634630657928331263,421232720687428272127,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear)).drop 10).take 4).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 383634630657928331263 421232720687428272127 487300670404803166207 ([383634630657928331263,421232720687428272127,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock147Head1SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 383634630657928331263 421232720687428272127 487300670404803166207 ([383634630657928331263,421232720687428272127,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear)).drop 14).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 383634630657928331263 421232720687428272127 487300670404803166207 ([383634630657928331263,421232720687428272127,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock147Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (383634630657928331263, 421232720687428272127, 487300670404803166207) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock147Head1SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock147Head1SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock147Head1SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondNearBlock147Head1SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeSecondNearBlock147Head1SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeSecondNearBlock147Head1SplitS5
    (all_of_parent_slice (i := 6) (k := 1) nearEightLargeSecondNearBlock147Head1SplitS6
    (all_of_parent_slice (i := 7) (k := 3) nearEightLargeSecondNearBlock147Head1SplitS7
    (all_of_parent_slice (i := 10) (k := 4) nearEightLargeSecondNearBlock147Head1SplitS8
    (nearEightLargeSecondNearBlock147Head1SplitTail)))))))))

theorem nearEightLargeSecondNearBlock147Head1 :
    ((squareSecondNearHeads147.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads147.drop 1).take 1 = [(383634630657928331263, 421232720687428272127, 487300670404803166207)])
    nearEightLargeSecondNearBlock147Head1Split

theorem nearEightLargeSecondNearBlock147Tail :
    (squareSecondNearHeads147.drop 2).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock147 :
    squareSecondNearHeads147.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock147Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock147Head1
    (nearEightLargeSecondNearBlock147Tail))


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
