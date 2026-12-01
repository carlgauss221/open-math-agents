import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondNearCheck075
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

theorem nearEightLargeSecondNearBlock131Head0SplitS5 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 314422407899058274303 383634630657928331263 421232720687428272127 ([314422407899058274303,383634630657928331263,421232720687428272127].foldl extendProducts nearFifthBaseSecondNear)).drop 5).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 314422407899058274303 383634630657928331263 421232720687428272127 ([314422407899058274303,383634630657928331263,421232720687428272127].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock131Head0SplitS6SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 314422407899058274303 383634630657928331263 421232720687428272127 1534538522631621049663 (extendProducts ([314422407899058274303,383634630657928331263,421232720687428272127].foldl extendProducts nearFifthBaseSecondNear) 1534538522631621049663)).drop 0).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 314422407899058274303 383634630657928331263 421232720687428272127 1534538522631621049663 (extendProducts ([314422407899058274303,383634630657928331263,421232720687428272127].foldl extendProducts nearFifthBaseSecondNear) 1534538522631621049663)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock131Head0SplitS6SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 314422407899058274303 383634630657928331263 421232720687428272127 1534538522631621049663 (extendProducts ([314422407899058274303,383634630657928331263,421232720687428272127].foldl extendProducts nearFifthBaseSecondNear) 1534538522631621049663)).drop 4).take 7).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 314422407899058274303 383634630657928331263 421232720687428272127 1534538522631621049663 (extendProducts ([314422407899058274303,383634630657928331263,421232720687428272127].foldl extendProducts nearFifthBaseSecondNear) 1534538522631621049663)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock131Head0SplitS6SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 314422407899058274303 383634630657928331263 421232720687428272127 1534538522631621049663 (extendProducts ([314422407899058274303,383634630657928331263,421232720687428272127].foldl extendProducts nearFifthBaseSecondNear) 1534538522631621049663)).drop 11).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 314422407899058274303 383634630657928331263 421232720687428272127 1534538522631621049663 (extendProducts ([314422407899058274303,383634630657928331263,421232720687428272127].foldl extendProducts nearFifthBaseSecondNear) 1534538522631621049663)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock131Head0SplitS6Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 314422407899058274303 383634630657928331263 421232720687428272127 1534538522631621049663 (extendProducts ([314422407899058274303,383634630657928331263,421232720687428272127].foldl extendProducts nearFifthBaseSecondNear) 1534538522631621049663) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeSecondNearBlock131Head0SplitS6SplitT0
    (all_of_parent_slice (i := 4) (k := 7) nearEightLargeSecondNearBlock131Head0SplitS6SplitT1
    (nearEightLargeSecondNearBlock131Head0SplitS6SplitTail))

theorem nearEightLargeSecondNearBlock131Head0SplitS6 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 314422407899058274303 383634630657928331263 421232720687428272127 ([314422407899058274303,383634630657928331263,421232720687428272127].foldl extendProducts nearFifthBaseSecondNear)).drop 6).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 314422407899058274303 383634630657928331263 421232720687428272127 ([314422407899058274303,383634630657928331263,421232720687428272127].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 314422407899058274303 383634630657928331263 421232720687428272127 ([314422407899058274303,383634630657928331263,421232720687428272127].foldl extendProducts nearFifthBaseSecondNear)).drop 6).take 1 = [1534538522631621049663])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock131Head0SplitS6Split)

theorem nearEightLargeSecondNearBlock131Head0SplitS7 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 314422407899058274303 383634630657928331263 421232720687428272127 ([314422407899058274303,383634630657928331263,421232720687428272127].foldl extendProducts nearFifthBaseSecondNear)).drop 7).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 314422407899058274303 383634630657928331263 421232720687428272127 ([314422407899058274303,383634630657928331263,421232720687428272127].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock131Head0SplitS8 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 314422407899058274303 383634630657928331263 421232720687428272127 ([314422407899058274303,383634630657928331263,421232720687428272127].foldl extendProducts nearFifthBaseSecondNear)).drop 8).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 314422407899058274303 383634630657928331263 421232720687428272127 ([314422407899058274303,383634630657928331263,421232720687428272127].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock131Head0SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 314422407899058274303 383634630657928331263 421232720687428272127 ([314422407899058274303,383634630657928331263,421232720687428272127].foldl extendProducts nearFifthBaseSecondNear)).drop 13).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 314422407899058274303 383634630657928331263 421232720687428272127 ([314422407899058274303,383634630657928331263,421232720687428272127].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock131Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (314422407899058274303, 383634630657928331263, 421232720687428272127) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock131Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock131Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock131Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondNearBlock131Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeSecondNearBlock131Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeSecondNearBlock131Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 1) nearEightLargeSecondNearBlock131Head0SplitS6
    (all_of_parent_slice (i := 7) (k := 1) nearEightLargeSecondNearBlock131Head0SplitS7
    (all_of_parent_slice (i := 8) (k := 5) nearEightLargeSecondNearBlock131Head0SplitS8
    (nearEightLargeSecondNearBlock131Head0SplitTail)))))))))

theorem nearEightLargeSecondNearBlock131Head0 :
    ((squareSecondNearHeads131.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads131.drop 0).take 1 = [(314422407899058274303, 383634630657928331263, 421232720687428272127)])
    nearEightLargeSecondNearBlock131Head0Split

theorem nearEightLargeSecondNearBlock131Tail :
    (squareSecondNearHeads131.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock131 :
    squareSecondNearHeads131.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock131Head0
    (nearEightLargeSecondNearBlock131Tail)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
