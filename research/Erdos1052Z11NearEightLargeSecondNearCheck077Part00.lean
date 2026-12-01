import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondNearCheck076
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

theorem nearEightLargeSecondNearBlock133Head0SplitS4SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 314422407899058274303 383634630657928331263 527497616439822516223 935394667426513682431 (extendProducts ([314422407899058274303,383634630657928331263,527497616439822516223].foldl extendProducts nearFifthBaseSecondNear) 935394667426513682431)).drop 5).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 314422407899058274303 383634630657928331263 527497616439822516223 935394667426513682431 (extendProducts ([314422407899058274303,383634630657928331263,527497616439822516223].foldl extendProducts nearFifthBaseSecondNear) 935394667426513682431)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock133Head0SplitS4SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 314422407899058274303 383634630657928331263 527497616439822516223 935394667426513682431 (extendProducts ([314422407899058274303,383634630657928331263,527497616439822516223].foldl extendProducts nearFifthBaseSecondNear) 935394667426513682431)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 314422407899058274303 383634630657928331263 527497616439822516223 935394667426513682431 (extendProducts ([314422407899058274303,383634630657928331263,527497616439822516223].foldl extendProducts nearFifthBaseSecondNear) 935394667426513682431)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock133Head0SplitS4Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 314422407899058274303 383634630657928331263 527497616439822516223 935394667426513682431 (extendProducts ([314422407899058274303,383634630657928331263,527497616439822516223].foldl extendProducts nearFifthBaseSecondNear) 935394667426513682431) = true := by
  exact all_of_parent_slice (i := 0) (k := 5) nearEightLargeSecondNearBlock133Head0SplitS4SplitT0
    (all_of_parent_slice (i := 5) (k := 5) nearEightLargeSecondNearBlock133Head0SplitS4SplitT1
    (nearEightLargeSecondNearBlock133Head0SplitS4SplitTail))

theorem nearEightLargeSecondNearBlock133Head0SplitS4 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 314422407899058274303 383634630657928331263 527497616439822516223 ([314422407899058274303,383634630657928331263,527497616439822516223].foldl extendProducts nearFifthBaseSecondNear)).drop 4).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 314422407899058274303 383634630657928331263 527497616439822516223 ([314422407899058274303,383634630657928331263,527497616439822516223].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 314422407899058274303 383634630657928331263 527497616439822516223 ([314422407899058274303,383634630657928331263,527497616439822516223].foldl extendProducts nearFifthBaseSecondNear)).drop 4).take 1 = [935394667426513682431])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock133Head0SplitS4Split)

theorem nearEightLargeSecondNearBlock133Head0SplitS5SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 314422407899058274303 383634630657928331263 527497616439822516223 942757631008264484863 (extendProducts ([314422407899058274303,383634630657928331263,527497616439822516223].foldl extendProducts nearFifthBaseSecondNear) 942757631008264484863)).drop 0).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 314422407899058274303 383634630657928331263 527497616439822516223 942757631008264484863 (extendProducts ([314422407899058274303,383634630657928331263,527497616439822516223].foldl extendProducts nearFifthBaseSecondNear) 942757631008264484863)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock133Head0SplitS5SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 314422407899058274303 383634630657928331263 527497616439822516223 942757631008264484863 (extendProducts ([314422407899058274303,383634630657928331263,527497616439822516223].foldl extendProducts nearFifthBaseSecondNear) 942757631008264484863)).drop 4).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 314422407899058274303 383634630657928331263 527497616439822516223 942757631008264484863 (extendProducts ([314422407899058274303,383634630657928331263,527497616439822516223].foldl extendProducts nearFifthBaseSecondNear) 942757631008264484863)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock133Head0SplitS5SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 314422407899058274303 383634630657928331263 527497616439822516223 942757631008264484863 (extendProducts ([314422407899058274303,383634630657928331263,527497616439822516223].foldl extendProducts nearFifthBaseSecondNear) 942757631008264484863)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 314422407899058274303 383634630657928331263 527497616439822516223 942757631008264484863 (extendProducts ([314422407899058274303,383634630657928331263,527497616439822516223].foldl extendProducts nearFifthBaseSecondNear) 942757631008264484863)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock133Head0SplitS5Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 314422407899058274303 383634630657928331263 527497616439822516223 942757631008264484863 (extendProducts ([314422407899058274303,383634630657928331263,527497616439822516223].foldl extendProducts nearFifthBaseSecondNear) 942757631008264484863) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeSecondNearBlock133Head0SplitS5SplitT0
    (all_of_parent_slice (i := 4) (k := 6) nearEightLargeSecondNearBlock133Head0SplitS5SplitT1
    (nearEightLargeSecondNearBlock133Head0SplitS5SplitTail))

theorem nearEightLargeSecondNearBlock133Head0SplitS5 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 314422407899058274303 383634630657928331263 527497616439822516223 ([314422407899058274303,383634630657928331263,527497616439822516223].foldl extendProducts nearFifthBaseSecondNear)).drop 5).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 314422407899058274303 383634630657928331263 527497616439822516223 ([314422407899058274303,383634630657928331263,527497616439822516223].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 314422407899058274303 383634630657928331263 527497616439822516223 ([314422407899058274303,383634630657928331263,527497616439822516223].foldl extendProducts nearFifthBaseSecondNear)).drop 5).take 1 = [942757631008264484863])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock133Head0SplitS5Split)

theorem nearEightLargeSecondNearBlock133Head0SplitS6 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 314422407899058274303 383634630657928331263 527497616439822516223 ([314422407899058274303,383634630657928331263,527497616439822516223].foldl extendProducts nearFifthBaseSecondNear)).drop 6).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 314422407899058274303 383634630657928331263 527497616439822516223 ([314422407899058274303,383634630657928331263,527497616439822516223].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock133Head0SplitS7 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 314422407899058274303 383634630657928331263 527497616439822516223 ([314422407899058274303,383634630657928331263,527497616439822516223].foldl extendProducts nearFifthBaseSecondNear)).drop 7).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 314422407899058274303 383634630657928331263 527497616439822516223 ([314422407899058274303,383634630657928331263,527497616439822516223].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock133Head0SplitS8 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 314422407899058274303 383634630657928331263 527497616439822516223 ([314422407899058274303,383634630657928331263,527497616439822516223].foldl extendProducts nearFifthBaseSecondNear)).drop 8).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 314422407899058274303 383634630657928331263 527497616439822516223 ([314422407899058274303,383634630657928331263,527497616439822516223].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock133Head0SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 314422407899058274303 383634630657928331263 527497616439822516223 ([314422407899058274303,383634630657928331263,527497616439822516223].foldl extendProducts nearFifthBaseSecondNear)).drop 14).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 314422407899058274303 383634630657928331263 527497616439822516223 ([314422407899058274303,383634630657928331263,527497616439822516223].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock133Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (314422407899058274303, 383634630657928331263, 527497616439822516223) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock133Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock133Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock133Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondNearBlock133Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeSecondNearBlock133Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeSecondNearBlock133Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 1) nearEightLargeSecondNearBlock133Head0SplitS6
    (all_of_parent_slice (i := 7) (k := 1) nearEightLargeSecondNearBlock133Head0SplitS7
    (all_of_parent_slice (i := 8) (k := 6) nearEightLargeSecondNearBlock133Head0SplitS8
    (nearEightLargeSecondNearBlock133Head0SplitTail)))))))))

theorem nearEightLargeSecondNearBlock133Head0 :
    ((squareSecondNearHeads133.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads133.drop 0).take 1 = [(314422407899058274303, 383634630657928331263, 527497616439822516223)])
    nearEightLargeSecondNearBlock133Head0Split

theorem nearEightLargeSecondNearBlock133Tail :
    (squareSecondNearHeads133.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock133 :
    squareSecondNearHeads133.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock133Head0
    (nearEightLargeSecondNearBlock133Tail)

theorem nearEightLargeSecondNearBlock134Head0SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 314422407899058274303 383634630657928331263 574669824898593973831 ([314422407899058274303,383634630657928331263,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 314422407899058274303 383634630657928331263 574669824898593973831 ([314422407899058274303,383634630657928331263,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
