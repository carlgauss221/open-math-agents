import Erdos1052Z11NearEightLargeSecondNearCheck027Part00
import Erdos1052Z11NearEightLargeSecondNearCheck027Part01
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondNearCheck026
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

theorem nearEightLargeSecondNearBlock48Head0SplitS4SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 942757631008264484863 10970302006087645134847 (extendProducts ([177917354031751407391,383634630657928331263,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear) 10970302006087645134847)).drop 0).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 942757631008264484863 10970302006087645134847 (extendProducts ([177917354031751407391,383634630657928331263,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear) 10970302006087645134847)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock48Head0SplitS4SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 942757631008264484863 10970302006087645134847 (extendProducts ([177917354031751407391,383634630657928331263,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear) 10970302006087645134847)).drop 5).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 942757631008264484863 10970302006087645134847 (extendProducts ([177917354031751407391,383634630657928331263,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear) 10970302006087645134847)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock48Head0SplitS4SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 942757631008264484863 10970302006087645134847 (extendProducts ([177917354031751407391,383634630657928331263,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear) 10970302006087645134847)).drop 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 942757631008264484863 10970302006087645134847 (extendProducts ([177917354031751407391,383634630657928331263,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear) 10970302006087645134847)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock48Head0SplitS4Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 942757631008264484863 10970302006087645134847 (extendProducts ([177917354031751407391,383634630657928331263,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear) 10970302006087645134847) = true := by
  exact all_of_parent_slice (i := 0) (k := 5) nearEightLargeSecondNearBlock48Head0SplitS4SplitT0
    (all_of_parent_slice (i := 5) (k := 3) nearEightLargeSecondNearBlock48Head0SplitS4SplitT1
    (nearEightLargeSecondNearBlock48Head0SplitS4SplitTail))

theorem nearEightLargeSecondNearBlock48Head0SplitS4 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 942757631008264484863 ([177917354031751407391,383634630657928331263,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)).drop 4).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 942757631008264484863 ([177917354031751407391,383634630657928331263,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 942757631008264484863 ([177917354031751407391,383634630657928331263,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)).drop 4).take 1 = [10970302006087645134847])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock48Head0SplitS4Split)

theorem nearEightLargeSecondNearBlock48Head0SplitS5SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 942757631008264484863 17383762203182467708417 (extendProducts ([177917354031751407391,383634630657928331263,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear) 17383762203182467708417)).drop 0).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 942757631008264484863 17383762203182467708417 (extendProducts ([177917354031751407391,383634630657928331263,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear) 17383762203182467708417)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock48Head0SplitS5SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 942757631008264484863 17383762203182467708417 (extendProducts ([177917354031751407391,383634630657928331263,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear) 17383762203182467708417)).drop 5).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 942757631008264484863 17383762203182467708417 (extendProducts ([177917354031751407391,383634630657928331263,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear) 17383762203182467708417)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock48Head0SplitS5SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 942757631008264484863 17383762203182467708417 (extendProducts ([177917354031751407391,383634630657928331263,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear) 17383762203182467708417)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 942757631008264484863 17383762203182467708417 (extendProducts ([177917354031751407391,383634630657928331263,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear) 17383762203182467708417)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock48Head0SplitS5Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 942757631008264484863 17383762203182467708417 (extendProducts ([177917354031751407391,383634630657928331263,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear) 17383762203182467708417) = true := by
  exact all_of_parent_slice (i := 0) (k := 5) nearEightLargeSecondNearBlock48Head0SplitS5SplitT0
    (all_of_parent_slice (i := 5) (k := 4) nearEightLargeSecondNearBlock48Head0SplitS5SplitT1
    (nearEightLargeSecondNearBlock48Head0SplitS5SplitTail))

theorem nearEightLargeSecondNearBlock48Head0SplitS5 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 942757631008264484863 ([177917354031751407391,383634630657928331263,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)).drop 5).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 942757631008264484863 ([177917354031751407391,383634630657928331263,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 942757631008264484863 ([177917354031751407391,383634630657928331263,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)).drop 5).take 1 = [17383762203182467708417])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock48Head0SplitS5Split)

theorem nearEightLargeSecondNearBlock48Head0SplitS6 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 942757631008264484863 ([177917354031751407391,383634630657928331263,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)).drop 6).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 942757631008264484863 ([177917354031751407391,383634630657928331263,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock48Head0SplitS7 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 942757631008264484863 ([177917354031751407391,383634630657928331263,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)).drop 7).take 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 942757631008264484863 ([177917354031751407391,383634630657928331263,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock48Head0SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 942757631008264484863 ([177917354031751407391,383634630657928331263,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)).drop 14).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 942757631008264484863 ([177917354031751407391,383634630657928331263,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock48Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (177917354031751407391, 383634630657928331263, 942757631008264484863) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock48Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock48Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock48Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondNearBlock48Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeSecondNearBlock48Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeSecondNearBlock48Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 1) nearEightLargeSecondNearBlock48Head0SplitS6
    (all_of_parent_slice (i := 7) (k := 7) nearEightLargeSecondNearBlock48Head0SplitS7
    (nearEightLargeSecondNearBlock48Head0SplitTail))))))))

theorem nearEightLargeSecondNearBlock48Head0 :
    ((squareSecondNearHeads48.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads48.drop 0).take 1 = [(177917354031751407391, 383634630657928331263, 942757631008264484863)])
    nearEightLargeSecondNearBlock48Head0Split

theorem nearEightLargeSecondNearBlock48Tail :
    (squareSecondNearHeads48.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock48 :
    squareSecondNearHeads48.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock48Head0
    (nearEightLargeSecondNearBlock48Tail)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
