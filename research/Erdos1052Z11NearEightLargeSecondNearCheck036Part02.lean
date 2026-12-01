import Erdos1052Z11NearEightLargeSecondNearCheck036Part00
import Erdos1052Z11NearEightLargeSecondNearCheck036Part01
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondNearCheck035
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

theorem nearEightLargeSecondNearBlock65Head0SplitS3SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 942757631008264484863 1729323243444820508671 (extendProducts ([177917354031751407391,487300670404803166207,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear) 1729323243444820508671)).drop 4).take 7).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 942757631008264484863 1729323243444820508671 (extendProducts ([177917354031751407391,487300670404803166207,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear) 1729323243444820508671)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock65Head0SplitS3SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 942757631008264484863 1729323243444820508671 (extendProducts ([177917354031751407391,487300670404803166207,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear) 1729323243444820508671)).drop 11).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 942757631008264484863 1729323243444820508671 (extendProducts ([177917354031751407391,487300670404803166207,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear) 1729323243444820508671)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock65Head0SplitS3Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 942757631008264484863 1729323243444820508671 (extendProducts ([177917354031751407391,487300670404803166207,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear) 1729323243444820508671) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeSecondNearBlock65Head0SplitS3SplitT0
    (all_of_parent_slice (i := 4) (k := 7) nearEightLargeSecondNearBlock65Head0SplitS3SplitT1
    (nearEightLargeSecondNearBlock65Head0SplitS3SplitTail))

theorem nearEightLargeSecondNearBlock65Head0SplitS3 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 942757631008264484863 ([177917354031751407391,487300670404803166207,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)).drop 3).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 942757631008264484863 ([177917354031751407391,487300670404803166207,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 942757631008264484863 ([177917354031751407391,487300670404803166207,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)).drop 3).take 1 = [1729323243444820508671])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock65Head0SplitS3Split)

theorem nearEightLargeSecondNearBlock65Head0SplitS4SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 942757631008264484863 2190080839788595206463 (extendProducts ([177917354031751407391,487300670404803166207,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear) 2190080839788595206463)).drop 0).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 942757631008264484863 2190080839788595206463 (extendProducts ([177917354031751407391,487300670404803166207,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear) 2190080839788595206463)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock65Head0SplitS4SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 942757631008264484863 2190080839788595206463 (extendProducts ([177917354031751407391,487300670404803166207,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear) 2190080839788595206463)).drop 6).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 942757631008264484863 2190080839788595206463 (extendProducts ([177917354031751407391,487300670404803166207,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear) 2190080839788595206463)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock65Head0SplitS4SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 942757631008264484863 2190080839788595206463 (extendProducts ([177917354031751407391,487300670404803166207,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear) 2190080839788595206463)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 942757631008264484863 2190080839788595206463 (extendProducts ([177917354031751407391,487300670404803166207,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear) 2190080839788595206463)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock65Head0SplitS4Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 942757631008264484863 2190080839788595206463 (extendProducts ([177917354031751407391,487300670404803166207,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear) 2190080839788595206463) = true := by
  exact all_of_parent_slice (i := 0) (k := 6) nearEightLargeSecondNearBlock65Head0SplitS4SplitT0
    (all_of_parent_slice (i := 6) (k := 4) nearEightLargeSecondNearBlock65Head0SplitS4SplitT1
    (nearEightLargeSecondNearBlock65Head0SplitS4SplitTail))

theorem nearEightLargeSecondNearBlock65Head0SplitS4 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 942757631008264484863 ([177917354031751407391,487300670404803166207,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)).drop 4).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 942757631008264484863 ([177917354031751407391,487300670404803166207,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 942757631008264484863 ([177917354031751407391,487300670404803166207,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)).drop 4).take 1 = [2190080839788595206463])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock65Head0SplitS4Split)

theorem nearEightLargeSecondNearBlock65Head0SplitS5 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 942757631008264484863 ([177917354031751407391,487300670404803166207,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)).drop 5).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 942757631008264484863 ([177917354031751407391,487300670404803166207,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock65Head0SplitS6 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 942757631008264484863 ([177917354031751407391,487300670404803166207,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)).drop 6).take 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 942757631008264484863 ([177917354031751407391,487300670404803166207,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock65Head0SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 942757631008264484863 ([177917354031751407391,487300670404803166207,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)).drop 14).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 942757631008264484863 ([177917354031751407391,487300670404803166207,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock65Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (177917354031751407391, 487300670404803166207, 942757631008264484863) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock65Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock65Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock65Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondNearBlock65Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeSecondNearBlock65Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeSecondNearBlock65Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 8) nearEightLargeSecondNearBlock65Head0SplitS6
    (nearEightLargeSecondNearBlock65Head0SplitTail)))))))

theorem nearEightLargeSecondNearBlock65Head0 :
    ((squareSecondNearHeads65.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads65.drop 0).take 1 = [(177917354031751407391, 487300670404803166207, 942757631008264484863)])
    nearEightLargeSecondNearBlock65Head0Split

theorem nearEightLargeSecondNearBlock65Tail :
    (squareSecondNearHeads65.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock65 :
    squareSecondNearHeads65.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock65Head0
    (nearEightLargeSecondNearBlock65Tail)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
