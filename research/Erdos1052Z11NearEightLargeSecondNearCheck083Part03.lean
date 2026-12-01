import Erdos1052Z11NearEightLargeSecondNearCheck083Part00
import Erdos1052Z11NearEightLargeSecondNearCheck083Part01
import Erdos1052Z11NearEightLargeSecondNearCheck083Part02
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondNearCheck082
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

theorem nearEightLargeSecondNearBlock143Head1SplitS3 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 342821937246779184127 383634630657928331263 921302829984080986111 ([342821937246779184127,383634630657928331263,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear)).drop 5).take 4).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 342821937246779184127 383634630657928331263 921302829984080986111 ([342821937246779184127,383634630657928331263,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock143Head1SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 342821937246779184127 383634630657928331263 921302829984080986111 ([342821937246779184127,383634630657928331263,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear)).drop 9).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 342821937246779184127 383634630657928331263 921302829984080986111 ([342821937246779184127,383634630657928331263,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock143Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (342821937246779184127, 383634630657928331263, 921302829984080986111) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock143Head1SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock143Head1SplitS1
    (all_of_parent_slice (i := 2) (k := 3) nearEightLargeSecondNearBlock143Head1SplitS2
    (all_of_parent_slice (i := 5) (k := 4) nearEightLargeSecondNearBlock143Head1SplitS3
    (nearEightLargeSecondNearBlock143Head1SplitTail))))

theorem nearEightLargeSecondNearBlock143Head1 :
    ((squareSecondNearHeads143.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads143.drop 1).take 1 = [(342821937246779184127, 383634630657928331263, 921302829984080986111)])
    nearEightLargeSecondNearBlock143Head1Split

theorem nearEightLargeSecondNearBlock143Head2SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 342821937246779184127 383634630657928331263 935394667426513682431 ([342821937246779184127,383634630657928331263,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 342821937246779184127 383634630657928331263 935394667426513682431 ([342821937246779184127,383634630657928331263,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock143Head2SplitS1 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 342821937246779184127 383634630657928331263 935394667426513682431 ([342821937246779184127,383634630657928331263,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear)).drop 2).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 342821937246779184127 383634630657928331263 935394667426513682431 ([342821937246779184127,383634630657928331263,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock143Head2SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 342821937246779184127 383634630657928331263 935394667426513682431 ([342821937246779184127,383634630657928331263,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear)).drop 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 342821937246779184127 383634630657928331263 935394667426513682431 ([342821937246779184127,383634630657928331263,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock143Head2Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (342821937246779184127, 383634630657928331263, 935394667426513682431) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeSecondNearBlock143Head2SplitS0
    (all_of_parent_slice (i := 2) (k := 6) nearEightLargeSecondNearBlock143Head2SplitS1
    (nearEightLargeSecondNearBlock143Head2SplitTail))

theorem nearEightLargeSecondNearBlock143Head2 :
    ((squareSecondNearHeads143.drop 2).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads143.drop 2).take 1 = [(342821937246779184127, 383634630657928331263, 935394667426513682431)])
    nearEightLargeSecondNearBlock143Head2Split

theorem nearEightLargeSecondNearBlock143Head3SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 342821937246779184127 383634630657928331263 942757631008264484863 ([342821937246779184127,383634630657928331263,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 342821937246779184127 383634630657928331263 942757631008264484863 ([342821937246779184127,383634630657928331263,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock143Head3SplitS1 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 342821937246779184127 383634630657928331263 942757631008264484863 ([342821937246779184127,383634630657928331263,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)).drop 6).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 342821937246779184127 383634630657928331263 942757631008264484863 ([342821937246779184127,383634630657928331263,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock143Head3SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 342821937246779184127 383634630657928331263 942757631008264484863 ([342821937246779184127,383634630657928331263,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)).drop 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 342821937246779184127 383634630657928331263 942757631008264484863 ([342821937246779184127,383634630657928331263,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock143Head3Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (342821937246779184127, 383634630657928331263, 942757631008264484863) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 6) nearEightLargeSecondNearBlock143Head3SplitS0
    (all_of_parent_slice (i := 6) (k := 1) nearEightLargeSecondNearBlock143Head3SplitS1
    (nearEightLargeSecondNearBlock143Head3SplitTail))

theorem nearEightLargeSecondNearBlock143Head3 :
    ((squareSecondNearHeads143.drop 3).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads143.drop 3).take 1 = [(342821937246779184127, 383634630657928331263, 942757631008264484863)])
    nearEightLargeSecondNearBlock143Head3Split

theorem nearEightLargeSecondNearBlock143Head4 :
    ((squareSecondNearHeads143.drop 4).take 3).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock143Head5 :
    ((squareSecondNearHeads143.drop 7).take 4).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
