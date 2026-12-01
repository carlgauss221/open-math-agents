import Erdos1052Z11NearEightLargeSecondNearCheck083Part00
import Erdos1052Z11NearEightLargeSecondNearCheck083Part01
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

theorem nearEightLargeSecondNearBlock143Head0SplitS2 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 342821937246779184127 383634630657928331263 891203123142730227457 ([342821937246779184127,383634630657928331263,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)).drop 2).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 342821937246779184127 383634630657928331263 891203123142730227457 ([342821937246779184127,383634630657928331263,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock143Head0SplitS3 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 342821937246779184127 383634630657928331263 891203123142730227457 ([342821937246779184127,383634630657928331263,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)).drop 4).take 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 342821937246779184127 383634630657928331263 891203123142730227457 ([342821937246779184127,383634630657928331263,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock143Head0SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 342821937246779184127 383634630657928331263 891203123142730227457 ([342821937246779184127,383634630657928331263,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)).drop 11).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 342821937246779184127 383634630657928331263 891203123142730227457 ([342821937246779184127,383634630657928331263,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock143Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (342821937246779184127, 383634630657928331263, 891203123142730227457) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock143Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock143Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 2) nearEightLargeSecondNearBlock143Head0SplitS2
    (all_of_parent_slice (i := 4) (k := 7) nearEightLargeSecondNearBlock143Head0SplitS3
    (nearEightLargeSecondNearBlock143Head0SplitTail))))

theorem nearEightLargeSecondNearBlock143Head0 :
    ((squareSecondNearHeads143.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads143.drop 0).take 1 = [(342821937246779184127, 383634630657928331263, 891203123142730227457)])
    nearEightLargeSecondNearBlock143Head0Split

theorem nearEightLargeSecondNearBlock143Head1SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 342821937246779184127 383634630657928331263 921302829984080986111 ([342821937246779184127,383634630657928331263,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 342821937246779184127 383634630657928331263 921302829984080986111 ([342821937246779184127,383634630657928331263,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock143Head1SplitS1 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 342821937246779184127 383634630657928331263 921302829984080986111 ([342821937246779184127,383634630657928331263,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 342821937246779184127 383634630657928331263 921302829984080986111 ([342821937246779184127,383634630657928331263,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock143Head1SplitS2 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 342821937246779184127 383634630657928331263 921302829984080986111 ([342821937246779184127,383634630657928331263,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear)).drop 2).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 342821937246779184127 383634630657928331263 921302829984080986111 ([342821937246779184127,383634630657928331263,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
