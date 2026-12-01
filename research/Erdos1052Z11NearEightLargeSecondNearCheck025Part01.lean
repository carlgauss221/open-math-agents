import Erdos1052Z11NearEightLargeSecondNearCheck025Part00
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondNearCheck024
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

theorem nearEightLargeSecondNearBlock46Head0SplitS0SplitT3 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 921302829984080986111 9803234355530954362111 (extendProducts ([177917354031751407391,383634630657928331263,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear) 9803234355530954362111)).drop 4).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 921302829984080986111 9803234355530954362111 (extendProducts ([177917354031751407391,383634630657928331263,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear) 9803234355530954362111)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock46Head0SplitS0SplitT4 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 921302829984080986111 9803234355530954362111 (extendProducts ([177917354031751407391,383634630657928331263,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear) 9803234355530954362111)).drop 9).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 921302829984080986111 9803234355530954362111 (extendProducts ([177917354031751407391,383634630657928331263,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear) 9803234355530954362111)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock46Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 921302829984080986111 9803234355530954362111 (extendProducts ([177917354031751407391,383634630657928331263,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear) 9803234355530954362111)).drop 15).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 921302829984080986111 9803234355530954362111 (extendProducts ([177917354031751407391,383634630657928331263,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear) 9803234355530954362111)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock46Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 921302829984080986111 9803234355530954362111 (extendProducts ([177917354031751407391,383634630657928331263,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear) 9803234355530954362111) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock46Head0SplitS0SplitT0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock46Head0SplitS0SplitT1
    (all_of_parent_slice (i := 2) (k := 2) nearEightLargeSecondNearBlock46Head0SplitS0SplitT2
    (all_of_parent_slice (i := 4) (k := 5) nearEightLargeSecondNearBlock46Head0SplitS0SplitT3
    (all_of_parent_slice (i := 9) (k := 6) nearEightLargeSecondNearBlock46Head0SplitS0SplitT4
    (nearEightLargeSecondNearBlock46Head0SplitS0SplitTail)))))

theorem nearEightLargeSecondNearBlock46Head0SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 921302829984080986111 ([177917354031751407391,383634630657928331263,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 921302829984080986111 ([177917354031751407391,383634630657928331263,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 921302829984080986111 ([177917354031751407391,383634630657928331263,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1 = [9803234355530954362111])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock46Head0SplitS0Split)

theorem nearEightLargeSecondNearBlock46Head0SplitS1SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 921302829984080986111 10884592478940280645777 (extendProducts ([177917354031751407391,383634630657928331263,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear) 10884592478940280645777)).drop 0).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 921302829984080986111 10884592478940280645777 (extendProducts ([177917354031751407391,383634630657928331263,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear) 10884592478940280645777)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock46Head0SplitS1SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 921302829984080986111 10884592478940280645777 (extendProducts ([177917354031751407391,383634630657928331263,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear) 10884592478940280645777)).drop 2).take 1).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 921302829984080986111 10884592478940280645777 (extendProducts ([177917354031751407391,383634630657928331263,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear) 10884592478940280645777)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
