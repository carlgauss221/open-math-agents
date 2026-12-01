import Erdos1052Z11NearEightLargeFirstNearCheck050
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearFifthDenominatorBaseProducts
import Erdos1052Z11NearSquareFirstNearHeads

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

theorem nearEightLargeFirstNearBlock83Head0SplitS1SplitT4 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 921302829984080986111 9803234355530954362111 (extendProducts ([177917354031751407391,383634630657928331263,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear) 9803234355530954362111)).drop 5).take 1).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 921302829984080986111 9803234355530954362111 (extendProducts ([177917354031751407391,383634630657928331263,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear) 9803234355530954362111)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock83Head0SplitS1SplitT5 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 921302829984080986111 9803234355530954362111 (extendProducts ([177917354031751407391,383634630657928331263,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear) 9803234355530954362111)).drop 6).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 921302829984080986111 9803234355530954362111 (extendProducts ([177917354031751407391,383634630657928331263,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear) 9803234355530954362111)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock83Head0SplitS1SplitT6 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 921302829984080986111 9803234355530954362111 (extendProducts ([177917354031751407391,383634630657928331263,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear) 9803234355530954362111)).drop 10).take 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 921302829984080986111 9803234355530954362111 (extendProducts ([177917354031751407391,383634630657928331263,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear) 9803234355530954362111)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock83Head0SplitS1SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 921302829984080986111 9803234355530954362111 (extendProducts ([177917354031751407391,383634630657928331263,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear) 9803234355530954362111)).drop 18).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 921302829984080986111 9803234355530954362111 (extendProducts ([177917354031751407391,383634630657928331263,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear) 9803234355530954362111)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock83Head0SplitS1Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 921302829984080986111 9803234355530954362111 (extendProducts ([177917354031751407391,383634630657928331263,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear) 9803234355530954362111) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock83Head0SplitS1SplitT0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock83Head0SplitS1SplitT1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock83Head0SplitS1SplitT2
    (all_of_parent_slice (i := 3) (k := 2) nearEightLargeFirstNearBlock83Head0SplitS1SplitT3
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeFirstNearBlock83Head0SplitS1SplitT4
    (all_of_parent_slice (i := 6) (k := 4) nearEightLargeFirstNearBlock83Head0SplitS1SplitT5
    (all_of_parent_slice (i := 10) (k := 8) nearEightLargeFirstNearBlock83Head0SplitS1SplitT6
    (nearEightLargeFirstNearBlock83Head0SplitS1SplitTail)))))))

theorem nearEightLargeFirstNearBlock83Head0SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 921302829984080986111 ([177917354031751407391,383634630657928331263,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 921302829984080986111 ([177917354031751407391,383634630657928331263,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 921302829984080986111 ([177917354031751407391,383634630657928331263,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 1 = [9803234355530954362111])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock83Head0SplitS1Split)

theorem nearEightLargeFirstNearBlock83Head0SplitS2SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 921302829984080986111 10884592478940280645777 (extendProducts ([177917354031751407391,383634630657928331263,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear) 10884592478940280645777)).drop 0).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 921302829984080986111 10884592478940280645777 (extendProducts ([177917354031751407391,383634630657928331263,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear) 10884592478940280645777)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
