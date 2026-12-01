import Erdos1052Z11NearEightLargeFirstNearCheck133Part00
import Erdos1052Z11NearEightLargeFirstNearCheck133Part01
import Erdos1052Z11NearEightLargeFirstNearCheck133Part02
import Erdos1052Z11NearEightLargeFirstNearCheck132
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

theorem nearEightLargeFirstNearBlock208Head0SplitS4 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 314422407899058274303 342821937246779184127 383634630657928331263 ([314422407899058274303,342821937246779184127,383634630657928331263].foldl extendProducts nearFifthBaseFirstNear)).drop 4).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 342821937246779184127 383634630657928331263 ([314422407899058274303,342821937246779184127,383634630657928331263].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock208Head0SplitS5SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 314422407899058274303 342821937246779184127 383634630657928331263 2721148123422585257983 (extendProducts ([314422407899058274303,342821937246779184127,383634630657928331263].foldl extendProducts nearFifthBaseFirstNear) 2721148123422585257983)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 342821937246779184127 383634630657928331263 2721148123422585257983 (extendProducts ([314422407899058274303,342821937246779184127,383634630657928331263].foldl extendProducts nearFifthBaseFirstNear) 2721148123422585257983)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock208Head0SplitS5SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 314422407899058274303 342821937246779184127 383634630657928331263 2721148123422585257983 (extendProducts ([314422407899058274303,342821937246779184127,383634630657928331263].foldl extendProducts nearFifthBaseFirstNear) 2721148123422585257983)).drop 3).take 7).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 342821937246779184127 383634630657928331263 2721148123422585257983 (extendProducts ([314422407899058274303,342821937246779184127,383634630657928331263].foldl extendProducts nearFifthBaseFirstNear) 2721148123422585257983)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock208Head0SplitS5SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 314422407899058274303 342821937246779184127 383634630657928331263 2721148123422585257983 (extendProducts ([314422407899058274303,342821937246779184127,383634630657928331263].foldl extendProducts nearFifthBaseFirstNear) 2721148123422585257983)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 342821937246779184127 383634630657928331263 2721148123422585257983 (extendProducts ([314422407899058274303,342821937246779184127,383634630657928331263].foldl extendProducts nearFifthBaseFirstNear) 2721148123422585257983)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock208Head0SplitS5Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 342821937246779184127 383634630657928331263 2721148123422585257983 (extendProducts ([314422407899058274303,342821937246779184127,383634630657928331263].foldl extendProducts nearFifthBaseFirstNear) 2721148123422585257983) = true := by
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeFirstNearBlock208Head0SplitS5SplitT0
    (all_of_parent_slice (i := 3) (k := 7) nearEightLargeFirstNearBlock208Head0SplitS5SplitT1
    (nearEightLargeFirstNearBlock208Head0SplitS5SplitTail))

theorem nearEightLargeFirstNearBlock208Head0SplitS5 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 314422407899058274303 342821937246779184127 383634630657928331263 ([314422407899058274303,342821937246779184127,383634630657928331263].foldl extendProducts nearFifthBaseFirstNear)).drop 5).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 342821937246779184127 383634630657928331263 ([314422407899058274303,342821937246779184127,383634630657928331263].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 314422407899058274303 342821937246779184127 383634630657928331263 ([314422407899058274303,342821937246779184127,383634630657928331263].foldl extendProducts nearFifthBaseFirstNear)).drop 5).take 1 = [2721148123422585257983])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock208Head0SplitS5Split)

theorem nearEightLargeFirstNearBlock208Head0SplitS6 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 314422407899058274303 342821937246779184127 383634630657928331263 ([314422407899058274303,342821937246779184127,383634630657928331263].foldl extendProducts nearFifthBaseFirstNear)).drop 6).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 342821937246779184127 383634630657928331263 ([314422407899058274303,342821937246779184127,383634630657928331263].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock208Head0SplitS7 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 314422407899058274303 342821937246779184127 383634630657928331263 ([314422407899058274303,342821937246779184127,383634630657928331263].foldl extendProducts nearFifthBaseFirstNear)).drop 9).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 342821937246779184127 383634630657928331263 ([314422407899058274303,342821937246779184127,383634630657928331263].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock208Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 314422407899058274303 342821937246779184127 383634630657928331263 ([314422407899058274303,342821937246779184127,383634630657928331263].foldl extendProducts nearFifthBaseFirstNear)).drop 14).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 342821937246779184127 383634630657928331263 ([314422407899058274303,342821937246779184127,383634630657928331263].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock208Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (314422407899058274303, 342821937246779184127, 383634630657928331263) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock208Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock208Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock208Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock208Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstNearBlock208Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeFirstNearBlock208Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 3) nearEightLargeFirstNearBlock208Head0SplitS6
    (all_of_parent_slice (i := 9) (k := 5) nearEightLargeFirstNearBlock208Head0SplitS7
    (nearEightLargeFirstNearBlock208Head0SplitTail))))))))

theorem nearEightLargeFirstNearBlock208Head0 :
    ((squareFirstNearHeads208.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads208.drop 0).take 1 = [(314422407899058274303, 342821937246779184127, 383634630657928331263)])
    nearEightLargeFirstNearBlock208Head0Split

theorem nearEightLargeFirstNearBlock208Tail :
    (squareFirstNearHeads208.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock208 :
    squareFirstNearHeads208.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock208Head0
    (nearEightLargeFirstNearBlock208Tail)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
