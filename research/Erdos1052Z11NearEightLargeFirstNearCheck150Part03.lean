import Erdos1052Z11NearEightLargeFirstNearCheck150Part00
import Erdos1052Z11NearEightLargeFirstNearCheck150Part01
import Erdos1052Z11NearEightLargeFirstNearCheck150Part02
import Erdos1052Z11NearEightLargeFirstNearCheck149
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

theorem nearEightLargeFirstNearBlock236Head0SplitS5 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 648147725985517666303 ([342821937246779184127,383634630657928331263,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)).drop 5).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 648147725985517666303 ([342821937246779184127,383634630657928331263,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock236Head0SplitS6 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 648147725985517666303 ([342821937246779184127,383634630657928331263,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)).drop 6).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 648147725985517666303 ([342821937246779184127,383634630657928331263,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock236Head0SplitS7 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 648147725985517666303 ([342821937246779184127,383634630657928331263,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)).drop 8).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 648147725985517666303 ([342821937246779184127,383634630657928331263,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock236Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 648147725985517666303 ([342821937246779184127,383634630657928331263,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)).drop 14).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 648147725985517666303 ([342821937246779184127,383634630657928331263,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock236Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (342821937246779184127, 383634630657928331263, 648147725985517666303) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock236Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock236Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock236Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock236Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstNearBlock236Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeFirstNearBlock236Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 2) nearEightLargeFirstNearBlock236Head0SplitS6
    (all_of_parent_slice (i := 8) (k := 6) nearEightLargeFirstNearBlock236Head0SplitS7
    (nearEightLargeFirstNearBlock236Head0SplitTail))))))))

theorem nearEightLargeFirstNearBlock236Head0 :
    ((squareFirstNearHeads236.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads236.drop 0).take 1 = [(342821937246779184127, 383634630657928331263, 648147725985517666303)])
    nearEightLargeFirstNearBlock236Head0Split

theorem nearEightLargeFirstNearBlock236Tail :
    (squareFirstNearHeads236.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock236 :
    squareFirstNearHeads236.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock236Head0
    (nearEightLargeFirstNearBlock236Tail)

theorem nearEightLargeFirstNearBlock237Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 842465452428012702013 921302829984080986111 (extendProducts ([342821937246779184127,383634630657928331263,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear) 921302829984080986111)).drop 0).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 842465452428012702013 921302829984080986111 (extendProducts ([342821937246779184127,383634630657928331263,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear) 921302829984080986111)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock237Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 842465452428012702013 921302829984080986111 (extendProducts ([342821937246779184127,383634630657928331263,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear) 921302829984080986111)).drop 6).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 842465452428012702013 921302829984080986111 (extendProducts ([342821937246779184127,383634630657928331263,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear) 921302829984080986111)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock237Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 842465452428012702013 921302829984080986111 (extendProducts ([342821937246779184127,383634630657928331263,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear) 921302829984080986111)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 842465452428012702013 921302829984080986111 (extendProducts ([342821937246779184127,383634630657928331263,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear) 921302829984080986111)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock237Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 842465452428012702013 921302829984080986111 (extendProducts ([342821937246779184127,383634630657928331263,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear) 921302829984080986111) = true := by
  exact all_of_parent_slice (i := 0) (k := 6) nearEightLargeFirstNearBlock237Head0SplitS0SplitT0
    (all_of_parent_slice (i := 6) (k := 4) nearEightLargeFirstNearBlock237Head0SplitS0SplitT1
    (nearEightLargeFirstNearBlock237Head0SplitS0SplitTail))

theorem nearEightLargeFirstNearBlock237Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 842465452428012702013 ([342821937246779184127,383634630657928331263,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 842465452428012702013 ([342821937246779184127,383634630657928331263,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 842465452428012702013 ([342821937246779184127,383634630657928331263,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1 = [921302829984080986111])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock237Head0SplitS0Split)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
