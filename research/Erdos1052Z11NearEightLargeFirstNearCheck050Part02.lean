import Erdos1052Z11NearEightLargeFirstNearCheck050Part00
import Erdos1052Z11NearEightLargeFirstNearCheck050Part01
import Erdos1052Z11NearEightLargeFirstNearCheck049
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

theorem nearEightLargeFirstNearBlock82Head0SplitS5SplitT2 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 842465452428012702013 156608692452209862791167 (extendProducts ([177917354031751407391,383634630657928331263,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear) 156608692452209862791167)).drop 3).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 842465452428012702013 156608692452209862791167 (extendProducts ([177917354031751407391,383634630657928331263,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear) 156608692452209862791167)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock82Head0SplitS5SplitT3 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 842465452428012702013 156608692452209862791167 (extendProducts ([177917354031751407391,383634630657928331263,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear) 156608692452209862791167)).drop 8).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 842465452428012702013 156608692452209862791167 (extendProducts ([177917354031751407391,383634630657928331263,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear) 156608692452209862791167)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock82Head0SplitS5SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 842465452428012702013 156608692452209862791167 (extendProducts ([177917354031751407391,383634630657928331263,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear) 156608692452209862791167)).drop 13).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 842465452428012702013 156608692452209862791167 (extendProducts ([177917354031751407391,383634630657928331263,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear) 156608692452209862791167)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock82Head0SplitS5Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 842465452428012702013 156608692452209862791167 (extendProducts ([177917354031751407391,383634630657928331263,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear) 156608692452209862791167) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock82Head0SplitS5SplitT0
    (all_of_parent_slice (i := 1) (k := 2) nearEightLargeFirstNearBlock82Head0SplitS5SplitT1
    (all_of_parent_slice (i := 3) (k := 5) nearEightLargeFirstNearBlock82Head0SplitS5SplitT2
    (all_of_parent_slice (i := 8) (k := 5) nearEightLargeFirstNearBlock82Head0SplitS5SplitT3
    (nearEightLargeFirstNearBlock82Head0SplitS5SplitTail))))

theorem nearEightLargeFirstNearBlock82Head0SplitS5 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 842465452428012702013 ([177917354031751407391,383634630657928331263,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)).drop 5).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 842465452428012702013 ([177917354031751407391,383634630657928331263,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 842465452428012702013 ([177917354031751407391,383634630657928331263,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)).drop 5).take 1 = [156608692452209862791167])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock82Head0SplitS5Split)

theorem nearEightLargeFirstNearBlock82Head0SplitS6SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 842465452428012702013 165925815675259499577343 (extendProducts ([177917354031751407391,383634630657928331263,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear) 165925815675259499577343)).drop 0).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 842465452428012702013 165925815675259499577343 (extendProducts ([177917354031751407391,383634630657928331263,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear) 165925815675259499577343)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock82Head0SplitS6SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 842465452428012702013 165925815675259499577343 (extendProducts ([177917354031751407391,383634630657928331263,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear) 165925815675259499577343)).drop 5).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 842465452428012702013 165925815675259499577343 (extendProducts ([177917354031751407391,383634630657928331263,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear) 165925815675259499577343)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock82Head0SplitS6SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 842465452428012702013 165925815675259499577343 (extendProducts ([177917354031751407391,383634630657928331263,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear) 165925815675259499577343)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 842465452428012702013 165925815675259499577343 (extendProducts ([177917354031751407391,383634630657928331263,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear) 165925815675259499577343)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock82Head0SplitS6Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 842465452428012702013 165925815675259499577343 (extendProducts ([177917354031751407391,383634630657928331263,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear) 165925815675259499577343) = true := by
  exact all_of_parent_slice (i := 0) (k := 5) nearEightLargeFirstNearBlock82Head0SplitS6SplitT0
    (all_of_parent_slice (i := 5) (k := 4) nearEightLargeFirstNearBlock82Head0SplitS6SplitT1
    (nearEightLargeFirstNearBlock82Head0SplitS6SplitTail))

theorem nearEightLargeFirstNearBlock82Head0SplitS6 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 842465452428012702013 ([177917354031751407391,383634630657928331263,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)).drop 6).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 842465452428012702013 ([177917354031751407391,383634630657928331263,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 842465452428012702013 ([177917354031751407391,383634630657928331263,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)).drop 6).take 1 = [165925815675259499577343])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock82Head0SplitS6Split)

theorem nearEightLargeFirstNearBlock82Head0SplitS7 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 842465452428012702013 ([177917354031751407391,383634630657928331263,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)).drop 7).take 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 842465452428012702013 ([177917354031751407391,383634630657928331263,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock82Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 842465452428012702013 ([177917354031751407391,383634630657928331263,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)).drop 15).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 842465452428012702013 ([177917354031751407391,383634630657928331263,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock82Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (177917354031751407391, 383634630657928331263, 842465452428012702013) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock82Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock82Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock82Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock82Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstNearBlock82Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeFirstNearBlock82Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 1) nearEightLargeFirstNearBlock82Head0SplitS6
    (all_of_parent_slice (i := 7) (k := 8) nearEightLargeFirstNearBlock82Head0SplitS7
    (nearEightLargeFirstNearBlock82Head0SplitTail))))))))

theorem nearEightLargeFirstNearBlock82Head0 :
    ((squareFirstNearHeads82.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads82.drop 0).take 1 = [(177917354031751407391, 383634630657928331263, 842465452428012702013)])
    nearEightLargeFirstNearBlock82Head0Split

theorem nearEightLargeFirstNearBlock82Tail :
    (squareFirstNearHeads82.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock82 :
    squareFirstNearHeads82.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock82Head0
    (nearEightLargeFirstNearBlock82Tail)

theorem nearEightLargeFirstNearBlock83Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 921302829984080986111 9803234355525965987071 (extendProducts ([177917354031751407391,383634630657928331263,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear) 9803234355525965987071)).drop 0).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 921302829984080986111 9803234355525965987071 (extendProducts ([177917354031751407391,383634630657928331263,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear) 9803234355525965987071)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
