import Erdos1052Z11NearEightLargeFirstNearCheck158Part00
import Erdos1052Z11NearEightLargeFirstNearCheck158Part01
import Erdos1052Z11NearEightLargeFirstNearCheck158Part02
import Erdos1052Z11NearEightLargeFirstNearCheck157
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

theorem nearEightLargeFirstNearBlock248Head0SplitS5 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 383634630657928331263 421232720687428272127 574669824898593973831 ([383634630657928331263,421232720687428272127,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)).drop 6).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 421232720687428272127 574669824898593973831 ([383634630657928331263,421232720687428272127,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock248Head0SplitS6 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 383634630657928331263 421232720687428272127 574669824898593973831 ([383634630657928331263,421232720687428272127,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)).drop 12).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 421232720687428272127 574669824898593973831 ([383634630657928331263,421232720687428272127,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock248Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 383634630657928331263 421232720687428272127 574669824898593973831 ([383634630657928331263,421232720687428272127,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)).drop 13).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 421232720687428272127 574669824898593973831 ([383634630657928331263,421232720687428272127,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock248Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (383634630657928331263, 421232720687428272127, 574669824898593973831) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock248Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock248Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock248Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock248Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 2) nearEightLargeFirstNearBlock248Head0SplitS4
    (all_of_parent_slice (i := 6) (k := 6) nearEightLargeFirstNearBlock248Head0SplitS5
    (all_of_parent_slice (i := 12) (k := 1) nearEightLargeFirstNearBlock248Head0SplitS6
    (nearEightLargeFirstNearBlock248Head0SplitTail)))))))

theorem nearEightLargeFirstNearBlock248Head0 :
    ((squareFirstNearHeads248.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads248.drop 0).take 1 = [(383634630657928331263, 421232720687428272127, 574669824898593973831)])
    nearEightLargeFirstNearBlock248Head0Split

theorem nearEightLargeFirstNearBlock248Tail :
    (squareFirstNearHeads248.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock248 :
    squareFirstNearHeads248.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock248Head0
    (nearEightLargeFirstNearBlock248Tail)

theorem nearEightLargeFirstNearBlock249Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 383634630657928331263 421232720687428272127 648147725985517666303 842465452428012702013 (extendProducts ([383634630657928331263,421232720687428272127,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 842465452428012702013)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 421232720687428272127 648147725985517666303 842465452428012702013 (extendProducts ([383634630657928331263,421232720687428272127,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 842465452428012702013)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock249Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 383634630657928331263 421232720687428272127 648147725985517666303 842465452428012702013 (extendProducts ([383634630657928331263,421232720687428272127,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 842465452428012702013)).drop 3).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 421232720687428272127 648147725985517666303 842465452428012702013 (extendProducts ([383634630657928331263,421232720687428272127,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 842465452428012702013)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock249Head0SplitS0SplitT2 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 383634630657928331263 421232720687428272127 648147725985517666303 842465452428012702013 (extendProducts ([383634630657928331263,421232720687428272127,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 842465452428012702013)).drop 8).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 421232720687428272127 648147725985517666303 842465452428012702013 (extendProducts ([383634630657928331263,421232720687428272127,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 842465452428012702013)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock249Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 383634630657928331263 421232720687428272127 648147725985517666303 842465452428012702013 (extendProducts ([383634630657928331263,421232720687428272127,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 842465452428012702013)).drop 12).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 421232720687428272127 648147725985517666303 842465452428012702013 (extendProducts ([383634630657928331263,421232720687428272127,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 842465452428012702013)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock249Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 421232720687428272127 648147725985517666303 842465452428012702013 (extendProducts ([383634630657928331263,421232720687428272127,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 842465452428012702013) = true := by
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeFirstNearBlock249Head0SplitS0SplitT0
    (all_of_parent_slice (i := 3) (k := 5) nearEightLargeFirstNearBlock249Head0SplitS0SplitT1
    (all_of_parent_slice (i := 8) (k := 4) nearEightLargeFirstNearBlock249Head0SplitS0SplitT2
    (nearEightLargeFirstNearBlock249Head0SplitS0SplitTail)))

theorem nearEightLargeFirstNearBlock249Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 383634630657928331263 421232720687428272127 648147725985517666303 ([383634630657928331263,421232720687428272127,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 421232720687428272127 648147725985517666303 ([383634630657928331263,421232720687428272127,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 383634630657928331263 421232720687428272127 648147725985517666303 ([383634630657928331263,421232720687428272127,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1 = [842465452428012702013])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock249Head0SplitS0Split)

theorem nearEightLargeFirstNearBlock249Head0SplitS1SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 383634630657928331263 421232720687428272127 648147725985517666303 921302829984080986111 (extendProducts ([383634630657928331263,421232720687428272127,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 921302829984080986111)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 421232720687428272127 648147725985517666303 921302829984080986111 (extendProducts ([383634630657928331263,421232720687428272127,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 921302829984080986111)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
