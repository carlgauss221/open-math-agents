import Erdos1052Z11NearEightLargeFirstNearCheck107Part00
import Erdos1052Z11NearEightLargeFirstNearCheck107Part01
import Erdos1052Z11NearEightLargeFirstNearCheck106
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

theorem nearEightLargeFirstNearBlock167Head0SplitS9 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 648147725985517666303 ([222800780807521697791,383634630657928331263,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)).drop 9).take 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 648147725985517666303 ([222800780807521697791,383634630657928331263,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock167Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 648147725985517666303 ([222800780807521697791,383634630657928331263,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)).drop 16).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 648147725985517666303 ([222800780807521697791,383634630657928331263,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock167Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (222800780807521697791, 383634630657928331263, 648147725985517666303) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock167Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock167Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock167Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock167Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstNearBlock167Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeFirstNearBlock167Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 1) nearEightLargeFirstNearBlock167Head0SplitS6
    (all_of_parent_slice (i := 7) (k := 1) nearEightLargeFirstNearBlock167Head0SplitS7
    (all_of_parent_slice (i := 8) (k := 1) nearEightLargeFirstNearBlock167Head0SplitS8
    (all_of_parent_slice (i := 9) (k := 7) nearEightLargeFirstNearBlock167Head0SplitS9
    (nearEightLargeFirstNearBlock167Head0SplitTail))))))))))

theorem nearEightLargeFirstNearBlock167Head0 :
    ((squareFirstNearHeads167.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads167.drop 0).take 1 = [(222800780807521697791, 383634630657928331263, 648147725985517666303)])
    nearEightLargeFirstNearBlock167Head0Split

theorem nearEightLargeFirstNearBlock167Tail :
    (squareFirstNearHeads167.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock167 :
    squareFirstNearHeads167.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock167Head0
    (nearEightLargeFirstNearBlock167Tail)

theorem nearEightLargeFirstNearBlock168Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 842465452428012702013 921302829984080986111 (extendProducts ([222800780807521697791,383634630657928331263,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear) 921302829984080986111)).drop 0).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 842465452428012702013 921302829984080986111 (extendProducts ([222800780807521697791,383634630657928331263,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear) 921302829984080986111)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock168Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 842465452428012702013 921302829984080986111 (extendProducts ([222800780807521697791,383634630657928331263,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear) 921302829984080986111)).drop 2).take 1).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 842465452428012702013 921302829984080986111 (extendProducts ([222800780807521697791,383634630657928331263,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear) 921302829984080986111)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock168Head0SplitS0SplitT2 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 842465452428012702013 921302829984080986111 (extendProducts ([222800780807521697791,383634630657928331263,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear) 921302829984080986111)).drop 3).take 1).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 842465452428012702013 921302829984080986111 (extendProducts ([222800780807521697791,383634630657928331263,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear) 921302829984080986111)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock168Head0SplitS0SplitT3 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 842465452428012702013 921302829984080986111 (extendProducts ([222800780807521697791,383634630657928331263,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear) 921302829984080986111)).drop 4).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 842465452428012702013 921302829984080986111 (extendProducts ([222800780807521697791,383634630657928331263,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear) 921302829984080986111)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
