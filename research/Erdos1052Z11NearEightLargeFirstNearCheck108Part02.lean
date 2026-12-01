import Erdos1052Z11NearEightLargeFirstNearCheck108Part00
import Erdos1052Z11NearEightLargeFirstNearCheck108Part01
import Erdos1052Z11NearEightLargeFirstNearCheck107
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

theorem nearEightLargeFirstNearBlock168Head0SplitS10 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 842465452428012702013 ([222800780807521697791,383634630657928331263,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)).drop 10).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 842465452428012702013 ([222800780807521697791,383634630657928331263,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock168Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 842465452428012702013 ([222800780807521697791,383634630657928331263,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)).drop 16).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 842465452428012702013 ([222800780807521697791,383634630657928331263,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock168Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (222800780807521697791, 383634630657928331263, 842465452428012702013) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock168Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock168Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock168Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock168Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstNearBlock168Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeFirstNearBlock168Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 1) nearEightLargeFirstNearBlock168Head0SplitS6
    (all_of_parent_slice (i := 7) (k := 1) nearEightLargeFirstNearBlock168Head0SplitS7
    (all_of_parent_slice (i := 8) (k := 1) nearEightLargeFirstNearBlock168Head0SplitS8
    (all_of_parent_slice (i := 9) (k := 1) nearEightLargeFirstNearBlock168Head0SplitS9
    (all_of_parent_slice (i := 10) (k := 6) nearEightLargeFirstNearBlock168Head0SplitS10
    (nearEightLargeFirstNearBlock168Head0SplitTail)))))))))))

theorem nearEightLargeFirstNearBlock168Head0 :
    ((squareFirstNearHeads168.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads168.drop 0).take 1 = [(222800780807521697791, 383634630657928331263, 842465452428012702013)])
    nearEightLargeFirstNearBlock168Head0Split

theorem nearEightLargeFirstNearBlock168Tail :
    (squareFirstNearHeads168.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock168 :
    squareFirstNearHeads168.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock168Head0
    (nearEightLargeFirstNearBlock168Tail)

theorem nearEightLargeFirstNearBlock169Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 921302829984080986111 935394667426513682431 (extendProducts ([222800780807521697791,383634630657928331263,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear) 935394667426513682431)).drop 0).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 921302829984080986111 935394667426513682431 (extendProducts ([222800780807521697791,383634630657928331263,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear) 935394667426513682431)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock169Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 921302829984080986111 935394667426513682431 (extendProducts ([222800780807521697791,383634630657928331263,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear) 935394667426513682431)).drop 2).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 921302829984080986111 935394667426513682431 (extendProducts ([222800780807521697791,383634630657928331263,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear) 935394667426513682431)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock169Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 921302829984080986111 935394667426513682431 (extendProducts ([222800780807521697791,383634630657928331263,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear) 935394667426513682431)).drop 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 921302829984080986111 935394667426513682431 (extendProducts ([222800780807521697791,383634630657928331263,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear) 935394667426513682431)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock169Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 921302829984080986111 935394667426513682431 (extendProducts ([222800780807521697791,383634630657928331263,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear) 935394667426513682431) = true := by
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeFirstNearBlock169Head0SplitS0SplitT0
    (all_of_parent_slice (i := 2) (k := 6) nearEightLargeFirstNearBlock169Head0SplitS0SplitT1
    (nearEightLargeFirstNearBlock169Head0SplitS0SplitTail))

theorem nearEightLargeFirstNearBlock169Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 921302829984080986111 ([222800780807521697791,383634630657928331263,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 921302829984080986111 ([222800780807521697791,383634630657928331263,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 921302829984080986111 ([222800780807521697791,383634630657928331263,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1 = [935394667426513682431])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock169Head0SplitS0Split)

theorem nearEightLargeFirstNearBlock169Head0SplitS1SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 921302829984080986111 942757631008264484863 (extendProducts ([222800780807521697791,383634630657928331263,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear) 942757631008264484863)).drop 0).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 921302829984080986111 942757631008264484863 (extendProducts ([222800780807521697791,383634630657928331263,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear) 942757631008264484863)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock169Head0SplitS1SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 921302829984080986111 942757631008264484863 (extendProducts ([222800780807521697791,383634630657928331263,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear) 942757631008264484863)).drop 2).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 921302829984080986111 942757631008264484863 (extendProducts ([222800780807521697791,383634630657928331263,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear) 942757631008264484863)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
