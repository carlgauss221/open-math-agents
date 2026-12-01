import Erdos1052Z11NearEightLargeFirstNearCheck120Part00
import Erdos1052Z11NearEightLargeFirstNearCheck120Part01
import Erdos1052Z11NearEightLargeFirstNearCheck120Part02
import Erdos1052Z11NearEightLargeFirstNearCheck119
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

theorem nearEightLargeFirstNearBlock187Head0SplitS9 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 487300670404803166207 648147725985517666303 ([222800780807521697791,487300670404803166207,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)).drop 9).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 487300670404803166207 648147725985517666303 ([222800780807521697791,487300670404803166207,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock187Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 487300670404803166207 648147725985517666303 ([222800780807521697791,487300670404803166207,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)).drop 15).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 487300670404803166207 648147725985517666303 ([222800780807521697791,487300670404803166207,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock187Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (222800780807521697791, 487300670404803166207, 648147725985517666303) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock187Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock187Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock187Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock187Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstNearBlock187Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeFirstNearBlock187Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 1) nearEightLargeFirstNearBlock187Head0SplitS6
    (all_of_parent_slice (i := 7) (k := 1) nearEightLargeFirstNearBlock187Head0SplitS7
    (all_of_parent_slice (i := 8) (k := 1) nearEightLargeFirstNearBlock187Head0SplitS8
    (all_of_parent_slice (i := 9) (k := 6) nearEightLargeFirstNearBlock187Head0SplitS9
    (nearEightLargeFirstNearBlock187Head0SplitTail))))))))))

theorem nearEightLargeFirstNearBlock187Head0 :
    ((squareFirstNearHeads187.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads187.drop 0).take 1 = [(222800780807521697791, 487300670404803166207, 648147725985517666303)])
    nearEightLargeFirstNearBlock187Head0Split

theorem nearEightLargeFirstNearBlock187Tail :
    (squareFirstNearHeads187.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock187 :
    squareFirstNearHeads187.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock187Head0
    (nearEightLargeFirstNearBlock187Tail)

theorem nearEightLargeFirstNearBlock188Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 487300670404803166207 842465452428012702013 935394667426513682431 (extendProducts ([222800780807521697791,487300670404803166207,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear) 935394667426513682431)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 487300670404803166207 842465452428012702013 935394667426513682431 (extendProducts ([222800780807521697791,487300670404803166207,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear) 935394667426513682431)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock188Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 487300670404803166207 842465452428012702013 935394667426513682431 (extendProducts ([222800780807521697791,487300670404803166207,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear) 935394667426513682431)).drop 3).take 7).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 487300670404803166207 842465452428012702013 935394667426513682431 (extendProducts ([222800780807521697791,487300670404803166207,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear) 935394667426513682431)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock188Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 487300670404803166207 842465452428012702013 935394667426513682431 (extendProducts ([222800780807521697791,487300670404803166207,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear) 935394667426513682431)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 487300670404803166207 842465452428012702013 935394667426513682431 (extendProducts ([222800780807521697791,487300670404803166207,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear) 935394667426513682431)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock188Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 487300670404803166207 842465452428012702013 935394667426513682431 (extendProducts ([222800780807521697791,487300670404803166207,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear) 935394667426513682431) = true := by
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeFirstNearBlock188Head0SplitS0SplitT0
    (all_of_parent_slice (i := 3) (k := 7) nearEightLargeFirstNearBlock188Head0SplitS0SplitT1
    (nearEightLargeFirstNearBlock188Head0SplitS0SplitTail))

theorem nearEightLargeFirstNearBlock188Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 487300670404803166207 842465452428012702013 ([222800780807521697791,487300670404803166207,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 487300670404803166207 842465452428012702013 ([222800780807521697791,487300670404803166207,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 487300670404803166207 842465452428012702013 ([222800780807521697791,487300670404803166207,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1 = [935394667426513682431])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock188Head0SplitS0Split)

theorem nearEightLargeFirstNearBlock188Head0SplitS1SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 487300670404803166207 842465452428012702013 942757631008264484863 (extendProducts ([222800780807521697791,487300670404803166207,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear) 942757631008264484863)).drop 0).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 487300670404803166207 842465452428012702013 942757631008264484863 (extendProducts ([222800780807521697791,487300670404803166207,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear) 942757631008264484863)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock188Head0SplitS1SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 487300670404803166207 842465452428012702013 942757631008264484863 (extendProducts ([222800780807521697791,487300670404803166207,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear) 942757631008264484863)).drop 4).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 487300670404803166207 842465452428012702013 942757631008264484863 (extendProducts ([222800780807521697791,487300670404803166207,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear) 942757631008264484863)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock188Head0SplitS1SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 487300670404803166207 842465452428012702013 942757631008264484863 (extendProducts ([222800780807521697791,487300670404803166207,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear) 942757631008264484863)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 487300670404803166207 842465452428012702013 942757631008264484863 (extendProducts ([222800780807521697791,487300670404803166207,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear) 942757631008264484863)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock188Head0SplitS1Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 487300670404803166207 842465452428012702013 942757631008264484863 (extendProducts ([222800780807521697791,487300670404803166207,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear) 942757631008264484863) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeFirstNearBlock188Head0SplitS1SplitT0
    (all_of_parent_slice (i := 4) (k := 6) nearEightLargeFirstNearBlock188Head0SplitS1SplitT1
    (nearEightLargeFirstNearBlock188Head0SplitS1SplitTail))

theorem nearEightLargeFirstNearBlock188Head0SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 487300670404803166207 842465452428012702013 ([222800780807521697791,487300670404803166207,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 487300670404803166207 842465452428012702013 ([222800780807521697791,487300670404803166207,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 487300670404803166207 842465452428012702013 ([222800780807521697791,487300670404803166207,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 1 = [942757631008264484863])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock188Head0SplitS1Split)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
