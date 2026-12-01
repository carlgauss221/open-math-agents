import Erdos1052Z11NearEightLargeFirstNearCheck120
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

theorem nearEightLargeFirstNearBlock188Head0SplitS4 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 487300670404803166207 842465452428012702013 ([222800780807521697791,487300670404803166207,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)).drop 4).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 487300670404803166207 842465452428012702013 ([222800780807521697791,487300670404803166207,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock188Head0SplitS5 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 487300670404803166207 842465452428012702013 ([222800780807521697791,487300670404803166207,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)).drop 5).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 487300670404803166207 842465452428012702013 ([222800780807521697791,487300670404803166207,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock188Head0SplitS6 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 487300670404803166207 842465452428012702013 ([222800780807521697791,487300670404803166207,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)).drop 6).take 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 487300670404803166207 842465452428012702013 ([222800780807521697791,487300670404803166207,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock188Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 487300670404803166207 842465452428012702013 ([222800780807521697791,487300670404803166207,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)).drop 13).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 487300670404803166207 842465452428012702013 ([222800780807521697791,487300670404803166207,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock188Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (222800780807521697791, 487300670404803166207, 842465452428012702013) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock188Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock188Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock188Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock188Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstNearBlock188Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeFirstNearBlock188Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 7) nearEightLargeFirstNearBlock188Head0SplitS6
    (nearEightLargeFirstNearBlock188Head0SplitTail)))))))

theorem nearEightLargeFirstNearBlock188Head0 :
    ((squareFirstNearHeads188.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads188.drop 0).take 1 = [(222800780807521697791, 487300670404803166207, 842465452428012702013)])
    nearEightLargeFirstNearBlock188Head0Split

theorem nearEightLargeFirstNearBlock188Tail :
    (squareFirstNearHeads188.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock188 :
    squareFirstNearHeads188.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock188Head0
    (nearEightLargeFirstNearBlock188Tail)

theorem nearEightLargeFirstNearBlock189Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 487300670404803166207 935394667426513682431 942757631008264484863 (extendProducts ([222800780807521697791,487300670404803166207,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear) 942757631008264484863)).drop 0).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 487300670404803166207 935394667426513682431 942757631008264484863 (extendProducts ([222800780807521697791,487300670404803166207,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear) 942757631008264484863)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock189Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 487300670404803166207 935394667426513682431 942757631008264484863 (extendProducts ([222800780807521697791,487300670404803166207,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear) 942757631008264484863)).drop 2).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 487300670404803166207 935394667426513682431 942757631008264484863 (extendProducts ([222800780807521697791,487300670404803166207,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear) 942757631008264484863)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock189Head0SplitS0SplitT2 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 487300670404803166207 935394667426513682431 942757631008264484863 (extendProducts ([222800780807521697791,487300670404803166207,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear) 942757631008264484863)).drop 6).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 487300670404803166207 935394667426513682431 942757631008264484863 (extendProducts ([222800780807521697791,487300670404803166207,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear) 942757631008264484863)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock189Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 487300670404803166207 935394667426513682431 942757631008264484863 (extendProducts ([222800780807521697791,487300670404803166207,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear) 942757631008264484863)).drop 11).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 487300670404803166207 935394667426513682431 942757631008264484863 (extendProducts ([222800780807521697791,487300670404803166207,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear) 942757631008264484863)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock189Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 487300670404803166207 935394667426513682431 942757631008264484863 (extendProducts ([222800780807521697791,487300670404803166207,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear) 942757631008264484863) = true := by
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeFirstNearBlock189Head0SplitS0SplitT0
    (all_of_parent_slice (i := 2) (k := 4) nearEightLargeFirstNearBlock189Head0SplitS0SplitT1
    (all_of_parent_slice (i := 6) (k := 5) nearEightLargeFirstNearBlock189Head0SplitS0SplitT2
    (nearEightLargeFirstNearBlock189Head0SplitS0SplitTail)))

theorem nearEightLargeFirstNearBlock189Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 487300670404803166207 935394667426513682431 ([222800780807521697791,487300670404803166207,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 487300670404803166207 935394667426513682431 ([222800780807521697791,487300670404803166207,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 487300670404803166207 935394667426513682431 ([222800780807521697791,487300670404803166207,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1 = [942757631008264484863])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock189Head0SplitS0Split)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
