import Erdos1052Z11NearEightLargeFirstNearCheck130Part00
import Erdos1052Z11NearEightLargeFirstNearCheck130Part01
import Erdos1052Z11NearEightLargeFirstNearCheck129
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

theorem nearEightLargeFirstNearBlock202Head1SplitS7 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 648147725985517666303 842465452428012702013 ([222800780807521697791,648147725985517666303,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)).drop 8).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 648147725985517666303 842465452428012702013 ([222800780807521697791,648147725985517666303,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock202Head1SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 648147725985517666303 842465452428012702013 ([222800780807521697791,648147725985517666303,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)).drop 13).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 648147725985517666303 842465452428012702013 ([222800780807521697791,648147725985517666303,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock202Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (222800780807521697791, 648147725985517666303, 842465452428012702013) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock202Head1SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock202Head1SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock202Head1SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock202Head1SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstNearBlock202Head1SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeFirstNearBlock202Head1SplitS5
    (all_of_parent_slice (i := 6) (k := 2) nearEightLargeFirstNearBlock202Head1SplitS6
    (all_of_parent_slice (i := 8) (k := 5) nearEightLargeFirstNearBlock202Head1SplitS7
    (nearEightLargeFirstNearBlock202Head1SplitTail))))))))

theorem nearEightLargeFirstNearBlock202Head1 :
    ((squareFirstNearHeads202.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads202.drop 1).take 1 = [(222800780807521697791, 648147725985517666303, 842465452428012702013)])
    nearEightLargeFirstNearBlock202Head1Split

theorem nearEightLargeFirstNearBlock202Tail :
    (squareFirstNearHeads202.drop 2).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock202 :
    squareFirstNearHeads202.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock202Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock202Head1
    (nearEightLargeFirstNearBlock202Tail))

theorem nearEightLargeFirstNearBlock203Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 648147725985517666303 921302829984080986111 935394667426513682431 (extendProducts ([222800780807521697791,648147725985517666303,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear) 935394667426513682431)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 648147725985517666303 921302829984080986111 935394667426513682431 (extendProducts ([222800780807521697791,648147725985517666303,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear) 935394667426513682431)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock203Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 648147725985517666303 921302829984080986111 935394667426513682431 (extendProducts ([222800780807521697791,648147725985517666303,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear) 935394667426513682431)).drop 3).take 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 648147725985517666303 921302829984080986111 935394667426513682431 (extendProducts ([222800780807521697791,648147725985517666303,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear) 935394667426513682431)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock203Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 648147725985517666303 921302829984080986111 935394667426513682431 (extendProducts ([222800780807521697791,648147725985517666303,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear) 935394667426513682431)).drop 12).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 648147725985517666303 921302829984080986111 935394667426513682431 (extendProducts ([222800780807521697791,648147725985517666303,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear) 935394667426513682431)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock203Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 648147725985517666303 921302829984080986111 935394667426513682431 (extendProducts ([222800780807521697791,648147725985517666303,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear) 935394667426513682431) = true := by
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeFirstNearBlock203Head0SplitS0SplitT0
    (all_of_parent_slice (i := 3) (k := 9) nearEightLargeFirstNearBlock203Head0SplitS0SplitT1
    (nearEightLargeFirstNearBlock203Head0SplitS0SplitTail))

theorem nearEightLargeFirstNearBlock203Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 648147725985517666303 921302829984080986111 ([222800780807521697791,648147725985517666303,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 648147725985517666303 921302829984080986111 ([222800780807521697791,648147725985517666303,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 648147725985517666303 921302829984080986111 ([222800780807521697791,648147725985517666303,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1 = [935394667426513682431])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock203Head0SplitS0Split)

theorem nearEightLargeFirstNearBlock203Head0SplitS1SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 648147725985517666303 921302829984080986111 942757631008264484863 (extendProducts ([222800780807521697791,648147725985517666303,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear) 942757631008264484863)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 648147725985517666303 921302829984080986111 942757631008264484863 (extendProducts ([222800780807521697791,648147725985517666303,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear) 942757631008264484863)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock203Head0SplitS1SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 648147725985517666303 921302829984080986111 942757631008264484863 (extendProducts ([222800780807521697791,648147725985517666303,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear) 942757631008264484863)).drop 3).take 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 648147725985517666303 921302829984080986111 942757631008264484863 (extendProducts ([222800780807521697791,648147725985517666303,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear) 942757631008264484863)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock203Head0SplitS1SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 648147725985517666303 921302829984080986111 942757631008264484863 (extendProducts ([222800780807521697791,648147725985517666303,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear) 942757631008264484863)).drop 11).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 648147725985517666303 921302829984080986111 942757631008264484863 (extendProducts ([222800780807521697791,648147725985517666303,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear) 942757631008264484863)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock203Head0SplitS1Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 648147725985517666303 921302829984080986111 942757631008264484863 (extendProducts ([222800780807521697791,648147725985517666303,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear) 942757631008264484863) = true := by
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeFirstNearBlock203Head0SplitS1SplitT0
    (all_of_parent_slice (i := 3) (k := 8) nearEightLargeFirstNearBlock203Head0SplitS1SplitT1
    (nearEightLargeFirstNearBlock203Head0SplitS1SplitTail))

theorem nearEightLargeFirstNearBlock203Head0SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 648147725985517666303 921302829984080986111 ([222800780807521697791,648147725985517666303,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 648147725985517666303 921302829984080986111 ([222800780807521697791,648147725985517666303,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 648147725985517666303 921302829984080986111 ([222800780807521697791,648147725985517666303,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 1 = [942757631008264484863])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock203Head0SplitS1Split)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
