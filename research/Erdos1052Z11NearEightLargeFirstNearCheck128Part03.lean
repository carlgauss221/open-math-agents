import Erdos1052Z11NearEightLargeFirstNearCheck128Part00
import Erdos1052Z11NearEightLargeFirstNearCheck128Part01
import Erdos1052Z11NearEightLargeFirstNearCheck128Part02
import Erdos1052Z11NearEightLargeFirstNearCheck127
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

theorem nearEightLargeFirstNearBlock200Head0SplitS7 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 574669824898593973831 648147725985517666303 ([222800780807521697791,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)).drop 7).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 574669824898593973831 648147725985517666303 ([222800780807521697791,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock200Head0SplitS8SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 574669824898593973831 648147725985517666303 1149339649797187947661 (extendProducts ([222800780807521697791,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 1149339649797187947661)).drop 0).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 574669824898593973831 648147725985517666303 1149339649797187947661 (extendProducts ([222800780807521697791,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 1149339649797187947661)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock200Head0SplitS8SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 574669824898593973831 648147725985517666303 1149339649797187947661 (extendProducts ([222800780807521697791,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 1149339649797187947661)).drop 2).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 574669824898593973831 648147725985517666303 1149339649797187947661 (extendProducts ([222800780807521697791,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 1149339649797187947661)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock200Head0SplitS8SplitT2 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 574669824898593973831 648147725985517666303 1149339649797187947661 (extendProducts ([222800780807521697791,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 1149339649797187947661)).drop 4).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 574669824898593973831 648147725985517666303 1149339649797187947661 (extendProducts ([222800780807521697791,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 1149339649797187947661)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock200Head0SplitS8SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 574669824898593973831 648147725985517666303 1149339649797187947661 (extendProducts ([222800780807521697791,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 1149339649797187947661)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 574669824898593973831 648147725985517666303 1149339649797187947661 (extendProducts ([222800780807521697791,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 1149339649797187947661)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock200Head0SplitS8Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 574669824898593973831 648147725985517666303 1149339649797187947661 (extendProducts ([222800780807521697791,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 1149339649797187947661) = true := by
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeFirstNearBlock200Head0SplitS8SplitT0
    (all_of_parent_slice (i := 2) (k := 2) nearEightLargeFirstNearBlock200Head0SplitS8SplitT1
    (all_of_parent_slice (i := 4) (k := 6) nearEightLargeFirstNearBlock200Head0SplitS8SplitT2
    (nearEightLargeFirstNearBlock200Head0SplitS8SplitTail)))

theorem nearEightLargeFirstNearBlock200Head0SplitS8 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 574669824898593973831 648147725985517666303 ([222800780807521697791,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)).drop 12).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 574669824898593973831 648147725985517666303 ([222800780807521697791,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 574669824898593973831 648147725985517666303 ([222800780807521697791,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)).drop 12).take 1 = [1149339649797187947661])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock200Head0SplitS8Split)

theorem nearEightLargeFirstNearBlock200Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 574669824898593973831 648147725985517666303 ([222800780807521697791,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)).drop 13).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 574669824898593973831 648147725985517666303 ([222800780807521697791,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock200Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (222800780807521697791, 574669824898593973831, 648147725985517666303) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock200Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock200Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock200Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock200Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstNearBlock200Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeFirstNearBlock200Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 1) nearEightLargeFirstNearBlock200Head0SplitS6
    (all_of_parent_slice (i := 7) (k := 5) nearEightLargeFirstNearBlock200Head0SplitS7
    (all_of_parent_slice (i := 12) (k := 1) nearEightLargeFirstNearBlock200Head0SplitS8
    (nearEightLargeFirstNearBlock200Head0SplitTail)))))))))

theorem nearEightLargeFirstNearBlock200Head0 :
    ((squareFirstNearHeads200.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads200.drop 0).take 1 = [(222800780807521697791, 574669824898593973831, 648147725985517666303)])
    nearEightLargeFirstNearBlock200Head0Split

theorem nearEightLargeFirstNearBlock200Tail :
    (squareFirstNearHeads200.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock200 :
    squareFirstNearHeads200.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock200Head0
    (nearEightLargeFirstNearBlock200Tail)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
