import Erdos1052Z11NearEightLargeFirstNearCheck129Part00
import Erdos1052Z11NearEightLargeFirstNearCheck129Part01
import Erdos1052Z11NearEightLargeFirstNearCheck129Part02
import Erdos1052Z11NearEightLargeFirstNearCheck128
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

theorem nearEightLargeFirstNearBlock201Head4 :
    ((squareFirstNearHeads201.drop 4).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock201Head5 :
    ((squareFirstNearHeads201.drop 5).take 3).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock201Head6 :
    ((squareFirstNearHeads201.drop 8).take 4).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock201Tail :
    (squareFirstNearHeads201.drop 12).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock201 :
    squareFirstNearHeads201.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock201Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock201Head1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock201Head2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock201Head3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstNearBlock201Head4
    (all_of_parent_slice (i := 5) (k := 3) nearEightLargeFirstNearBlock201Head5
    (all_of_parent_slice (i := 8) (k := 4) nearEightLargeFirstNearBlock201Head6
    (nearEightLargeFirstNearBlock201Tail)))))))

theorem nearEightLargeFirstNearBlock202Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 574669824898593973831 1149339649797187947661 ([222800780807521697791,574669824898593973831,1149339649797187947661].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 574669824898593973831 1149339649797187947661 ([222800780807521697791,574669824898593973831,1149339649797187947661].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock202Head0SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 574669824898593973831 1149339649797187947661 ([222800780807521697791,574669824898593973831,1149339649797187947661].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 574669824898593973831 1149339649797187947661 ([222800780807521697791,574669824898593973831,1149339649797187947661].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock202Head0SplitS2 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 574669824898593973831 1149339649797187947661 ([222800780807521697791,574669824898593973831,1149339649797187947661].foldl extendProducts nearFifthBaseFirstNear)).drop 3).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 574669824898593973831 1149339649797187947661 ([222800780807521697791,574669824898593973831,1149339649797187947661].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock202Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 574669824898593973831 1149339649797187947661 ([222800780807521697791,574669824898593973831,1149339649797187947661].foldl extendProducts nearFifthBaseFirstNear)).drop 9).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 574669824898593973831 1149339649797187947661 ([222800780807521697791,574669824898593973831,1149339649797187947661].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock202Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (222800780807521697791, 574669824898593973831, 1149339649797187947661) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock202Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 2) nearEightLargeFirstNearBlock202Head0SplitS1
    (all_of_parent_slice (i := 3) (k := 6) nearEightLargeFirstNearBlock202Head0SplitS2
    (nearEightLargeFirstNearBlock202Head0SplitTail)))

theorem nearEightLargeFirstNearBlock202Head0 :
    ((squareFirstNearHeads202.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads202.drop 0).take 1 = [(222800780807521697791, 574669824898593973831, 1149339649797187947661)])
    nearEightLargeFirstNearBlock202Head0Split


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
