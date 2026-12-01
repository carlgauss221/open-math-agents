import Erdos1052Z11NearEightLargeFirstNearCheck117Part00
import Erdos1052Z11NearEightLargeFirstNearCheck117Part01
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

theorem nearEightLargeFirstNearBlock182Head1SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 421232720687428272127 1197513616878056488663 1371287748987116736511 (extendProducts ([222800780807521697791,421232720687428272127,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear) 1371287748987116736511)).drop 0).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 421232720687428272127 1197513616878056488663 1371287748987116736511 (extendProducts ([222800780807521697791,421232720687428272127,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear) 1371287748987116736511)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock182Head1SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 421232720687428272127 1197513616878056488663 1371287748987116736511 (extendProducts ([222800780807521697791,421232720687428272127,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear) 1371287748987116736511)).drop 5).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 421232720687428272127 1197513616878056488663 1371287748987116736511 (extendProducts ([222800780807521697791,421232720687428272127,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear) 1371287748987116736511)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock182Head1SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 421232720687428272127 1197513616878056488663 1371287748987116736511 (extendProducts ([222800780807521697791,421232720687428272127,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear) 1371287748987116736511)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 421232720687428272127 1197513616878056488663 1371287748987116736511 (extendProducts ([222800780807521697791,421232720687428272127,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear) 1371287748987116736511)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock182Head1SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 421232720687428272127 1197513616878056488663 1371287748987116736511 (extendProducts ([222800780807521697791,421232720687428272127,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear) 1371287748987116736511) = true := by
  exact all_of_parent_slice (i := 0) (k := 5) nearEightLargeFirstNearBlock182Head1SplitS0SplitT0
    (all_of_parent_slice (i := 5) (k := 4) nearEightLargeFirstNearBlock182Head1SplitS0SplitT1
    (nearEightLargeFirstNearBlock182Head1SplitS0SplitTail))

theorem nearEightLargeFirstNearBlock182Head1SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 421232720687428272127 1197513616878056488663 ([222800780807521697791,421232720687428272127,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 421232720687428272127 1197513616878056488663 ([222800780807521697791,421232720687428272127,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 421232720687428272127 1197513616878056488663 ([222800780807521697791,421232720687428272127,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1 = [1371287748987116736511])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock182Head1SplitS0Split)

theorem nearEightLargeFirstNearBlock182Head1SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 421232720687428272127 1197513616878056488663 ([222800780807521697791,421232720687428272127,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 421232720687428272127 1197513616878056488663 ([222800780807521697791,421232720687428272127,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock182Head1SplitS2 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 421232720687428272127 1197513616878056488663 ([222800780807521697791,421232720687428272127,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 421232720687428272127 1197513616878056488663 ([222800780807521697791,421232720687428272127,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock182Head1SplitS3 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 421232720687428272127 1197513616878056488663 ([222800780807521697791,421232720687428272127,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear)).drop 3).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 421232720687428272127 1197513616878056488663 ([222800780807521697791,421232720687428272127,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock182Head1SplitS4 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 421232720687428272127 1197513616878056488663 ([222800780807521697791,421232720687428272127,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear)).drop 6).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 421232720687428272127 1197513616878056488663 ([222800780807521697791,421232720687428272127,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock182Head1SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 421232720687428272127 1197513616878056488663 ([222800780807521697791,421232720687428272127,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear)).drop 9).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 421232720687428272127 1197513616878056488663 ([222800780807521697791,421232720687428272127,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock182Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (222800780807521697791, 421232720687428272127, 1197513616878056488663) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock182Head1SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock182Head1SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock182Head1SplitS2
    (all_of_parent_slice (i := 3) (k := 3) nearEightLargeFirstNearBlock182Head1SplitS3
    (all_of_parent_slice (i := 6) (k := 3) nearEightLargeFirstNearBlock182Head1SplitS4
    (nearEightLargeFirstNearBlock182Head1SplitTail)))))

theorem nearEightLargeFirstNearBlock182Head1 :
    ((squareFirstNearHeads182.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads182.drop 1).take 1 = [(222800780807521697791, 421232720687428272127, 1197513616878056488663)])
    nearEightLargeFirstNearBlock182Head1Split

theorem nearEightLargeFirstNearBlock182Tail :
    (squareFirstNearHeads182.drop 2).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock182 :
    squareFirstNearHeads182.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock182Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock182Head1
    (nearEightLargeFirstNearBlock182Tail))


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
