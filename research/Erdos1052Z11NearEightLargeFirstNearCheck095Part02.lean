import Erdos1052Z11NearEightLargeFirstNearCheck095Part00
import Erdos1052Z11NearEightLargeFirstNearCheck095Part01
import Erdos1052Z11NearEightLargeFirstNearCheck094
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

theorem nearEightLargeFirstNearBlock151Head0SplitS4 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 1197513616878056488663 ([222800780807521697791,314422407899058274303,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear)).drop 4).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 1197513616878056488663 ([222800780807521697791,314422407899058274303,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock151Head0SplitS5 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 1197513616878056488663 ([222800780807521697791,314422407899058274303,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear)).drop 6).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 1197513616878056488663 ([222800780807521697791,314422407899058274303,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock151Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 1197513616878056488663 ([222800780807521697791,314422407899058274303,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear)).drop 9).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 1197513616878056488663 ([222800780807521697791,314422407899058274303,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock151Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (222800780807521697791, 314422407899058274303, 1197513616878056488663) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock151Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock151Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock151Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock151Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 2) nearEightLargeFirstNearBlock151Head0SplitS4
    (all_of_parent_slice (i := 6) (k := 3) nearEightLargeFirstNearBlock151Head0SplitS5
    (nearEightLargeFirstNearBlock151Head0SplitTail))))))

theorem nearEightLargeFirstNearBlock151Head0 :
    ((squareFirstNearHeads151.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads151.drop 0).take 1 = [(222800780807521697791, 314422407899058274303, 1197513616878056488663)])
    nearEightLargeFirstNearBlock151Head0Split

theorem nearEightLargeFirstNearBlock151Tail :
    (squareFirstNearHeads151.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock151 :
    squareFirstNearHeads151.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock151Head0
    (nearEightLargeFirstNearBlock151Tail)

theorem nearEightLargeFirstNearBlock152Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 1371287748987116736511 1534538522631621049663 (extendProducts ([222800780807521697791,314422407899058274303,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear) 1534538522631621049663)).drop 0).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 1371287748987116736511 1534538522631621049663 (extendProducts ([222800780807521697791,314422407899058274303,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear) 1534538522631621049663)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock152Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 1371287748987116736511 1534538522631621049663 (extendProducts ([222800780807521697791,314422407899058274303,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear) 1534538522631621049663)).drop 2).take 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 1371287748987116736511 1534538522631621049663 (extendProducts ([222800780807521697791,314422407899058274303,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear) 1534538522631621049663)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock152Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 1371287748987116736511 1534538522631621049663 (extendProducts ([222800780807521697791,314422407899058274303,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear) 1534538522631621049663)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 1371287748987116736511 1534538522631621049663 (extendProducts ([222800780807521697791,314422407899058274303,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear) 1534538522631621049663)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock152Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 1371287748987116736511 1534538522631621049663 (extendProducts ([222800780807521697791,314422407899058274303,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear) 1534538522631621049663) = true := by
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeFirstNearBlock152Head0SplitS0SplitT0
    (all_of_parent_slice (i := 2) (k := 8) nearEightLargeFirstNearBlock152Head0SplitS0SplitT1
    (nearEightLargeFirstNearBlock152Head0SplitS0SplitTail))

theorem nearEightLargeFirstNearBlock152Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 1371287748987116736511 ([222800780807521697791,314422407899058274303,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 1371287748987116736511 ([222800780807521697791,314422407899058274303,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 1371287748987116736511 ([222800780807521697791,314422407899058274303,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1 = [1534538522631621049663])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock152Head0SplitS0Split)

theorem nearEightLargeFirstNearBlock152Head0SplitS1SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 1371287748987116736511 1684930904856882839551 (extendProducts ([222800780807521697791,314422407899058274303,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear) 1684930904856882839551)).drop 0).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 1371287748987116736511 1684930904856882839551 (extendProducts ([222800780807521697791,314422407899058274303,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear) 1684930904856882839551)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
