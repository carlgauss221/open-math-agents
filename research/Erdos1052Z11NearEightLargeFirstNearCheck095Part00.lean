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

theorem nearEightLargeFirstNearBlock150Head0SplitS4SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 942757631008264484863 2721148123422585257983 (extendProducts ([222800780807521697791,314422407899058274303,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear) 2721148123422585257983)).drop 3).take 7).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 942757631008264484863 2721148123422585257983 (extendProducts ([222800780807521697791,314422407899058274303,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear) 2721148123422585257983)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock150Head0SplitS4SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 942757631008264484863 2721148123422585257983 (extendProducts ([222800780807521697791,314422407899058274303,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear) 2721148123422585257983)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 942757631008264484863 2721148123422585257983 (extendProducts ([222800780807521697791,314422407899058274303,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear) 2721148123422585257983)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock150Head0SplitS4Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 942757631008264484863 2721148123422585257983 (extendProducts ([222800780807521697791,314422407899058274303,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear) 2721148123422585257983) = true := by
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeFirstNearBlock150Head0SplitS4SplitT0
    (all_of_parent_slice (i := 3) (k := 7) nearEightLargeFirstNearBlock150Head0SplitS4SplitT1
    (nearEightLargeFirstNearBlock150Head0SplitS4SplitTail))

theorem nearEightLargeFirstNearBlock150Head0SplitS4 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 942757631008264484863 ([222800780807521697791,314422407899058274303,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)).drop 4).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 942757631008264484863 ([222800780807521697791,314422407899058274303,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 942757631008264484863 ([222800780807521697791,314422407899058274303,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)).drop 4).take 1 = [2721148123422585257983])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock150Head0SplitS4Split)

theorem nearEightLargeFirstNearBlock150Head0SplitS5 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 942757631008264484863 ([222800780807521697791,314422407899058274303,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)).drop 5).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 942757631008264484863 ([222800780807521697791,314422407899058274303,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock150Head0SplitS6 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 942757631008264484863 ([222800780807521697791,314422407899058274303,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)).drop 6).take 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 942757631008264484863 ([222800780807521697791,314422407899058274303,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock150Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 942757631008264484863 ([222800780807521697791,314422407899058274303,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)).drop 14).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 942757631008264484863 ([222800780807521697791,314422407899058274303,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock150Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (222800780807521697791, 314422407899058274303, 942757631008264484863) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock150Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock150Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock150Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock150Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstNearBlock150Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeFirstNearBlock150Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 8) nearEightLargeFirstNearBlock150Head0SplitS6
    (nearEightLargeFirstNearBlock150Head0SplitTail)))))))

theorem nearEightLargeFirstNearBlock150Head0 :
    ((squareFirstNearHeads150.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads150.drop 0).take 1 = [(222800780807521697791, 314422407899058274303, 942757631008264484863)])
    nearEightLargeFirstNearBlock150Head0Split

theorem nearEightLargeFirstNearBlock150Tail :
    (squareFirstNearHeads150.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock150 :
    squareFirstNearHeads150.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock150Head0
    (nearEightLargeFirstNearBlock150Tail)

theorem nearEightLargeFirstNearBlock151Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 1197513616878056488663 1371287748987116736511 (extendProducts ([222800780807521697791,314422407899058274303,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear) 1371287748987116736511)).drop 0).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 1197513616878056488663 1371287748987116736511 (extendProducts ([222800780807521697791,314422407899058274303,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear) 1371287748987116736511)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock151Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 1197513616878056488663 1371287748987116736511 (extendProducts ([222800780807521697791,314422407899058274303,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear) 1371287748987116736511)).drop 5).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 1197513616878056488663 1371287748987116736511 (extendProducts ([222800780807521697791,314422407899058274303,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear) 1371287748987116736511)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock151Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 1197513616878056488663 1371287748987116736511 (extendProducts ([222800780807521697791,314422407899058274303,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear) 1371287748987116736511)).drop 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 1197513616878056488663 1371287748987116736511 (extendProducts ([222800780807521697791,314422407899058274303,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear) 1371287748987116736511)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock151Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 1197513616878056488663 1371287748987116736511 (extendProducts ([222800780807521697791,314422407899058274303,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear) 1371287748987116736511) = true := by
  exact all_of_parent_slice (i := 0) (k := 5) nearEightLargeFirstNearBlock151Head0SplitS0SplitT0
    (all_of_parent_slice (i := 5) (k := 3) nearEightLargeFirstNearBlock151Head0SplitS0SplitT1
    (nearEightLargeFirstNearBlock151Head0SplitS0SplitTail))

theorem nearEightLargeFirstNearBlock151Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 1197513616878056488663 ([222800780807521697791,314422407899058274303,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 1197513616878056488663 ([222800780807521697791,314422407899058274303,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 1197513616878056488663 ([222800780807521697791,314422407899058274303,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1 = [1371287748987116736511])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock151Head0SplitS0Split)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
