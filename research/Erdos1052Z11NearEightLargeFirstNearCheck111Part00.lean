import Erdos1052Z11NearEightLargeFirstNearCheck110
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

theorem nearEightLargeFirstNearBlock171Head0SplitS7 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 942757631008264484863 ([222800780807521697791,383634630657928331263,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)).drop 8).take 4).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 942757631008264484863 ([222800780807521697791,383634630657928331263,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock171Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 942757631008264484863 ([222800780807521697791,383634630657928331263,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)).drop 12).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 942757631008264484863 ([222800780807521697791,383634630657928331263,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock171Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (222800780807521697791, 383634630657928331263, 942757631008264484863) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock171Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock171Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock171Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock171Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstNearBlock171Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeFirstNearBlock171Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 2) nearEightLargeFirstNearBlock171Head0SplitS6
    (all_of_parent_slice (i := 8) (k := 4) nearEightLargeFirstNearBlock171Head0SplitS7
    (nearEightLargeFirstNearBlock171Head0SplitTail))))))))

theorem nearEightLargeFirstNearBlock171Head0 :
    ((squareFirstNearHeads171.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads171.drop 0).take 1 = [(222800780807521697791, 383634630657928331263, 942757631008264484863)])
    nearEightLargeFirstNearBlock171Head0Split

theorem nearEightLargeFirstNearBlock171Tail :
    (squareFirstNearHeads171.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock171 :
    squareFirstNearHeads171.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock171Head0
    (nearEightLargeFirstNearBlock171Tail)

theorem nearEightLargeFirstNearBlock172Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 1197513616878056488663 1371287748987116736511 (extendProducts ([222800780807521697791,383634630657928331263,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear) 1371287748987116736511)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 1197513616878056488663 1371287748987116736511 (extendProducts ([222800780807521697791,383634630657928331263,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear) 1371287748987116736511)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock172Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 1197513616878056488663 1371287748987116736511 (extendProducts ([222800780807521697791,383634630657928331263,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear) 1371287748987116736511)).drop 3).take 7).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 1197513616878056488663 1371287748987116736511 (extendProducts ([222800780807521697791,383634630657928331263,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear) 1371287748987116736511)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock172Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 1197513616878056488663 1371287748987116736511 (extendProducts ([222800780807521697791,383634630657928331263,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear) 1371287748987116736511)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 1197513616878056488663 1371287748987116736511 (extendProducts ([222800780807521697791,383634630657928331263,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear) 1371287748987116736511)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock172Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 1197513616878056488663 1371287748987116736511 (extendProducts ([222800780807521697791,383634630657928331263,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear) 1371287748987116736511) = true := by
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeFirstNearBlock172Head0SplitS0SplitT0
    (all_of_parent_slice (i := 3) (k := 7) nearEightLargeFirstNearBlock172Head0SplitS0SplitT1
    (nearEightLargeFirstNearBlock172Head0SplitS0SplitTail))

theorem nearEightLargeFirstNearBlock172Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 1197513616878056488663 ([222800780807521697791,383634630657928331263,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 1197513616878056488663 ([222800780807521697791,383634630657928331263,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 1197513616878056488663 ([222800780807521697791,383634630657928331263,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1 = [1371287748987116736511])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock172Head0SplitS0Split)

theorem nearEightLargeFirstNearBlock172Head0SplitS1SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 1197513616878056488663 1534538522631621049663 (extendProducts ([222800780807521697791,383634630657928331263,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear) 1534538522631621049663)).drop 0).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 1197513616878056488663 1534538522631621049663 (extendProducts ([222800780807521697791,383634630657928331263,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear) 1534538522631621049663)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock172Head0SplitS1SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 1197513616878056488663 1534538522631621049663 (extendProducts ([222800780807521697791,383634630657928331263,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear) 1534538522631621049663)).drop 4).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 1197513616878056488663 1534538522631621049663 (extendProducts ([222800780807521697791,383634630657928331263,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear) 1534538522631621049663)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock172Head0SplitS1SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 1197513616878056488663 1534538522631621049663 (extendProducts ([222800780807521697791,383634630657928331263,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear) 1534538522631621049663)).drop 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 1197513616878056488663 1534538522631621049663 (extendProducts ([222800780807521697791,383634630657928331263,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear) 1534538522631621049663)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock172Head0SplitS1Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 1197513616878056488663 1534538522631621049663 (extendProducts ([222800780807521697791,383634630657928331263,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear) 1534538522631621049663) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeFirstNearBlock172Head0SplitS1SplitT0
    (all_of_parent_slice (i := 4) (k := 4) nearEightLargeFirstNearBlock172Head0SplitS1SplitT1
    (nearEightLargeFirstNearBlock172Head0SplitS1SplitTail))

theorem nearEightLargeFirstNearBlock172Head0SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 1197513616878056488663 ([222800780807521697791,383634630657928331263,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 1197513616878056488663 ([222800780807521697791,383634630657928331263,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 1197513616878056488663 ([222800780807521697791,383634630657928331263,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 1 = [1534538522631621049663])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock172Head0SplitS1Split)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
