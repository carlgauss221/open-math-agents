import Erdos1052Z11NearEightLargeFirstNearCheck110Part00
import Erdos1052Z11NearEightLargeFirstNearCheck109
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

theorem nearEightLargeFirstNearBlock170Head0SplitS7 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 935394667426513682431 ([222800780807521697791,383634630657928331263,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)).drop 7).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 935394667426513682431 ([222800780807521697791,383634630657928331263,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock170Head0SplitS8 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 935394667426513682431 ([222800780807521697791,383634630657928331263,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)).drop 8).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 935394667426513682431 ([222800780807521697791,383634630657928331263,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock170Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 935394667426513682431 ([222800780807521697791,383634630657928331263,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)).drop 13).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 935394667426513682431 ([222800780807521697791,383634630657928331263,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock170Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (222800780807521697791, 383634630657928331263, 935394667426513682431) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock170Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock170Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock170Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock170Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstNearBlock170Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeFirstNearBlock170Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 1) nearEightLargeFirstNearBlock170Head0SplitS6
    (all_of_parent_slice (i := 7) (k := 1) nearEightLargeFirstNearBlock170Head0SplitS7
    (all_of_parent_slice (i := 8) (k := 5) nearEightLargeFirstNearBlock170Head0SplitS8
    (nearEightLargeFirstNearBlock170Head0SplitTail)))))))))

theorem nearEightLargeFirstNearBlock170Head0 :
    ((squareFirstNearHeads170.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads170.drop 0).take 1 = [(222800780807521697791, 383634630657928331263, 935394667426513682431)])
    nearEightLargeFirstNearBlock170Head0Split

theorem nearEightLargeFirstNearBlock170Tail :
    (squareFirstNearHeads170.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock170 :
    squareFirstNearHeads170.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock170Head0
    (nearEightLargeFirstNearBlock170Tail)

theorem nearEightLargeFirstNearBlock171Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 942757631008264484863 1197513616878056488663 (extendProducts ([222800780807521697791,383634630657928331263,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear) 1197513616878056488663)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 942757631008264484863 1197513616878056488663 (extendProducts ([222800780807521697791,383634630657928331263,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear) 1197513616878056488663)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock171Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 942757631008264484863 1197513616878056488663 (extendProducts ([222800780807521697791,383634630657928331263,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear) 1197513616878056488663)).drop 3).take 7).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 942757631008264484863 1197513616878056488663 (extendProducts ([222800780807521697791,383634630657928331263,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear) 1197513616878056488663)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock171Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 942757631008264484863 1197513616878056488663 (extendProducts ([222800780807521697791,383634630657928331263,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear) 1197513616878056488663)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 942757631008264484863 1197513616878056488663 (extendProducts ([222800780807521697791,383634630657928331263,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear) 1197513616878056488663)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock171Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 942757631008264484863 1197513616878056488663 (extendProducts ([222800780807521697791,383634630657928331263,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear) 1197513616878056488663) = true := by
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeFirstNearBlock171Head0SplitS0SplitT0
    (all_of_parent_slice (i := 3) (k := 7) nearEightLargeFirstNearBlock171Head0SplitS0SplitT1
    (nearEightLargeFirstNearBlock171Head0SplitS0SplitTail))

theorem nearEightLargeFirstNearBlock171Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 942757631008264484863 ([222800780807521697791,383634630657928331263,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 942757631008264484863 ([222800780807521697791,383634630657928331263,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 942757631008264484863 ([222800780807521697791,383634630657928331263,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1 = [1197513616878056488663])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock171Head0SplitS0Split)

theorem nearEightLargeFirstNearBlock171Head0SplitS1SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 942757631008264484863 1371287748987116736511 (extendProducts ([222800780807521697791,383634630657928331263,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear) 1371287748987116736511)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 942757631008264484863 1371287748987116736511 (extendProducts ([222800780807521697791,383634630657928331263,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear) 1371287748987116736511)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
