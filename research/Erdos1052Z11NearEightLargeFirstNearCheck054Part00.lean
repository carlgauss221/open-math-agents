import Erdos1052Z11NearEightLargeFirstNearCheck053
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

theorem nearEightLargeFirstNearBlock85Head0SplitS7SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 942757631008264484863 18505519322966204489971 (extendProducts ([177917354031751407391,383634630657928331263,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear) 18505519322966204489971)).drop 0).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 942757631008264484863 18505519322966204489971 (extendProducts ([177917354031751407391,383634630657928331263,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear) 18505519322966204489971)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock85Head0SplitS7SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 942757631008264484863 18505519322966204489971 (extendProducts ([177917354031751407391,383634630657928331263,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear) 18505519322966204489971)).drop 4).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 942757631008264484863 18505519322966204489971 (extendProducts ([177917354031751407391,383634630657928331263,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear) 18505519322966204489971)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock85Head0SplitS7SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 942757631008264484863 18505519322966204489971 (extendProducts ([177917354031751407391,383634630657928331263,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear) 18505519322966204489971)).drop 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 942757631008264484863 18505519322966204489971 (extendProducts ([177917354031751407391,383634630657928331263,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear) 18505519322966204489971)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock85Head0SplitS7Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 942757631008264484863 18505519322966204489971 (extendProducts ([177917354031751407391,383634630657928331263,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear) 18505519322966204489971) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeFirstNearBlock85Head0SplitS7SplitT0
    (all_of_parent_slice (i := 4) (k := 4) nearEightLargeFirstNearBlock85Head0SplitS7SplitT1
    (nearEightLargeFirstNearBlock85Head0SplitS7SplitTail))

theorem nearEightLargeFirstNearBlock85Head0SplitS7 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 942757631008264484863 ([177917354031751407391,383634630657928331263,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)).drop 7).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 942757631008264484863 ([177917354031751407391,383634630657928331263,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 942757631008264484863 ([177917354031751407391,383634630657928331263,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)).drop 7).take 1 = [18505519322966204489971])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock85Head0SplitS7Split)

theorem nearEightLargeFirstNearBlock85Head0SplitS8 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 942757631008264484863 ([177917354031751407391,383634630657928331263,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)).drop 8).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 942757631008264484863 ([177917354031751407391,383634630657928331263,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock85Head0SplitS9 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 942757631008264484863 ([177917354031751407391,383634630657928331263,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)).drop 9).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 942757631008264484863 ([177917354031751407391,383634630657928331263,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock85Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 942757631008264484863 ([177917354031751407391,383634630657928331263,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)).drop 15).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 942757631008264484863 ([177917354031751407391,383634630657928331263,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock85Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (177917354031751407391, 383634630657928331263, 942757631008264484863) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock85Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock85Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock85Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock85Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstNearBlock85Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeFirstNearBlock85Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 1) nearEightLargeFirstNearBlock85Head0SplitS6
    (all_of_parent_slice (i := 7) (k := 1) nearEightLargeFirstNearBlock85Head0SplitS7
    (all_of_parent_slice (i := 8) (k := 1) nearEightLargeFirstNearBlock85Head0SplitS8
    (all_of_parent_slice (i := 9) (k := 6) nearEightLargeFirstNearBlock85Head0SplitS9
    (nearEightLargeFirstNearBlock85Head0SplitTail))))))))))

theorem nearEightLargeFirstNearBlock85Head0 :
    ((squareFirstNearHeads85.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads85.drop 0).take 1 = [(177917354031751407391, 383634630657928331263, 942757631008264484863)])
    nearEightLargeFirstNearBlock85Head0Split

theorem nearEightLargeFirstNearBlock85Tail :
    (squareFirstNearHeads85.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock85 :
    squareFirstNearHeads85.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock85Head0
    (nearEightLargeFirstNearBlock85Tail)

theorem nearEightLargeFirstNearBlock86Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 1197513616878056488663 3011361496229313396223 (extendProducts ([177917354031751407391,383634630657928331263,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear) 3011361496229313396223)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 1197513616878056488663 3011361496229313396223 (extendProducts ([177917354031751407391,383634630657928331263,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear) 3011361496229313396223)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
