import Erdos1052Z11NearEightLargeFirstNearCheck149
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

theorem nearEightLargeFirstNearBlock235Head0SplitS3SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 574669824898593973831 942757631008264484863 (extendProducts ([342821937246779184127,383634630657928331263,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 942757631008264484863)).drop 0).take 7).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 574669824898593973831 942757631008264484863 (extendProducts ([342821937246779184127,383634630657928331263,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 942757631008264484863)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock235Head0SplitS3SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 574669824898593973831 942757631008264484863 (extendProducts ([342821937246779184127,383634630657928331263,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 942757631008264484863)).drop 7).take 1).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 574669824898593973831 942757631008264484863 (extendProducts ([342821937246779184127,383634630657928331263,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 942757631008264484863)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock235Head0SplitS3SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 574669824898593973831 942757631008264484863 (extendProducts ([342821937246779184127,383634630657928331263,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 942757631008264484863)).drop 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 574669824898593973831 942757631008264484863 (extendProducts ([342821937246779184127,383634630657928331263,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 942757631008264484863)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock235Head0SplitS3Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 574669824898593973831 942757631008264484863 (extendProducts ([342821937246779184127,383634630657928331263,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 942757631008264484863) = true := by
  exact all_of_parent_slice (i := 0) (k := 7) nearEightLargeFirstNearBlock235Head0SplitS3SplitT0
    (all_of_parent_slice (i := 7) (k := 1) nearEightLargeFirstNearBlock235Head0SplitS3SplitT1
    (nearEightLargeFirstNearBlock235Head0SplitS3SplitTail))

theorem nearEightLargeFirstNearBlock235Head0SplitS3 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 574669824898593973831 ([342821937246779184127,383634630657928331263,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)).drop 3).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 574669824898593973831 ([342821937246779184127,383634630657928331263,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 574669824898593973831 ([342821937246779184127,383634630657928331263,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)).drop 3).take 1 = [942757631008264484863])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock235Head0SplitS3Split)

theorem nearEightLargeFirstNearBlock235Head0SplitS4 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 574669824898593973831 ([342821937246779184127,383634630657928331263,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)).drop 4).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 574669824898593973831 ([342821937246779184127,383634630657928331263,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock235Head0SplitS5 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 574669824898593973831 ([342821937246779184127,383634630657928331263,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)).drop 6).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 574669824898593973831 ([342821937246779184127,383634630657928331263,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock235Head0SplitS6SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 574669824898593973831 1149339649797187947661 (extendProducts ([342821937246779184127,383634630657928331263,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 1149339649797187947661)).drop 0).take 7).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 574669824898593973831 1149339649797187947661 (extendProducts ([342821937246779184127,383634630657928331263,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 1149339649797187947661)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock235Head0SplitS6SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 574669824898593973831 1149339649797187947661 (extendProducts ([342821937246779184127,383634630657928331263,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 1149339649797187947661)).drop 7).take 1).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 574669824898593973831 1149339649797187947661 (extendProducts ([342821937246779184127,383634630657928331263,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 1149339649797187947661)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock235Head0SplitS6SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 574669824898593973831 1149339649797187947661 (extendProducts ([342821937246779184127,383634630657928331263,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 1149339649797187947661)).drop 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 574669824898593973831 1149339649797187947661 (extendProducts ([342821937246779184127,383634630657928331263,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 1149339649797187947661)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock235Head0SplitS6Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 574669824898593973831 1149339649797187947661 (extendProducts ([342821937246779184127,383634630657928331263,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 1149339649797187947661) = true := by
  exact all_of_parent_slice (i := 0) (k := 7) nearEightLargeFirstNearBlock235Head0SplitS6SplitT0
    (all_of_parent_slice (i := 7) (k := 1) nearEightLargeFirstNearBlock235Head0SplitS6SplitT1
    (nearEightLargeFirstNearBlock235Head0SplitS6SplitTail))

theorem nearEightLargeFirstNearBlock235Head0SplitS6 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 574669824898593973831 ([342821937246779184127,383634630657928331263,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)).drop 12).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 574669824898593973831 ([342821937246779184127,383634630657928331263,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 574669824898593973831 ([342821937246779184127,383634630657928331263,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)).drop 12).take 1 = [1149339649797187947661])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock235Head0SplitS6Split)

theorem nearEightLargeFirstNearBlock235Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 574669824898593973831 ([342821937246779184127,383634630657928331263,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)).drop 13).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 574669824898593973831 ([342821937246779184127,383634630657928331263,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock235Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (342821937246779184127, 383634630657928331263, 574669824898593973831) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock235Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock235Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock235Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock235Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 2) nearEightLargeFirstNearBlock235Head0SplitS4
    (all_of_parent_slice (i := 6) (k := 6) nearEightLargeFirstNearBlock235Head0SplitS5
    (all_of_parent_slice (i := 12) (k := 1) nearEightLargeFirstNearBlock235Head0SplitS6
    (nearEightLargeFirstNearBlock235Head0SplitTail)))))))

theorem nearEightLargeFirstNearBlock235Head0 :
    ((squareFirstNearHeads235.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads235.drop 0).take 1 = [(342821937246779184127, 383634630657928331263, 574669824898593973831)])
    nearEightLargeFirstNearBlock235Head0Split

theorem nearEightLargeFirstNearBlock235Tail :
    (squareFirstNearHeads235.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock235 :
    squareFirstNearHeads235.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock235Head0
    (nearEightLargeFirstNearBlock235Tail)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
