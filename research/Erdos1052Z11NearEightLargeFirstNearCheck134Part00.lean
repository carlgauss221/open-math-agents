import Erdos1052Z11NearEightLargeFirstNearCheck133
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

theorem nearEightLargeFirstNearBlock209Head0SplitS2SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 314422407899058274303 342821937246779184127 421232720687428272127 1684930904856882839551 (extendProducts ([314422407899058274303,342821937246779184127,421232720687428272127].foldl extendProducts nearFifthBaseFirstNear) 1684930904856882839551)).drop 0).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 342821937246779184127 421232720687428272127 1684930904856882839551 (extendProducts ([314422407899058274303,342821937246779184127,421232720687428272127].foldl extendProducts nearFifthBaseFirstNear) 1684930904856882839551)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock209Head0SplitS2SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 314422407899058274303 342821937246779184127 421232720687428272127 1684930904856882839551 (extendProducts ([314422407899058274303,342821937246779184127,421232720687428272127].foldl extendProducts nearFifthBaseFirstNear) 1684930904856882839551)).drop 5).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 342821937246779184127 421232720687428272127 1684930904856882839551 (extendProducts ([314422407899058274303,342821937246779184127,421232720687428272127].foldl extendProducts nearFifthBaseFirstNear) 1684930904856882839551)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock209Head0SplitS2SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 314422407899058274303 342821937246779184127 421232720687428272127 1684930904856882839551 (extendProducts ([314422407899058274303,342821937246779184127,421232720687428272127].foldl extendProducts nearFifthBaseFirstNear) 1684930904856882839551)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 342821937246779184127 421232720687428272127 1684930904856882839551 (extendProducts ([314422407899058274303,342821937246779184127,421232720687428272127].foldl extendProducts nearFifthBaseFirstNear) 1684930904856882839551)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock209Head0SplitS2Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 342821937246779184127 421232720687428272127 1684930904856882839551 (extendProducts ([314422407899058274303,342821937246779184127,421232720687428272127].foldl extendProducts nearFifthBaseFirstNear) 1684930904856882839551) = true := by
  exact all_of_parent_slice (i := 0) (k := 5) nearEightLargeFirstNearBlock209Head0SplitS2SplitT0
    (all_of_parent_slice (i := 5) (k := 5) nearEightLargeFirstNearBlock209Head0SplitS2SplitT1
    (nearEightLargeFirstNearBlock209Head0SplitS2SplitTail))

theorem nearEightLargeFirstNearBlock209Head0SplitS2 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 314422407899058274303 342821937246779184127 421232720687428272127 ([314422407899058274303,342821937246779184127,421232720687428272127].foldl extendProducts nearFifthBaseFirstNear)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 342821937246779184127 421232720687428272127 ([314422407899058274303,342821937246779184127,421232720687428272127].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 314422407899058274303 342821937246779184127 421232720687428272127 ([314422407899058274303,342821937246779184127,421232720687428272127].foldl extendProducts nearFifthBaseFirstNear)).drop 2).take 1 = [1684930904856882839551])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock209Head0SplitS2Split)

theorem nearEightLargeFirstNearBlock209Head0SplitS3SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 314422407899058274303 342821937246779184127 421232720687428272127 1994594657339799240703 (extendProducts ([314422407899058274303,342821937246779184127,421232720687428272127].foldl extendProducts nearFifthBaseFirstNear) 1994594657339799240703)).drop 0).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 342821937246779184127 421232720687428272127 1994594657339799240703 (extendProducts ([314422407899058274303,342821937246779184127,421232720687428272127].foldl extendProducts nearFifthBaseFirstNear) 1994594657339799240703)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock209Head0SplitS3SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 314422407899058274303 342821937246779184127 421232720687428272127 1994594657339799240703 (extendProducts ([314422407899058274303,342821937246779184127,421232720687428272127].foldl extendProducts nearFifthBaseFirstNear) 1994594657339799240703)).drop 5).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 342821937246779184127 421232720687428272127 1994594657339799240703 (extendProducts ([314422407899058274303,342821937246779184127,421232720687428272127].foldl extendProducts nearFifthBaseFirstNear) 1994594657339799240703)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock209Head0SplitS3SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 314422407899058274303 342821937246779184127 421232720687428272127 1994594657339799240703 (extendProducts ([314422407899058274303,342821937246779184127,421232720687428272127].foldl extendProducts nearFifthBaseFirstNear) 1994594657339799240703)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 342821937246779184127 421232720687428272127 1994594657339799240703 (extendProducts ([314422407899058274303,342821937246779184127,421232720687428272127].foldl extendProducts nearFifthBaseFirstNear) 1994594657339799240703)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock209Head0SplitS3Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 342821937246779184127 421232720687428272127 1994594657339799240703 (extendProducts ([314422407899058274303,342821937246779184127,421232720687428272127].foldl extendProducts nearFifthBaseFirstNear) 1994594657339799240703) = true := by
  exact all_of_parent_slice (i := 0) (k := 5) nearEightLargeFirstNearBlock209Head0SplitS3SplitT0
    (all_of_parent_slice (i := 5) (k := 5) nearEightLargeFirstNearBlock209Head0SplitS3SplitT1
    (nearEightLargeFirstNearBlock209Head0SplitS3SplitTail))

theorem nearEightLargeFirstNearBlock209Head0SplitS3 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 314422407899058274303 342821937246779184127 421232720687428272127 ([314422407899058274303,342821937246779184127,421232720687428272127].foldl extendProducts nearFifthBaseFirstNear)).drop 3).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 342821937246779184127 421232720687428272127 ([314422407899058274303,342821937246779184127,421232720687428272127].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 314422407899058274303 342821937246779184127 421232720687428272127 ([314422407899058274303,342821937246779184127,421232720687428272127].foldl extendProducts nearFifthBaseFirstNear)).drop 3).take 1 = [1994594657339799240703])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock209Head0SplitS3Split)

theorem nearEightLargeFirstNearBlock209Head0SplitS4 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 314422407899058274303 342821937246779184127 421232720687428272127 ([314422407899058274303,342821937246779184127,421232720687428272127].foldl extendProducts nearFifthBaseFirstNear)).drop 4).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 342821937246779184127 421232720687428272127 ([314422407899058274303,342821937246779184127,421232720687428272127].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock209Head0SplitS5 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 314422407899058274303 342821937246779184127 421232720687428272127 ([314422407899058274303,342821937246779184127,421232720687428272127].foldl extendProducts nearFifthBaseFirstNear)).drop 5).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 342821937246779184127 421232720687428272127 ([314422407899058274303,342821937246779184127,421232720687428272127].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock209Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 314422407899058274303 342821937246779184127 421232720687428272127 ([314422407899058274303,342821937246779184127,421232720687428272127].foldl extendProducts nearFifthBaseFirstNear)).drop 10).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 342821937246779184127 421232720687428272127 ([314422407899058274303,342821937246779184127,421232720687428272127].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock209Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (314422407899058274303, 342821937246779184127, 421232720687428272127) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock209Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock209Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock209Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock209Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstNearBlock209Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 5) nearEightLargeFirstNearBlock209Head0SplitS5
    (nearEightLargeFirstNearBlock209Head0SplitTail))))))

theorem nearEightLargeFirstNearBlock209Head0 :
    ((squareFirstNearHeads209.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads209.drop 0).take 1 = [(314422407899058274303, 342821937246779184127, 421232720687428272127)])
    nearEightLargeFirstNearBlock209Head0Split

theorem nearEightLargeFirstNearBlock209Tail :
    (squareFirstNearHeads209.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock209 :
    squareFirstNearHeads209.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock209Head0
    (nearEightLargeFirstNearBlock209Tail)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
