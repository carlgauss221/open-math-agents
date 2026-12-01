import Erdos1052Z11NearEightLargeFirstNearCheck094Part00
import Erdos1052Z11NearEightLargeFirstNearCheck093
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

theorem nearEightLargeFirstNearBlock149Head0SplitS3SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 935394667426513682431 2190080839788595206463 (extendProducts ([222800780807521697791,314422407899058274303,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear) 2190080839788595206463)).drop 0).take 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 935394667426513682431 2190080839788595206463 (extendProducts ([222800780807521697791,314422407899058274303,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear) 2190080839788595206463)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock149Head0SplitS3SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 935394667426513682431 2190080839788595206463 (extendProducts ([222800780807521697791,314422407899058274303,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear) 2190080839788595206463)).drop 8).take 1).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 935394667426513682431 2190080839788595206463 (extendProducts ([222800780807521697791,314422407899058274303,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear) 2190080839788595206463)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock149Head0SplitS3SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 935394667426513682431 2190080839788595206463 (extendProducts ([222800780807521697791,314422407899058274303,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear) 2190080839788595206463)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 935394667426513682431 2190080839788595206463 (extendProducts ([222800780807521697791,314422407899058274303,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear) 2190080839788595206463)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock149Head0SplitS3Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 935394667426513682431 2190080839788595206463 (extendProducts ([222800780807521697791,314422407899058274303,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear) 2190080839788595206463) = true := by
  exact all_of_parent_slice (i := 0) (k := 8) nearEightLargeFirstNearBlock149Head0SplitS3SplitT0
    (all_of_parent_slice (i := 8) (k := 1) nearEightLargeFirstNearBlock149Head0SplitS3SplitT1
    (nearEightLargeFirstNearBlock149Head0SplitS3SplitTail))

theorem nearEightLargeFirstNearBlock149Head0SplitS3 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 935394667426513682431 ([222800780807521697791,314422407899058274303,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)).drop 3).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 935394667426513682431 ([222800780807521697791,314422407899058274303,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 935394667426513682431 ([222800780807521697791,314422407899058274303,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)).drop 3).take 1 = [2190080839788595206463])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock149Head0SplitS3Split)

theorem nearEightLargeFirstNearBlock149Head0SplitS4SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 935394667426513682431 2450808588881491496767 (extendProducts ([222800780807521697791,314422407899058274303,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear) 2450808588881491496767)).drop 0).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 935394667426513682431 2450808588881491496767 (extendProducts ([222800780807521697791,314422407899058274303,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear) 2450808588881491496767)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock149Head0SplitS4SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 935394667426513682431 2450808588881491496767 (extendProducts ([222800780807521697791,314422407899058274303,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear) 2450808588881491496767)).drop 4).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 935394667426513682431 2450808588881491496767 (extendProducts ([222800780807521697791,314422407899058274303,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear) 2450808588881491496767)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock149Head0SplitS4SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 935394667426513682431 2450808588881491496767 (extendProducts ([222800780807521697791,314422407899058274303,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear) 2450808588881491496767)).drop 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 935394667426513682431 2450808588881491496767 (extendProducts ([222800780807521697791,314422407899058274303,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear) 2450808588881491496767)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock149Head0SplitS4Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 935394667426513682431 2450808588881491496767 (extendProducts ([222800780807521697791,314422407899058274303,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear) 2450808588881491496767) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeFirstNearBlock149Head0SplitS4SplitT0
    (all_of_parent_slice (i := 4) (k := 4) nearEightLargeFirstNearBlock149Head0SplitS4SplitT1
    (nearEightLargeFirstNearBlock149Head0SplitS4SplitTail))

theorem nearEightLargeFirstNearBlock149Head0SplitS4 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 935394667426513682431 ([222800780807521697791,314422407899058274303,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)).drop 4).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 935394667426513682431 ([222800780807521697791,314422407899058274303,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 935394667426513682431 ([222800780807521697791,314422407899058274303,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)).drop 4).take 1 = [2450808588881491496767])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock149Head0SplitS4Split)

theorem nearEightLargeFirstNearBlock149Head0SplitS5 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 935394667426513682431 ([222800780807521697791,314422407899058274303,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)).drop 5).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 935394667426513682431 ([222800780807521697791,314422407899058274303,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock149Head0SplitS6 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 935394667426513682431 ([222800780807521697791,314422407899058274303,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)).drop 7).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 935394667426513682431 ([222800780807521697791,314422407899058274303,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock149Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 935394667426513682431 ([222800780807521697791,314422407899058274303,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)).drop 13).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 935394667426513682431 ([222800780807521697791,314422407899058274303,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock149Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (222800780807521697791, 314422407899058274303, 935394667426513682431) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock149Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock149Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock149Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock149Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstNearBlock149Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 2) nearEightLargeFirstNearBlock149Head0SplitS5
    (all_of_parent_slice (i := 7) (k := 6) nearEightLargeFirstNearBlock149Head0SplitS6
    (nearEightLargeFirstNearBlock149Head0SplitTail)))))))

theorem nearEightLargeFirstNearBlock149Head0 :
    ((squareFirstNearHeads149.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads149.drop 0).take 1 = [(222800780807521697791, 314422407899058274303, 935394667426513682431)])
    nearEightLargeFirstNearBlock149Head0Split

theorem nearEightLargeFirstNearBlock149Tail :
    (squareFirstNearHeads149.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock149 :
    squareFirstNearHeads149.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock149Head0
    (nearEightLargeFirstNearBlock149Tail)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
