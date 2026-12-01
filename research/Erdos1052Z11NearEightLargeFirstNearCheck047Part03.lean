import Erdos1052Z11NearEightLargeFirstNearCheck047Part00
import Erdos1052Z11NearEightLargeFirstNearCheck047Part01
import Erdos1052Z11NearEightLargeFirstNearCheck047Part02
import Erdos1052Z11NearEightLargeFirstNearCheck046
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

theorem nearEightLargeFirstNearBlock78Head0SplitS3SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 342821937246779184127 1729323243444820508671 8439961874473915773151 (extendProducts ([177917354031751407391,342821937246779184127,1729323243444820508671].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 342821937246779184127 1729323243444820508671 8439961874473915773151 (extendProducts ([177917354031751407391,342821937246779184127,1729323243444820508671].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock78Head0SplitS3SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 342821937246779184127 1729323243444820508671 8439961874473915773151 (extendProducts ([177917354031751407391,342821937246779184127,1729323243444820508671].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151)).drop 3).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 342821937246779184127 1729323243444820508671 8439961874473915773151 (extendProducts ([177917354031751407391,342821937246779184127,1729323243444820508671].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock78Head0SplitS3SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 342821937246779184127 1729323243444820508671 8439961874473915773151 (extendProducts ([177917354031751407391,342821937246779184127,1729323243444820508671].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151)).drop 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 342821937246779184127 1729323243444820508671 8439961874473915773151 (extendProducts ([177917354031751407391,342821937246779184127,1729323243444820508671].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock78Head0SplitS3Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 342821937246779184127 1729323243444820508671 8439961874473915773151 (extendProducts ([177917354031751407391,342821937246779184127,1729323243444820508671].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151) = true := by
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeFirstNearBlock78Head0SplitS3SplitT0
    (all_of_parent_slice (i := 3) (k := 5) nearEightLargeFirstNearBlock78Head0SplitS3SplitT1
    (nearEightLargeFirstNearBlock78Head0SplitS3SplitTail))

theorem nearEightLargeFirstNearBlock78Head0SplitS3 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 342821937246779184127 1729323243444820508671 ([177917354031751407391,342821937246779184127,1729323243444820508671].foldl extendProducts nearFifthBaseFirstNear)).drop 3).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 342821937246779184127 1729323243444820508671 ([177917354031751407391,342821937246779184127,1729323243444820508671].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 342821937246779184127 1729323243444820508671 ([177917354031751407391,342821937246779184127,1729323243444820508671].foldl extendProducts nearFifthBaseFirstNear)).drop 3).take 1 = [8439961874473915773151])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock78Head0SplitS3Split)

theorem nearEightLargeFirstNearBlock78Head0SplitS4 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 342821937246779184127 1729323243444820508671 ([177917354031751407391,342821937246779184127,1729323243444820508671].foldl extendProducts nearFifthBaseFirstNear)).drop 4).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 342821937246779184127 1729323243444820508671 ([177917354031751407391,342821937246779184127,1729323243444820508671].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock78Head0SplitS5 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 342821937246779184127 1729323243444820508671 ([177917354031751407391,342821937246779184127,1729323243444820508671].foldl extendProducts nearFifthBaseFirstNear)).drop 6).take 4).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 342821937246779184127 1729323243444820508671 ([177917354031751407391,342821937246779184127,1729323243444820508671].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock78Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 342821937246779184127 1729323243444820508671 ([177917354031751407391,342821937246779184127,1729323243444820508671].foldl extendProducts nearFifthBaseFirstNear)).drop 10).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 342821937246779184127 1729323243444820508671 ([177917354031751407391,342821937246779184127,1729323243444820508671].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock78Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (177917354031751407391, 342821937246779184127, 1729323243444820508671) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock78Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock78Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock78Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock78Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 2) nearEightLargeFirstNearBlock78Head0SplitS4
    (all_of_parent_slice (i := 6) (k := 4) nearEightLargeFirstNearBlock78Head0SplitS5
    (nearEightLargeFirstNearBlock78Head0SplitTail))))))

theorem nearEightLargeFirstNearBlock78Head0 :
    ((squareFirstNearHeads78.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads78.drop 0).take 1 = [(177917354031751407391, 342821937246779184127, 1729323243444820508671)])
    nearEightLargeFirstNearBlock78Head0Split

theorem nearEightLargeFirstNearBlock78Tail :
    (squareFirstNearHeads78.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock78 :
    squareFirstNearHeads78.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock78Head0
    (nearEightLargeFirstNearBlock78Tail)

theorem nearEightLargeFirstNearBlock79Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 342821937246779184127 1994594657339799240703 2721148123422585257983 (extendProducts ([177917354031751407391,342821937246779184127,1994594657339799240703].foldl extendProducts nearFifthBaseFirstNear) 2721148123422585257983)).drop 0).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 342821937246779184127 1994594657339799240703 2721148123422585257983 (extendProducts ([177917354031751407391,342821937246779184127,1994594657339799240703].foldl extendProducts nearFifthBaseFirstNear) 2721148123422585257983)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
