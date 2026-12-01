import Erdos1052Z11NearEightLargeFirstNearCheck104Part00
import Erdos1052Z11NearEightLargeFirstNearCheck104Part01
import Erdos1052Z11NearEightLargeFirstNearCheck103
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

theorem nearEightLargeFirstNearBlock164Head0SplitS3SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 498650091216252698623 8439961874473915773151 (extendProducts ([222800780807521697791,383634630657928331263,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151)).drop 0).take 7).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 498650091216252698623 8439961874473915773151 (extendProducts ([222800780807521697791,383634630657928331263,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock164Head0SplitS3SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 498650091216252698623 8439961874473915773151 (extendProducts ([222800780807521697791,383634630657928331263,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151)).drop 7).take 1).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 498650091216252698623 8439961874473915773151 (extendProducts ([222800780807521697791,383634630657928331263,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock164Head0SplitS3SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 498650091216252698623 8439961874473915773151 (extendProducts ([222800780807521697791,383634630657928331263,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151)).drop 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 498650091216252698623 8439961874473915773151 (extendProducts ([222800780807521697791,383634630657928331263,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock164Head0SplitS3Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 498650091216252698623 8439961874473915773151 (extendProducts ([222800780807521697791,383634630657928331263,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151) = true := by
  exact all_of_parent_slice (i := 0) (k := 7) nearEightLargeFirstNearBlock164Head0SplitS3SplitT0
    (all_of_parent_slice (i := 7) (k := 1) nearEightLargeFirstNearBlock164Head0SplitS3SplitT1
    (nearEightLargeFirstNearBlock164Head0SplitS3SplitTail))

theorem nearEightLargeFirstNearBlock164Head0SplitS3 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 498650091216252698623 ([222800780807521697791,383634630657928331263,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear)).drop 3).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 498650091216252698623 ([222800780807521697791,383634630657928331263,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 498650091216252698623 ([222800780807521697791,383634630657928331263,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear)).drop 3).take 1 = [8439961874473915773151])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock164Head0SplitS3Split)

theorem nearEightLargeFirstNearBlock164Head0SplitS4 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 498650091216252698623 ([222800780807521697791,383634630657928331263,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear)).drop 4).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 498650091216252698623 ([222800780807521697791,383634630657928331263,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock164Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 498650091216252698623 ([222800780807521697791,383634630657928331263,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear)).drop 10).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 498650091216252698623 ([222800780807521697791,383634630657928331263,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock164Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (222800780807521697791, 383634630657928331263, 498650091216252698623) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock164Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock164Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock164Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock164Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 6) nearEightLargeFirstNearBlock164Head0SplitS4
    (nearEightLargeFirstNearBlock164Head0SplitTail)))))

theorem nearEightLargeFirstNearBlock164Head0 :
    ((squareFirstNearHeads164.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads164.drop 0).take 1 = [(222800780807521697791, 383634630657928331263, 498650091216252698623)])
    nearEightLargeFirstNearBlock164Head0Split

theorem nearEightLargeFirstNearBlock164Tail :
    (squareFirstNearHeads164.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock164 :
    squareFirstNearHeads164.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock164Head0
    (nearEightLargeFirstNearBlock164Tail)

theorem nearEightLargeFirstNearBlock165Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 527497616439822516223 2450808588881491496767 (extendProducts ([222800780807521697791,383634630657928331263,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear) 2450808588881491496767)).drop 0).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 527497616439822516223 2450808588881491496767 (extendProducts ([222800780807521697791,383634630657928331263,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear) 2450808588881491496767)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock165Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 527497616439822516223 2450808588881491496767 (extendProducts ([222800780807521697791,383634630657928331263,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear) 2450808588881491496767)).drop 2).take 1).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 527497616439822516223 2450808588881491496767 (extendProducts ([222800780807521697791,383634630657928331263,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear) 2450808588881491496767)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock165Head0SplitS0SplitT2 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 527497616439822516223 2450808588881491496767 (extendProducts ([222800780807521697791,383634630657928331263,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear) 2450808588881491496767)).drop 3).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 527497616439822516223 2450808588881491496767 (extendProducts ([222800780807521697791,383634630657928331263,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear) 2450808588881491496767)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
