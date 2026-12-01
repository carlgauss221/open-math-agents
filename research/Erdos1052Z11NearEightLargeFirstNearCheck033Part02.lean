import Erdos1052Z11NearEightLargeFirstNearCheck033Part00
import Erdos1052Z11NearEightLargeFirstNearCheck033Part01
import Erdos1052Z11NearEightLargeFirstNearCheck032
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

theorem nearEightLargeFirstNearBlock53Head0SplitS4SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 2450808588881491496767 52312028114205820387327 (extendProducts ([117845041088275939327,1994594657339799240703,2450808588881491496767].foldl extendProducts nearFifthBaseFirstNear) 52312028114205820387327)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 2450808588881491496767 52312028114205820387327 (extendProducts ([117845041088275939327,1994594657339799240703,2450808588881491496767].foldl extendProducts nearFifthBaseFirstNear) 52312028114205820387327)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock53Head0SplitS4SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 2450808588881491496767 52312028114205820387327 (extendProducts ([117845041088275939327,1994594657339799240703,2450808588881491496767].foldl extendProducts nearFifthBaseFirstNear) 52312028114205820387327)).drop 3).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 2450808588881491496767 52312028114205820387327 (extendProducts ([117845041088275939327,1994594657339799240703,2450808588881491496767].foldl extendProducts nearFifthBaseFirstNear) 52312028114205820387327)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock53Head0SplitS4SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 2450808588881491496767 52312028114205820387327 (extendProducts ([117845041088275939327,1994594657339799240703,2450808588881491496767].foldl extendProducts nearFifthBaseFirstNear) 52312028114205820387327)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 2450808588881491496767 52312028114205820387327 (extendProducts ([117845041088275939327,1994594657339799240703,2450808588881491496767].foldl extendProducts nearFifthBaseFirstNear) 52312028114205820387327)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock53Head0SplitS4Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 2450808588881491496767 52312028114205820387327 (extendProducts ([117845041088275939327,1994594657339799240703,2450808588881491496767].foldl extendProducts nearFifthBaseFirstNear) 52312028114205820387327) = true := by
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeFirstNearBlock53Head0SplitS4SplitT0
    (all_of_parent_slice (i := 3) (k := 6) nearEightLargeFirstNearBlock53Head0SplitS4SplitT1
    (nearEightLargeFirstNearBlock53Head0SplitS4SplitTail))

theorem nearEightLargeFirstNearBlock53Head0SplitS4 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 2450808588881491496767 ([117845041088275939327,1994594657339799240703,2450808588881491496767].foldl extendProducts nearFifthBaseFirstNear)).drop 4).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 2450808588881491496767 ([117845041088275939327,1994594657339799240703,2450808588881491496767].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 2450808588881491496767 ([117845041088275939327,1994594657339799240703,2450808588881491496767].foldl extendProducts nearFifthBaseFirstNear)).drop 4).take 1 = [52312028114205820387327])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock53Head0SplitS4Split)

theorem nearEightLargeFirstNearBlock53Head0SplitS5 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 2450808588881491496767 ([117845041088275939327,1994594657339799240703,2450808588881491496767].foldl extendProducts nearFifthBaseFirstNear)).drop 5).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 2450808588881491496767 ([117845041088275939327,1994594657339799240703,2450808588881491496767].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock53Head0SplitS6 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 2450808588881491496767 ([117845041088275939327,1994594657339799240703,2450808588881491496767].foldl extendProducts nearFifthBaseFirstNear)).drop 6).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 2450808588881491496767 ([117845041088275939327,1994594657339799240703,2450808588881491496767].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock53Head0SplitS7 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 2450808588881491496767 ([117845041088275939327,1994594657339799240703,2450808588881491496767].foldl extendProducts nearFifthBaseFirstNear)).drop 9).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 2450808588881491496767 ([117845041088275939327,1994594657339799240703,2450808588881491496767].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock53Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 2450808588881491496767 ([117845041088275939327,1994594657339799240703,2450808588881491496767].foldl extendProducts nearFifthBaseFirstNear)).drop 11).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 2450808588881491496767 ([117845041088275939327,1994594657339799240703,2450808588881491496767].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock53Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (117845041088275939327, 1994594657339799240703, 2450808588881491496767) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock53Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock53Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock53Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock53Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstNearBlock53Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeFirstNearBlock53Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 3) nearEightLargeFirstNearBlock53Head0SplitS6
    (all_of_parent_slice (i := 9) (k := 2) nearEightLargeFirstNearBlock53Head0SplitS7
    (nearEightLargeFirstNearBlock53Head0SplitTail))))))))

theorem nearEightLargeFirstNearBlock53Head0 :
    ((squareFirstNearHeads53.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads53.drop 0).take 1 = [(117845041088275939327, 1994594657339799240703, 2450808588881491496767)])
    nearEightLargeFirstNearBlock53Head0Split

theorem nearEightLargeFirstNearBlock53Tail :
    (squareFirstNearHeads53.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock53 :
    squareFirstNearHeads53.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock53Head0
    (nearEightLargeFirstNearBlock53Tail)

theorem nearEightLargeFirstNearBlock54Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 2721148123422585257983 13479447061990845223993 (extendProducts ([117845041088275939327,1994594657339799240703,2721148123422585257983].foldl extendProducts nearFifthBaseFirstNear) 13479447061990845223993)).drop 0).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1994594657339799240703 2721148123422585257983 13479447061990845223993 (extendProducts ([117845041088275939327,1994594657339799240703,2721148123422585257983].foldl extendProducts nearFifthBaseFirstNear) 13479447061990845223993)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
