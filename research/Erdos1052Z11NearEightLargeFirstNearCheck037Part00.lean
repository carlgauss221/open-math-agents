import Erdos1052Z11NearEightLargeFirstNearCheck036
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

theorem nearEightLargeFirstNearBlock59Head0SplitS5SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 2190080839788595206463 2450808588881491496767 17520646718308761651703 (extendProducts ([117845041088275939327,2190080839788595206463,2450808588881491496767].foldl extendProducts nearFifthBaseFirstNear) 17520646718308761651703)).drop 0).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 2190080839788595206463 2450808588881491496767 17520646718308761651703 (extendProducts ([117845041088275939327,2190080839788595206463,2450808588881491496767].foldl extendProducts nearFifthBaseFirstNear) 17520646718308761651703)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock59Head0SplitS5SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 2190080839788595206463 2450808588881491496767 17520646718308761651703 (extendProducts ([117845041088275939327,2190080839788595206463,2450808588881491496767].foldl extendProducts nearFifthBaseFirstNear) 17520646718308761651703)).drop 4).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 2190080839788595206463 2450808588881491496767 17520646718308761651703 (extendProducts ([117845041088275939327,2190080839788595206463,2450808588881491496767].foldl extendProducts nearFifthBaseFirstNear) 17520646718308761651703)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock59Head0SplitS5SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 2190080839788595206463 2450808588881491496767 17520646718308761651703 (extendProducts ([117845041088275939327,2190080839788595206463,2450808588881491496767].foldl extendProducts nearFifthBaseFirstNear) 17520646718308761651703)).drop 7).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 2190080839788595206463 2450808588881491496767 17520646718308761651703 (extendProducts ([117845041088275939327,2190080839788595206463,2450808588881491496767].foldl extendProducts nearFifthBaseFirstNear) 17520646718308761651703)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock59Head0SplitS5Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 2190080839788595206463 2450808588881491496767 17520646718308761651703 (extendProducts ([117845041088275939327,2190080839788595206463,2450808588881491496767].foldl extendProducts nearFifthBaseFirstNear) 17520646718308761651703) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeFirstNearBlock59Head0SplitS5SplitT0
    (all_of_parent_slice (i := 4) (k := 3) nearEightLargeFirstNearBlock59Head0SplitS5SplitT1
    (nearEightLargeFirstNearBlock59Head0SplitS5SplitTail))

theorem nearEightLargeFirstNearBlock59Head0SplitS5 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 2190080839788595206463 2450808588881491496767 ([117845041088275939327,2190080839788595206463,2450808588881491496767].foldl extendProducts nearFifthBaseFirstNear)).drop 10).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 2190080839788595206463 2450808588881491496767 ([117845041088275939327,2190080839788595206463,2450808588881491496767].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 2190080839788595206463 2450808588881491496767 ([117845041088275939327,2190080839788595206463,2450808588881491496767].foldl extendProducts nearFifthBaseFirstNear)).drop 10).take 1 = [17520646718308761651703])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock59Head0SplitS5Split)

theorem nearEightLargeFirstNearBlock59Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 2190080839788595206463 2450808588881491496767 ([117845041088275939327,2190080839788595206463,2450808588881491496767].foldl extendProducts nearFifthBaseFirstNear)).drop 11).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 2190080839788595206463 2450808588881491496767 ([117845041088275939327,2190080839788595206463,2450808588881491496767].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock59Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (117845041088275939327, 2190080839788595206463, 2450808588881491496767) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock59Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock59Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock59Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock59Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 6) nearEightLargeFirstNearBlock59Head0SplitS4
    (all_of_parent_slice (i := 10) (k := 1) nearEightLargeFirstNearBlock59Head0SplitS5
    (nearEightLargeFirstNearBlock59Head0SplitTail))))))

theorem nearEightLargeFirstNearBlock59Head0 :
    ((squareFirstNearHeads59.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads59.drop 0).take 1 = [(117845041088275939327, 2190080839788595206463, 2450808588881491496767)])
    nearEightLargeFirstNearBlock59Head0Split

theorem nearEightLargeFirstNearBlock59Tail :
    (squareFirstNearHeads59.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock59 :
    squareFirstNearHeads59.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock59Head0
    (nearEightLargeFirstNearBlock59Tail)

theorem nearEightLargeFirstNearBlock60Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 2190080839788595206463 2721148123422585257983 8439961874473915773151 (extendProducts ([117845041088275939327,2190080839788595206463,2721148123422585257983].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 2190080839788595206463 2721148123422585257983 8439961874473915773151 (extendProducts ([117845041088275939327,2190080839788595206463,2721148123422585257983].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock60Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 2190080839788595206463 2721148123422585257983 8439961874473915773151 (extendProducts ([117845041088275939327,2190080839788595206463,2721148123422585257983].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151)).drop 3).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 2190080839788595206463 2721148123422585257983 8439961874473915773151 (extendProducts ([117845041088275939327,2190080839788595206463,2721148123422585257983].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock60Head0SplitS0SplitT2 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 2190080839788595206463 2721148123422585257983 8439961874473915773151 (extendProducts ([117845041088275939327,2190080839788595206463,2721148123422585257983].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151)).drop 6).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 2190080839788595206463 2721148123422585257983 8439961874473915773151 (extendProducts ([117845041088275939327,2190080839788595206463,2721148123422585257983].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock60Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 2190080839788595206463 2721148123422585257983 8439961874473915773151 (extendProducts ([117845041088275939327,2190080839788595206463,2721148123422585257983].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151)).drop 12).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 2190080839788595206463 2721148123422585257983 8439961874473915773151 (extendProducts ([117845041088275939327,2190080839788595206463,2721148123422585257983].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock60Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 2190080839788595206463 2721148123422585257983 8439961874473915773151 (extendProducts ([117845041088275939327,2190080839788595206463,2721148123422585257983].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151) = true := by
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeFirstNearBlock60Head0SplitS0SplitT0
    (all_of_parent_slice (i := 3) (k := 3) nearEightLargeFirstNearBlock60Head0SplitS0SplitT1
    (all_of_parent_slice (i := 6) (k := 6) nearEightLargeFirstNearBlock60Head0SplitS0SplitT2
    (nearEightLargeFirstNearBlock60Head0SplitS0SplitTail)))

theorem nearEightLargeFirstNearBlock60Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 2190080839788595206463 2721148123422585257983 ([117845041088275939327,2190080839788595206463,2721148123422585257983].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 2190080839788595206463 2721148123422585257983 ([117845041088275939327,2190080839788595206463,2721148123422585257983].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 2190080839788595206463 2721148123422585257983 ([117845041088275939327,2190080839788595206463,2721148123422585257983].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1 = [8439961874473915773151])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock60Head0SplitS0Split)

theorem nearEightLargeFirstNearBlock60Head0SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 2190080839788595206463 2721148123422585257983 ([117845041088275939327,2190080839788595206463,2721148123422585257983].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 2190080839788595206463 2721148123422585257983 ([117845041088275939327,2190080839788595206463,2721148123422585257983].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
