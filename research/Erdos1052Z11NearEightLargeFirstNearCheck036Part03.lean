import Erdos1052Z11NearEightLargeFirstNearCheck036Part00
import Erdos1052Z11NearEightLargeFirstNearCheck036Part01
import Erdos1052Z11NearEightLargeFirstNearCheck036Part02
import Erdos1052Z11NearEightLargeFirstNearCheck035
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

theorem nearEightLargeFirstNearBlock58Head3 :
    ((squareFirstNearHeads58.drop 3).take 7).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock58Tail :
    (squareFirstNearHeads58.drop 10).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock58 :
    squareFirstNearHeads58.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock58Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock58Head1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock58Head2
    (all_of_parent_slice (i := 3) (k := 7) nearEightLargeFirstNearBlock58Head3
    (nearEightLargeFirstNearBlock58Tail))))

theorem nearEightLargeFirstNearBlock59Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 2190080839788595206463 2450808588881491496767 ([117845041088275939327,2190080839788595206463,2450808588881491496767].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 2190080839788595206463 2450808588881491496767 ([117845041088275939327,2190080839788595206463,2450808588881491496767].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock59Head0SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 2190080839788595206463 2450808588881491496767 ([117845041088275939327,2190080839788595206463,2450808588881491496767].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 2190080839788595206463 2450808588881491496767 ([117845041088275939327,2190080839788595206463,2450808588881491496767].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock59Head0SplitS2SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 2190080839788595206463 2450808588881491496767 19606468684492554823507 (extendProducts ([117845041088275939327,2190080839788595206463,2450808588881491496767].foldl extendProducts nearFifthBaseFirstNear) 19606468684492554823507)).drop 0).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 2190080839788595206463 2450808588881491496767 19606468684492554823507 (extendProducts ([117845041088275939327,2190080839788595206463,2450808588881491496767].foldl extendProducts nearFifthBaseFirstNear) 19606468684492554823507)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock59Head0SplitS2SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 2190080839788595206463 2450808588881491496767 19606468684492554823507 (extendProducts ([117845041088275939327,2190080839788595206463,2450808588881491496767].foldl extendProducts nearFifthBaseFirstNear) 19606468684492554823507)).drop 5).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 2190080839788595206463 2450808588881491496767 19606468684492554823507 (extendProducts ([117845041088275939327,2190080839788595206463,2450808588881491496767].foldl extendProducts nearFifthBaseFirstNear) 19606468684492554823507)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock59Head0SplitS2SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 2190080839788595206463 2450808588881491496767 19606468684492554823507 (extendProducts ([117845041088275939327,2190080839788595206463,2450808588881491496767].foldl extendProducts nearFifthBaseFirstNear) 19606468684492554823507)).drop 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 2190080839788595206463 2450808588881491496767 19606468684492554823507 (extendProducts ([117845041088275939327,2190080839788595206463,2450808588881491496767].foldl extendProducts nearFifthBaseFirstNear) 19606468684492554823507)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock59Head0SplitS2Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 2190080839788595206463 2450808588881491496767 19606468684492554823507 (extendProducts ([117845041088275939327,2190080839788595206463,2450808588881491496767].foldl extendProducts nearFifthBaseFirstNear) 19606468684492554823507) = true := by
  exact all_of_parent_slice (i := 0) (k := 5) nearEightLargeFirstNearBlock59Head0SplitS2SplitT0
    (all_of_parent_slice (i := 5) (k := 3) nearEightLargeFirstNearBlock59Head0SplitS2SplitT1
    (nearEightLargeFirstNearBlock59Head0SplitS2SplitTail))

theorem nearEightLargeFirstNearBlock59Head0SplitS2 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 2190080839788595206463 2450808588881491496767 ([117845041088275939327,2190080839788595206463,2450808588881491496767].foldl extendProducts nearFifthBaseFirstNear)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 2190080839788595206463 2450808588881491496767 ([117845041088275939327,2190080839788595206463,2450808588881491496767].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 2190080839788595206463 2450808588881491496767 ([117845041088275939327,2190080839788595206463,2450808588881491496767].foldl extendProducts nearFifthBaseFirstNear)).drop 2).take 1 = [19606468684492554823507])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock59Head0SplitS2Split)

theorem nearEightLargeFirstNearBlock59Head0SplitS3 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 2190080839788595206463 2450808588881491496767 ([117845041088275939327,2190080839788595206463,2450808588881491496767].foldl extendProducts nearFifthBaseFirstNear)).drop 3).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 2190080839788595206463 2450808588881491496767 ([117845041088275939327,2190080839788595206463,2450808588881491496767].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
