import Erdos1052Z11NearEightLargeFirstNearCheck042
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

theorem nearEightLargeFirstNearBlock70Head0SplitS5 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 314422407899058274303 2190080839788595206463 ([177917354031751407391,314422407899058274303,2190080839788595206463].foldl extendProducts nearFifthBaseFirstNear)).drop 5).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 314422407899058274303 2190080839788595206463 ([177917354031751407391,314422407899058274303,2190080839788595206463].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock70Head0SplitS6 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 314422407899058274303 2190080839788595206463 ([177917354031751407391,314422407899058274303,2190080839788595206463].foldl extendProducts nearFifthBaseFirstNear)).drop 8).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 314422407899058274303 2190080839788595206463 ([177917354031751407391,314422407899058274303,2190080839788595206463].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock70Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 314422407899058274303 2190080839788595206463 ([177917354031751407391,314422407899058274303,2190080839788595206463].foldl extendProducts nearFifthBaseFirstNear)).drop 13).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 314422407899058274303 2190080839788595206463 ([177917354031751407391,314422407899058274303,2190080839788595206463].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock70Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (177917354031751407391, 314422407899058274303, 2190080839788595206463) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock70Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock70Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock70Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock70Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstNearBlock70Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 3) nearEightLargeFirstNearBlock70Head0SplitS5
    (all_of_parent_slice (i := 8) (k := 5) nearEightLargeFirstNearBlock70Head0SplitS6
    (nearEightLargeFirstNearBlock70Head0SplitTail)))))))

theorem nearEightLargeFirstNearBlock70Head0 :
    ((squareFirstNearHeads70.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads70.drop 0).take 1 = [(177917354031751407391, 314422407899058274303, 2190080839788595206463)])
    nearEightLargeFirstNearBlock70Head0Split

theorem nearEightLargeFirstNearBlock70Tail :
    (squareFirstNearHeads70.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock70 :
    squareFirstNearHeads70.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock70Head0
    (nearEightLargeFirstNearBlock70Tail)

theorem nearEightLargeFirstNearBlock71Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 314422407899058274303 2450808588881491496767 4633559988187553595391 (extendProducts ([177917354031751407391,314422407899058274303,2450808588881491496767].foldl extendProducts nearFifthBaseFirstNear) 4633559988187553595391)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 314422407899058274303 2450808588881491496767 4633559988187553595391 (extendProducts ([177917354031751407391,314422407899058274303,2450808588881491496767].foldl extendProducts nearFifthBaseFirstNear) 4633559988187553595391)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock71Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 314422407899058274303 2450808588881491496767 4633559988187553595391 (extendProducts ([177917354031751407391,314422407899058274303,2450808588881491496767].foldl extendProducts nearFifthBaseFirstNear) 4633559988187553595391)).drop 3).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 314422407899058274303 2450808588881491496767 4633559988187553595391 (extendProducts ([177917354031751407391,314422407899058274303,2450808588881491496767].foldl extendProducts nearFifthBaseFirstNear) 4633559988187553595391)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock71Head0SplitS0SplitT2 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 314422407899058274303 2450808588881491496767 4633559988187553595391 (extendProducts ([177917354031751407391,314422407899058274303,2450808588881491496767].foldl extendProducts nearFifthBaseFirstNear) 4633559988187553595391)).drop 5).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 314422407899058274303 2450808588881491496767 4633559988187553595391 (extendProducts ([177917354031751407391,314422407899058274303,2450808588881491496767].foldl extendProducts nearFifthBaseFirstNear) 4633559988187553595391)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
