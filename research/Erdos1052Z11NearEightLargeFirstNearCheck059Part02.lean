import Erdos1052Z11NearEightLargeFirstNearCheck059Part00
import Erdos1052Z11NearEightLargeFirstNearCheck059Part01
import Erdos1052Z11NearEightLargeFirstNearCheck058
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

theorem nearEightLargeFirstNearBlock94Head0SplitS2SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 921302829984080986111 4633559988187553595391 (extendProducts ([177917354031751407391,421232720687428272127,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear) 4633559988187553595391)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 921302829984080986111 4633559988187553595391 (extendProducts ([177917354031751407391,421232720687428272127,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear) 4633559988187553595391)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock94Head0SplitS2SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 921302829984080986111 4633559988187553595391 (extendProducts ([177917354031751407391,421232720687428272127,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear) 4633559988187553595391)).drop 3).take 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 921302829984080986111 4633559988187553595391 (extendProducts ([177917354031751407391,421232720687428272127,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear) 4633559988187553595391)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock94Head0SplitS2SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 921302829984080986111 4633559988187553595391 (extendProducts ([177917354031751407391,421232720687428272127,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear) 4633559988187553595391)).drop 11).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 921302829984080986111 4633559988187553595391 (extendProducts ([177917354031751407391,421232720687428272127,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear) 4633559988187553595391)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock94Head0SplitS2Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 921302829984080986111 4633559988187553595391 (extendProducts ([177917354031751407391,421232720687428272127,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear) 4633559988187553595391) = true := by
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeFirstNearBlock94Head0SplitS2SplitT0
    (all_of_parent_slice (i := 3) (k := 8) nearEightLargeFirstNearBlock94Head0SplitS2SplitT1
    (nearEightLargeFirstNearBlock94Head0SplitS2SplitTail))

theorem nearEightLargeFirstNearBlock94Head0SplitS2 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 921302829984080986111 ([177917354031751407391,421232720687428272127,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 921302829984080986111 ([177917354031751407391,421232720687428272127,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 921302829984080986111 ([177917354031751407391,421232720687428272127,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)).drop 2).take 1 = [4633559988187553595391])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock94Head0SplitS2Split)

theorem nearEightLargeFirstNearBlock94Head0SplitS3 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 921302829984080986111 ([177917354031751407391,421232720687428272127,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)).drop 3).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 921302829984080986111 ([177917354031751407391,421232720687428272127,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock94Head0SplitS4 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 921302829984080986111 ([177917354031751407391,421232720687428272127,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)).drop 4).take 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 921302829984080986111 ([177917354031751407391,421232720687428272127,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock94Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 921302829984080986111 ([177917354031751407391,421232720687428272127,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)).drop 11).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 421232720687428272127 921302829984080986111 ([177917354031751407391,421232720687428272127,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock94Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (177917354031751407391, 421232720687428272127, 921302829984080986111) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock94Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock94Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock94Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock94Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 7) nearEightLargeFirstNearBlock94Head0SplitS4
    (nearEightLargeFirstNearBlock94Head0SplitTail)))))

theorem nearEightLargeFirstNearBlock94Head0 :
    ((squareFirstNearHeads94.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads94.drop 0).take 1 = [(177917354031751407391, 421232720687428272127, 921302829984080986111)])
    nearEightLargeFirstNearBlock94Head0Split

theorem nearEightLargeFirstNearBlock94Tail :
    (squareFirstNearHeads94.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock94 :
    squareFirstNearHeads94.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock94Head0
    (nearEightLargeFirstNearBlock94Tail)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
