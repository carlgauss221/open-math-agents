import Erdos1052Z11NearEightLargeFirstNearCheck085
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

theorem nearEightLargeFirstNearBlock137Head3 :
    ((squareFirstNearHeads137.drop 3).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock137Head4 :
    ((squareFirstNearHeads137.drop 4).take 5).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock137Tail :
    (squareFirstNearHeads137.drop 9).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock137 :
    squareFirstNearHeads137.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock137Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock137Head1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock137Head2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock137Head3
    (all_of_parent_slice (i := 4) (k := 5) nearEightLargeFirstNearBlock137Head4
    (nearEightLargeFirstNearBlock137Tail)))))

theorem nearEightLargeFirstNearBlock138Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 842465452428012702013 921302829984080986111 ([177917354031751407391,842465452428012702013,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 842465452428012702013 921302829984080986111 ([177917354031751407391,842465452428012702013,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock138Head0SplitS1SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 842465452428012702013 921302829984080986111 942757631008264484863 (extendProducts ([177917354031751407391,842465452428012702013,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear) 942757631008264484863)).drop 0).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 842465452428012702013 921302829984080986111 942757631008264484863 (extendProducts ([177917354031751407391,842465452428012702013,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear) 942757631008264484863)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock138Head0SplitS1SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 842465452428012702013 921302829984080986111 942757631008264484863 (extendProducts ([177917354031751407391,842465452428012702013,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear) 942757631008264484863)).drop 6).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 842465452428012702013 921302829984080986111 942757631008264484863 (extendProducts ([177917354031751407391,842465452428012702013,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear) 942757631008264484863)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock138Head0SplitS1SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 842465452428012702013 921302829984080986111 942757631008264484863 (extendProducts ([177917354031751407391,842465452428012702013,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear) 942757631008264484863)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 842465452428012702013 921302829984080986111 942757631008264484863 (extendProducts ([177917354031751407391,842465452428012702013,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear) 942757631008264484863)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock138Head0SplitS1Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 842465452428012702013 921302829984080986111 942757631008264484863 (extendProducts ([177917354031751407391,842465452428012702013,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear) 942757631008264484863) = true := by
  exact all_of_parent_slice (i := 0) (k := 6) nearEightLargeFirstNearBlock138Head0SplitS1SplitT0
    (all_of_parent_slice (i := 6) (k := 3) nearEightLargeFirstNearBlock138Head0SplitS1SplitT1
    (nearEightLargeFirstNearBlock138Head0SplitS1SplitTail))

theorem nearEightLargeFirstNearBlock138Head0SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 842465452428012702013 921302829984080986111 ([177917354031751407391,842465452428012702013,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 842465452428012702013 921302829984080986111 ([177917354031751407391,842465452428012702013,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 842465452428012702013 921302829984080986111 ([177917354031751407391,842465452428012702013,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 1 = [942757631008264484863])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock138Head0SplitS1Split)

theorem nearEightLargeFirstNearBlock138Head0SplitS2SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 842465452428012702013 921302829984080986111 1371287748987116736511 (extendProducts ([177917354031751407391,842465452428012702013,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear) 1371287748987116736511)).drop 0).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 842465452428012702013 921302829984080986111 1371287748987116736511 (extendProducts ([177917354031751407391,842465452428012702013,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear) 1371287748987116736511)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
