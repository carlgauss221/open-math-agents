import Erdos1052Z11NearEightLargeFirstNearCheck087Part00
import Erdos1052Z11NearEightLargeFirstNearCheck086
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

theorem nearEightLargeFirstNearBlock139Head1SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 842465452428012702013 1197513616878056488663 ([177917354031751407391,842465452428012702013,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 842465452428012702013 1197513616878056488663 ([177917354031751407391,842465452428012702013,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock139Head1SplitS2 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 842465452428012702013 1197513616878056488663 ([177917354031751407391,842465452428012702013,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear)).drop 3).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 842465452428012702013 1197513616878056488663 ([177917354031751407391,842465452428012702013,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock139Head1SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 842465452428012702013 1197513616878056488663 ([177917354031751407391,842465452428012702013,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear)).drop 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 842465452428012702013 1197513616878056488663 ([177917354031751407391,842465452428012702013,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock139Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (177917354031751407391, 842465452428012702013, 1197513616878056488663) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock139Head1SplitS0
    (all_of_parent_slice (i := 1) (k := 2) nearEightLargeFirstNearBlock139Head1SplitS1
    (all_of_parent_slice (i := 3) (k := 5) nearEightLargeFirstNearBlock139Head1SplitS2
    (nearEightLargeFirstNearBlock139Head1SplitTail)))

theorem nearEightLargeFirstNearBlock139Head1 :
    ((squareFirstNearHeads139.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads139.drop 1).take 1 = [(177917354031751407391, 842465452428012702013, 1197513616878056488663)])
    nearEightLargeFirstNearBlock139Head1Split

theorem nearEightLargeFirstNearBlock139Head2SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 842465452428012702013 1371287748987116736511 ([177917354031751407391,842465452428012702013,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 842465452428012702013 1371287748987116736511 ([177917354031751407391,842465452428012702013,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock139Head2SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 842465452428012702013 1371287748987116736511 ([177917354031751407391,842465452428012702013,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 842465452428012702013 1371287748987116736511 ([177917354031751407391,842465452428012702013,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock139Head2SplitS2 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 842465452428012702013 1371287748987116736511 ([177917354031751407391,842465452428012702013,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear)).drop 2).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 842465452428012702013 1371287748987116736511 ([177917354031751407391,842465452428012702013,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock139Head2SplitS3 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 842465452428012702013 1371287748987116736511 ([177917354031751407391,842465452428012702013,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear)).drop 5).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 842465452428012702013 1371287748987116736511 ([177917354031751407391,842465452428012702013,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock139Head2SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 842465452428012702013 1371287748987116736511 ([177917354031751407391,842465452428012702013,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear)).drop 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 842465452428012702013 1371287748987116736511 ([177917354031751407391,842465452428012702013,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock139Head2Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (177917354031751407391, 842465452428012702013, 1371287748987116736511) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock139Head2SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock139Head2SplitS1
    (all_of_parent_slice (i := 2) (k := 3) nearEightLargeFirstNearBlock139Head2SplitS2
    (all_of_parent_slice (i := 5) (k := 3) nearEightLargeFirstNearBlock139Head2SplitS3
    (nearEightLargeFirstNearBlock139Head2SplitTail))))

theorem nearEightLargeFirstNearBlock139Head2 :
    ((squareFirstNearHeads139.drop 2).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads139.drop 2).take 1 = [(177917354031751407391, 842465452428012702013, 1371287748987116736511)])
    nearEightLargeFirstNearBlock139Head2Split


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
