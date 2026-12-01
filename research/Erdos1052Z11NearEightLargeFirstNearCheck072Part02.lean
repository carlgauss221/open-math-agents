import Erdos1052Z11NearEightLargeFirstNearCheck072Part00
import Erdos1052Z11NearEightLargeFirstNearCheck072Part01
import Erdos1052Z11NearEightLargeFirstNearCheck071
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

theorem nearEightLargeFirstNearBlock116Head1SplitS2SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 498650091216252698623 1371287748987116736511 1684930904856882839551 (extendProducts ([177917354031751407391,498650091216252698623,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear) 1684930904856882839551)).drop 5).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 498650091216252698623 1371287748987116736511 1684930904856882839551 (extendProducts ([177917354031751407391,498650091216252698623,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear) 1684930904856882839551)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock116Head1SplitS2SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 498650091216252698623 1371287748987116736511 1684930904856882839551 (extendProducts ([177917354031751407391,498650091216252698623,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear) 1684930904856882839551)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 498650091216252698623 1371287748987116736511 1684930904856882839551 (extendProducts ([177917354031751407391,498650091216252698623,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear) 1684930904856882839551)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock116Head1SplitS2Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 498650091216252698623 1371287748987116736511 1684930904856882839551 (extendProducts ([177917354031751407391,498650091216252698623,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear) 1684930904856882839551) = true := by
  exact all_of_parent_slice (i := 0) (k := 5) nearEightLargeFirstNearBlock116Head1SplitS2SplitT0
    (all_of_parent_slice (i := 5) (k := 4) nearEightLargeFirstNearBlock116Head1SplitS2SplitT1
    (nearEightLargeFirstNearBlock116Head1SplitS2SplitTail))

theorem nearEightLargeFirstNearBlock116Head1SplitS2 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 498650091216252698623 1371287748987116736511 ([177917354031751407391,498650091216252698623,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 498650091216252698623 1371287748987116736511 ([177917354031751407391,498650091216252698623,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 498650091216252698623 1371287748987116736511 ([177917354031751407391,498650091216252698623,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear)).drop 2).take 1 = [1684930904856882839551])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock116Head1SplitS2Split)

theorem nearEightLargeFirstNearBlock116Head1SplitS3SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 498650091216252698623 1371287748987116736511 1729323243444820508671 (extendProducts ([177917354031751407391,498650091216252698623,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear) 1729323243444820508671)).drop 0).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 498650091216252698623 1371287748987116736511 1729323243444820508671 (extendProducts ([177917354031751407391,498650091216252698623,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear) 1729323243444820508671)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock116Head1SplitS3SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 498650091216252698623 1371287748987116736511 1729323243444820508671 (extendProducts ([177917354031751407391,498650091216252698623,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear) 1729323243444820508671)).drop 6).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 498650091216252698623 1371287748987116736511 1729323243444820508671 (extendProducts ([177917354031751407391,498650091216252698623,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear) 1729323243444820508671)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock116Head1SplitS3SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 498650091216252698623 1371287748987116736511 1729323243444820508671 (extendProducts ([177917354031751407391,498650091216252698623,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear) 1729323243444820508671)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 498650091216252698623 1371287748987116736511 1729323243444820508671 (extendProducts ([177917354031751407391,498650091216252698623,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear) 1729323243444820508671)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock116Head1SplitS3Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 498650091216252698623 1371287748987116736511 1729323243444820508671 (extendProducts ([177917354031751407391,498650091216252698623,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear) 1729323243444820508671) = true := by
  exact all_of_parent_slice (i := 0) (k := 6) nearEightLargeFirstNearBlock116Head1SplitS3SplitT0
    (all_of_parent_slice (i := 6) (k := 3) nearEightLargeFirstNearBlock116Head1SplitS3SplitT1
    (nearEightLargeFirstNearBlock116Head1SplitS3SplitTail))

theorem nearEightLargeFirstNearBlock116Head1SplitS3 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 498650091216252698623 1371287748987116736511 ([177917354031751407391,498650091216252698623,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear)).drop 3).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 498650091216252698623 1371287748987116736511 ([177917354031751407391,498650091216252698623,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 498650091216252698623 1371287748987116736511 ([177917354031751407391,498650091216252698623,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear)).drop 3).take 1 = [1729323243444820508671])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock116Head1SplitS3Split)

theorem nearEightLargeFirstNearBlock116Head1SplitS4 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 498650091216252698623 1371287748987116736511 ([177917354031751407391,498650091216252698623,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear)).drop 4).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 498650091216252698623 1371287748987116736511 ([177917354031751407391,498650091216252698623,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock116Head1SplitS5 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 498650091216252698623 1371287748987116736511 ([177917354031751407391,498650091216252698623,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear)).drop 5).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 498650091216252698623 1371287748987116736511 ([177917354031751407391,498650091216252698623,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock116Head1SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 498650091216252698623 1371287748987116736511 ([177917354031751407391,498650091216252698623,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear)).drop 11).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 498650091216252698623 1371287748987116736511 ([177917354031751407391,498650091216252698623,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock116Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (177917354031751407391, 498650091216252698623, 1371287748987116736511) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock116Head1SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock116Head1SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock116Head1SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock116Head1SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstNearBlock116Head1SplitS4
    (all_of_parent_slice (i := 5) (k := 6) nearEightLargeFirstNearBlock116Head1SplitS5
    (nearEightLargeFirstNearBlock116Head1SplitTail))))))

theorem nearEightLargeFirstNearBlock116Head1 :
    ((squareFirstNearHeads116.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads116.drop 1).take 1 = [(177917354031751407391, 498650091216252698623, 1371287748987116736511)])
    nearEightLargeFirstNearBlock116Head1Split

theorem nearEightLargeFirstNearBlock116Tail :
    (squareFirstNearHeads116.drop 2).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock116 :
    squareFirstNearHeads116.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock116Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock116Head1
    (nearEightLargeFirstNearBlock116Tail))

theorem nearEightLargeFirstNearBlock117Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 498650091216252698623 1534538522631621049663 1545350439897193424527 (extendProducts ([177917354031751407391,498650091216252698623,1534538522631621049663].foldl extendProducts nearFifthBaseFirstNear) 1545350439897193424527)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 498650091216252698623 1534538522631621049663 1545350439897193424527 (extendProducts ([177917354031751407391,498650091216252698623,1534538522631621049663].foldl extendProducts nearFifthBaseFirstNear) 1545350439897193424527)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
