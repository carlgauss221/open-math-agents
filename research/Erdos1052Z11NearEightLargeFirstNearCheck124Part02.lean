import Erdos1052Z11NearEightLargeFirstNearCheck124Part00
import Erdos1052Z11NearEightLargeFirstNearCheck124Part01
import Erdos1052Z11NearEightLargeFirstNearCheck123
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

theorem nearEightLargeFirstNearBlock193Head1SplitS2SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 498650091216252698623 935394667426513682431 1371287748987116736511 (extendProducts ([222800780807521697791,498650091216252698623,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear) 1371287748987116736511)).drop 0).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 498650091216252698623 935394667426513682431 1371287748987116736511 (extendProducts ([222800780807521697791,498650091216252698623,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear) 1371287748987116736511)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock193Head1SplitS2SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 498650091216252698623 935394667426513682431 1371287748987116736511 (extendProducts ([222800780807521697791,498650091216252698623,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear) 1371287748987116736511)).drop 6).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 498650091216252698623 935394667426513682431 1371287748987116736511 (extendProducts ([222800780807521697791,498650091216252698623,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear) 1371287748987116736511)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock193Head1SplitS2SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 498650091216252698623 935394667426513682431 1371287748987116736511 (extendProducts ([222800780807521697791,498650091216252698623,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear) 1371287748987116736511)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 498650091216252698623 935394667426513682431 1371287748987116736511 (extendProducts ([222800780807521697791,498650091216252698623,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear) 1371287748987116736511)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock193Head1SplitS2Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 498650091216252698623 935394667426513682431 1371287748987116736511 (extendProducts ([222800780807521697791,498650091216252698623,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear) 1371287748987116736511) = true := by
  exact all_of_parent_slice (i := 0) (k := 6) nearEightLargeFirstNearBlock193Head1SplitS2SplitT0
    (all_of_parent_slice (i := 6) (k := 3) nearEightLargeFirstNearBlock193Head1SplitS2SplitT1
    (nearEightLargeFirstNearBlock193Head1SplitS2SplitTail))

theorem nearEightLargeFirstNearBlock193Head1SplitS2 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 498650091216252698623 935394667426513682431 ([222800780807521697791,498650091216252698623,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 498650091216252698623 935394667426513682431 ([222800780807521697791,498650091216252698623,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 498650091216252698623 935394667426513682431 ([222800780807521697791,498650091216252698623,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)).drop 2).take 1 = [1371287748987116736511])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock193Head1SplitS2Split)

theorem nearEightLargeFirstNearBlock193Head1SplitS3 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 498650091216252698623 935394667426513682431 ([222800780807521697791,498650091216252698623,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)).drop 3).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 498650091216252698623 935394667426513682431 ([222800780807521697791,498650091216252698623,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock193Head1SplitS4 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 498650091216252698623 935394667426513682431 ([222800780807521697791,498650091216252698623,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)).drop 4).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 498650091216252698623 935394667426513682431 ([222800780807521697791,498650091216252698623,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock193Head1SplitS5 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 498650091216252698623 935394667426513682431 ([222800780807521697791,498650091216252698623,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)).drop 7).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 498650091216252698623 935394667426513682431 ([222800780807521697791,498650091216252698623,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock193Head1SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 498650091216252698623 935394667426513682431 ([222800780807521697791,498650091216252698623,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)).drop 10).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 498650091216252698623 935394667426513682431 ([222800780807521697791,498650091216252698623,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock193Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (222800780807521697791, 498650091216252698623, 935394667426513682431) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock193Head1SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock193Head1SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock193Head1SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock193Head1SplitS3
    (all_of_parent_slice (i := 4) (k := 3) nearEightLargeFirstNearBlock193Head1SplitS4
    (all_of_parent_slice (i := 7) (k := 3) nearEightLargeFirstNearBlock193Head1SplitS5
    (nearEightLargeFirstNearBlock193Head1SplitTail))))))

theorem nearEightLargeFirstNearBlock193Head1 :
    ((squareFirstNearHeads193.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads193.drop 1).take 1 = [(222800780807521697791, 498650091216252698623, 935394667426513682431)])
    nearEightLargeFirstNearBlock193Head1Split

theorem nearEightLargeFirstNearBlock193Tail :
    (squareFirstNearHeads193.drop 2).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock193 :
    squareFirstNearHeads193.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock193Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock193Head1
    (nearEightLargeFirstNearBlock193Tail))

theorem nearEightLargeFirstNearBlock194Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 498650091216252698623 942757631008264484863 ([222800780807521697791,498650091216252698623,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 498650091216252698623 942757631008264484863 ([222800780807521697791,498650091216252698623,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
