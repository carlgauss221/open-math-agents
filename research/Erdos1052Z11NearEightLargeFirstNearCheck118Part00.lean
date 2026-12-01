import Erdos1052Z11NearEightLargeFirstNearCheck117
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

theorem nearEightLargeFirstNearBlock183Head3 :
    ((squareFirstNearHeads183.drop 3).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock183Head4 :
    ((squareFirstNearHeads183.drop 4).take 5).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock183Tail :
    (squareFirstNearHeads183.drop 9).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock183 :
    squareFirstNearHeads183.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock183Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock183Head1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock183Head2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock183Head3
    (all_of_parent_slice (i := 4) (k := 5) nearEightLargeFirstNearBlock183Head4
    (nearEightLargeFirstNearBlock183Tail)))))

theorem nearEightLargeFirstNearBlock184Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 487300670404803166207 498650091216252698623 1371287748987116736511 (extendProducts ([222800780807521697791,487300670404803166207,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 1371287748987116736511)).drop 0).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 487300670404803166207 498650091216252698623 1371287748987116736511 (extendProducts ([222800780807521697791,487300670404803166207,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 1371287748987116736511)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock184Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 487300670404803166207 498650091216252698623 1371287748987116736511 (extendProducts ([222800780807521697791,487300670404803166207,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 1371287748987116736511)).drop 2).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 487300670404803166207 498650091216252698623 1371287748987116736511 (extendProducts ([222800780807521697791,487300670404803166207,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 1371287748987116736511)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock184Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 487300670404803166207 498650091216252698623 1371287748987116736511 (extendProducts ([222800780807521697791,487300670404803166207,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 1371287748987116736511)).drop 7).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 487300670404803166207 498650091216252698623 1371287748987116736511 (extendProducts ([222800780807521697791,487300670404803166207,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 1371287748987116736511)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock184Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 487300670404803166207 498650091216252698623 1371287748987116736511 (extendProducts ([222800780807521697791,487300670404803166207,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 1371287748987116736511) = true := by
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeFirstNearBlock184Head0SplitS0SplitT0
    (all_of_parent_slice (i := 2) (k := 5) nearEightLargeFirstNearBlock184Head0SplitS0SplitT1
    (nearEightLargeFirstNearBlock184Head0SplitS0SplitTail))

theorem nearEightLargeFirstNearBlock184Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 487300670404803166207 498650091216252698623 ([222800780807521697791,487300670404803166207,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 487300670404803166207 498650091216252698623 ([222800780807521697791,487300670404803166207,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 487300670404803166207 498650091216252698623 ([222800780807521697791,487300670404803166207,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1 = [1371287748987116736511])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock184Head0SplitS0Split)

theorem nearEightLargeFirstNearBlock184Head0SplitS1SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 487300670404803166207 498650091216252698623 1534538522631621049663 (extendProducts ([222800780807521697791,487300670404803166207,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 1534538522631621049663)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 487300670404803166207 498650091216252698623 1534538522631621049663 (extendProducts ([222800780807521697791,487300670404803166207,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 1534538522631621049663)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
