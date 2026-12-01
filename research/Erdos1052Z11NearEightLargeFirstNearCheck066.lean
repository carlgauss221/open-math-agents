import Erdos1052Z11NearEightLargeFirstNearCheck066Part00
import Erdos1052Z11NearEightLargeFirstNearCheck066Part01
import Erdos1052Z11NearEightLargeFirstNearCheck066Part02
import Erdos1052Z11NearEightLargeFirstNearCheck065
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

theorem nearEightLargeFirstNearBlock108Head0SplitS3SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 1371287748987116736511 1729323243444820508671 (extendProducts ([177917354031751407391,487300670404803166207,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear) 1729323243444820508671)).drop 0).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 1371287748987116736511 1729323243444820508671 (extendProducts ([177917354031751407391,487300670404803166207,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear) 1729323243444820508671)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock108Head0SplitS3SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 1371287748987116736511 1729323243444820508671 (extendProducts ([177917354031751407391,487300670404803166207,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear) 1729323243444820508671)).drop 4).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 1371287748987116736511 1729323243444820508671 (extendProducts ([177917354031751407391,487300670404803166207,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear) 1729323243444820508671)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock108Head0SplitS3SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 1371287748987116736511 1729323243444820508671 (extendProducts ([177917354031751407391,487300670404803166207,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear) 1729323243444820508671)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 1371287748987116736511 1729323243444820508671 (extendProducts ([177917354031751407391,487300670404803166207,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear) 1729323243444820508671)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock108Head0SplitS3Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 1371287748987116736511 1729323243444820508671 (extendProducts ([177917354031751407391,487300670404803166207,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear) 1729323243444820508671) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeFirstNearBlock108Head0SplitS3SplitT0
    (all_of_parent_slice (i := 4) (k := 6) nearEightLargeFirstNearBlock108Head0SplitS3SplitT1
    (nearEightLargeFirstNearBlock108Head0SplitS3SplitTail))

theorem nearEightLargeFirstNearBlock108Head0SplitS3 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 1371287748987116736511 ([177917354031751407391,487300670404803166207,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear)).drop 3).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 1371287748987116736511 ([177917354031751407391,487300670404803166207,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 1371287748987116736511 ([177917354031751407391,487300670404803166207,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear)).drop 3).take 1 = [1729323243444820508671])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock108Head0SplitS3Split)

theorem nearEightLargeFirstNearBlock108Head0SplitS4SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 1371287748987116736511 1994594657339799240703 (extendProducts ([177917354031751407391,487300670404803166207,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear) 1994594657339799240703)).drop 0).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 1371287748987116736511 1994594657339799240703 (extendProducts ([177917354031751407391,487300670404803166207,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear) 1994594657339799240703)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock108Head0SplitS4SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 1371287748987116736511 1994594657339799240703 (extendProducts ([177917354031751407391,487300670404803166207,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear) 1994594657339799240703)).drop 5).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 1371287748987116736511 1994594657339799240703 (extendProducts ([177917354031751407391,487300670404803166207,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear) 1994594657339799240703)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock108Head0SplitS4SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 1371287748987116736511 1994594657339799240703 (extendProducts ([177917354031751407391,487300670404803166207,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear) 1994594657339799240703)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 1371287748987116736511 1994594657339799240703 (extendProducts ([177917354031751407391,487300670404803166207,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear) 1994594657339799240703)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock108Head0SplitS4Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 1371287748987116736511 1994594657339799240703 (extendProducts ([177917354031751407391,487300670404803166207,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear) 1994594657339799240703) = true := by
  exact all_of_parent_slice (i := 0) (k := 5) nearEightLargeFirstNearBlock108Head0SplitS4SplitT0
    (all_of_parent_slice (i := 5) (k := 5) nearEightLargeFirstNearBlock108Head0SplitS4SplitT1
    (nearEightLargeFirstNearBlock108Head0SplitS4SplitTail))

theorem nearEightLargeFirstNearBlock108Head0SplitS4 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 1371287748987116736511 ([177917354031751407391,487300670404803166207,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear)).drop 4).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 1371287748987116736511 ([177917354031751407391,487300670404803166207,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 1371287748987116736511 ([177917354031751407391,487300670404803166207,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear)).drop 4).take 1 = [1994594657339799240703])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock108Head0SplitS4Split)

theorem nearEightLargeFirstNearBlock108Head0SplitS5 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 1371287748987116736511 ([177917354031751407391,487300670404803166207,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear)).drop 5).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 1371287748987116736511 ([177917354031751407391,487300670404803166207,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock108Head0SplitS6 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 1371287748987116736511 ([177917354031751407391,487300670404803166207,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear)).drop 6).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 1371287748987116736511 ([177917354031751407391,487300670404803166207,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock108Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 1371287748987116736511 ([177917354031751407391,487300670404803166207,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear)).drop 11).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 1371287748987116736511 ([177917354031751407391,487300670404803166207,1371287748987116736511].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock108Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (177917354031751407391, 487300670404803166207, 1371287748987116736511) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock108Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock108Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock108Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock108Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstNearBlock108Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeFirstNearBlock108Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 5) nearEightLargeFirstNearBlock108Head0SplitS6
    (nearEightLargeFirstNearBlock108Head0SplitTail)))))))

theorem nearEightLargeFirstNearBlock108Head0 :
    ((squareFirstNearHeads108.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads108.drop 0).take 1 = [(177917354031751407391, 487300670404803166207, 1371287748987116736511)])
    nearEightLargeFirstNearBlock108Head0Split

theorem nearEightLargeFirstNearBlock108Tail :
    (squareFirstNearHeads108.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock108 :
    squareFirstNearHeads108.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock108Head0
    (nearEightLargeFirstNearBlock108Tail)

end OMA.Erdos1052Z11NearEightLargePrefixTraversal
