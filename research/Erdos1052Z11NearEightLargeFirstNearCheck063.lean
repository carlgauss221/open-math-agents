import Erdos1052Z11NearEightLargeFirstNearCheck063Part00
import Erdos1052Z11NearEightLargeFirstNearCheck063Part01
import Erdos1052Z11NearEightLargeFirstNearCheck063Part02
import Erdos1052Z11NearEightLargeFirstNearCheck062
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

theorem nearEightLargeFirstNearBlock103Head0SplitS3SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 574669824898593973831 148273919618275713844207 (extendProducts ([177917354031751407391,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 148273919618275713844207)).drop 2).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 574669824898593973831 148273919618275713844207 (extendProducts ([177917354031751407391,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 148273919618275713844207)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock103Head0SplitS3SplitT2 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 574669824898593973831 148273919618275713844207 (extendProducts ([177917354031751407391,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 148273919618275713844207)).drop 7).take 7).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 574669824898593973831 148273919618275713844207 (extendProducts ([177917354031751407391,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 148273919618275713844207)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock103Head0SplitS3SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 574669824898593973831 148273919618275713844207 (extendProducts ([177917354031751407391,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 148273919618275713844207)).drop 14).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 574669824898593973831 148273919618275713844207 (extendProducts ([177917354031751407391,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 148273919618275713844207)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock103Head0SplitS3Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 574669824898593973831 148273919618275713844207 (extendProducts ([177917354031751407391,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 148273919618275713844207) = true := by
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeFirstNearBlock103Head0SplitS3SplitT0
    (all_of_parent_slice (i := 2) (k := 5) nearEightLargeFirstNearBlock103Head0SplitS3SplitT1
    (all_of_parent_slice (i := 7) (k := 7) nearEightLargeFirstNearBlock103Head0SplitS3SplitT2
    (nearEightLargeFirstNearBlock103Head0SplitS3SplitTail)))

theorem nearEightLargeFirstNearBlock103Head0SplitS3 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 574669824898593973831 ([177917354031751407391,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)).drop 3).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 574669824898593973831 ([177917354031751407391,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 574669824898593973831 ([177917354031751407391,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)).drop 3).take 1 = [148273919618275713844207])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock103Head0SplitS3Split)

theorem nearEightLargeFirstNearBlock103Head0SplitS4SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 574669824898593973831 156608692452209862791167 (extendProducts ([177917354031751407391,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 156608692452209862791167)).drop 0).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 574669824898593973831 156608692452209862791167 (extendProducts ([177917354031751407391,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 156608692452209862791167)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock103Head0SplitS4SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 574669824898593973831 156608692452209862791167 (extendProducts ([177917354031751407391,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 156608692452209862791167)).drop 4).take 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 574669824898593973831 156608692452209862791167 (extendProducts ([177917354031751407391,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 156608692452209862791167)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock103Head0SplitS4SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 574669824898593973831 156608692452209862791167 (extendProducts ([177917354031751407391,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 156608692452209862791167)).drop 12).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 574669824898593973831 156608692452209862791167 (extendProducts ([177917354031751407391,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 156608692452209862791167)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock103Head0SplitS4Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 574669824898593973831 156608692452209862791167 (extendProducts ([177917354031751407391,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 156608692452209862791167) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeFirstNearBlock103Head0SplitS4SplitT0
    (all_of_parent_slice (i := 4) (k := 8) nearEightLargeFirstNearBlock103Head0SplitS4SplitT1
    (nearEightLargeFirstNearBlock103Head0SplitS4SplitTail))

theorem nearEightLargeFirstNearBlock103Head0SplitS4 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 574669824898593973831 ([177917354031751407391,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)).drop 4).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 574669824898593973831 ([177917354031751407391,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 574669824898593973831 ([177917354031751407391,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)).drop 4).take 1 = [156608692452209862791167])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock103Head0SplitS4Split)

theorem nearEightLargeFirstNearBlock103Head0SplitS5 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 574669824898593973831 ([177917354031751407391,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)).drop 5).take 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 574669824898593973831 ([177917354031751407391,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock103Head0SplitS6 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 574669824898593973831 ([177917354031751407391,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)).drop 13).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 574669824898593973831 ([177917354031751407391,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock103Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 574669824898593973831 ([177917354031751407391,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)).drop 14).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 574669824898593973831 ([177917354031751407391,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock103Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (177917354031751407391, 487300670404803166207, 574669824898593973831) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock103Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock103Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock103Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock103Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstNearBlock103Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 8) nearEightLargeFirstNearBlock103Head0SplitS5
    (all_of_parent_slice (i := 13) (k := 1) nearEightLargeFirstNearBlock103Head0SplitS6
    (nearEightLargeFirstNearBlock103Head0SplitTail)))))))

theorem nearEightLargeFirstNearBlock103Head0 :
    ((squareFirstNearHeads103.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads103.drop 0).take 1 = [(177917354031751407391, 487300670404803166207, 574669824898593973831)])
    nearEightLargeFirstNearBlock103Head0Split

end OMA.Erdos1052Z11NearEightLargePrefixTraversal
