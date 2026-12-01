import Erdos1052Z11NearEightLargeFirstNearCheck118Part00
import Erdos1052Z11NearEightLargeFirstNearCheck118Part01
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

theorem nearEightLargeFirstNearBlock184Head0SplitS5SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 487300670404803166207 498650091216252698623 1994594657339799240703 (extendProducts ([222800780807521697791,487300670404803166207,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 1994594657339799240703)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 487300670404803166207 498650091216252698623 1994594657339799240703 (extendProducts ([222800780807521697791,487300670404803166207,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 1994594657339799240703)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock184Head0SplitS5SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 487300670404803166207 498650091216252698623 1994594657339799240703 (extendProducts ([222800780807521697791,487300670404803166207,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 1994594657339799240703)).drop 3).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 487300670404803166207 498650091216252698623 1994594657339799240703 (extendProducts ([222800780807521697791,487300670404803166207,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 1994594657339799240703)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock184Head0SplitS5SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 487300670404803166207 498650091216252698623 1994594657339799240703 (extendProducts ([222800780807521697791,487300670404803166207,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 1994594657339799240703)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 487300670404803166207 498650091216252698623 1994594657339799240703 (extendProducts ([222800780807521697791,487300670404803166207,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 1994594657339799240703)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock184Head0SplitS5Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 487300670404803166207 498650091216252698623 1994594657339799240703 (extendProducts ([222800780807521697791,487300670404803166207,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 1994594657339799240703) = true := by
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeFirstNearBlock184Head0SplitS5SplitT0
    (all_of_parent_slice (i := 3) (k := 6) nearEightLargeFirstNearBlock184Head0SplitS5SplitT1
    (nearEightLargeFirstNearBlock184Head0SplitS5SplitTail))

theorem nearEightLargeFirstNearBlock184Head0SplitS5 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 487300670404803166207 498650091216252698623 ([222800780807521697791,487300670404803166207,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear)).drop 5).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 487300670404803166207 498650091216252698623 ([222800780807521697791,487300670404803166207,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 487300670404803166207 498650091216252698623 ([222800780807521697791,487300670404803166207,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear)).drop 5).take 1 = [1994594657339799240703])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock184Head0SplitS5Split)

theorem nearEightLargeFirstNearBlock184Head0SplitS6SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 487300670404803166207 498650091216252698623 2190080839788595206463 (extendProducts ([222800780807521697791,487300670404803166207,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 2190080839788595206463)).drop 0).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 487300670404803166207 498650091216252698623 2190080839788595206463 (extendProducts ([222800780807521697791,487300670404803166207,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 2190080839788595206463)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock184Head0SplitS6SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 487300670404803166207 498650091216252698623 2190080839788595206463 (extendProducts ([222800780807521697791,487300670404803166207,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 2190080839788595206463)).drop 6).take 1).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 487300670404803166207 498650091216252698623 2190080839788595206463 (extendProducts ([222800780807521697791,487300670404803166207,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 2190080839788595206463)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock184Head0SplitS6SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 487300670404803166207 498650091216252698623 2190080839788595206463 (extendProducts ([222800780807521697791,487300670404803166207,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 2190080839788595206463)).drop 7).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 487300670404803166207 498650091216252698623 2190080839788595206463 (extendProducts ([222800780807521697791,487300670404803166207,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 2190080839788595206463)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock184Head0SplitS6Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 487300670404803166207 498650091216252698623 2190080839788595206463 (extendProducts ([222800780807521697791,487300670404803166207,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 2190080839788595206463) = true := by
  exact all_of_parent_slice (i := 0) (k := 6) nearEightLargeFirstNearBlock184Head0SplitS6SplitT0
    (all_of_parent_slice (i := 6) (k := 1) nearEightLargeFirstNearBlock184Head0SplitS6SplitT1
    (nearEightLargeFirstNearBlock184Head0SplitS6SplitTail))

theorem nearEightLargeFirstNearBlock184Head0SplitS6 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 487300670404803166207 498650091216252698623 ([222800780807521697791,487300670404803166207,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear)).drop 6).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 487300670404803166207 498650091216252698623 ([222800780807521697791,487300670404803166207,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 487300670404803166207 498650091216252698623 ([222800780807521697791,487300670404803166207,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear)).drop 6).take 1 = [2190080839788595206463])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock184Head0SplitS6Split)

theorem nearEightLargeFirstNearBlock184Head0SplitS7 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 487300670404803166207 498650091216252698623 ([222800780807521697791,487300670404803166207,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear)).drop 7).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 487300670404803166207 498650091216252698623 ([222800780807521697791,487300670404803166207,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock184Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 487300670404803166207 498650091216252698623 ([222800780807521697791,487300670404803166207,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear)).drop 12).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 487300670404803166207 498650091216252698623 ([222800780807521697791,487300670404803166207,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock184Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (222800780807521697791, 487300670404803166207, 498650091216252698623) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock184Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock184Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock184Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock184Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstNearBlock184Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeFirstNearBlock184Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 1) nearEightLargeFirstNearBlock184Head0SplitS6
    (all_of_parent_slice (i := 7) (k := 5) nearEightLargeFirstNearBlock184Head0SplitS7
    (nearEightLargeFirstNearBlock184Head0SplitTail))))))))

theorem nearEightLargeFirstNearBlock184Head0 :
    ((squareFirstNearHeads184.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads184.drop 0).take 1 = [(222800780807521697791, 487300670404803166207, 498650091216252698623)])
    nearEightLargeFirstNearBlock184Head0Split

theorem nearEightLargeFirstNearBlock184Tail :
    (squareFirstNearHeads184.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock184 :
    squareFirstNearHeads184.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock184Head0
    (nearEightLargeFirstNearBlock184Tail)

theorem nearEightLargeFirstNearBlock185Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 487300670404803166207 527497616439822516223 1534538522631621049663 (extendProducts ([222800780807521697791,487300670404803166207,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear) 1534538522631621049663)).drop 0).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 487300670404803166207 527497616439822516223 1534538522631621049663 (extendProducts ([222800780807521697791,487300670404803166207,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear) 1534538522631621049663)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
