import Erdos1052Z11NearEightLargeFirstNearCheck123Part00
import Erdos1052Z11NearEightLargeFirstNearCheck123Part01
import Erdos1052Z11NearEightLargeFirstNearCheck123Part02
import Erdos1052Z11NearEightLargeFirstNearCheck122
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

theorem nearEightLargeFirstNearBlock192Head0SplitS6SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 498650091216252698623 648147725985517666303 1545350439897193424527 (extendProducts ([222800780807521697791,498650091216252698623,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 1545350439897193424527)).drop 3).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 498650091216252698623 648147725985517666303 1545350439897193424527 (extendProducts ([222800780807521697791,498650091216252698623,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 1545350439897193424527)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock192Head0SplitS6SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 498650091216252698623 648147725985517666303 1545350439897193424527 (extendProducts ([222800780807521697791,498650091216252698623,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 1545350439897193424527)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 498650091216252698623 648147725985517666303 1545350439897193424527 (extendProducts ([222800780807521697791,498650091216252698623,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 1545350439897193424527)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock192Head0SplitS6Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 498650091216252698623 648147725985517666303 1545350439897193424527 (extendProducts ([222800780807521697791,498650091216252698623,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 1545350439897193424527) = true := by
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeFirstNearBlock192Head0SplitS6SplitT0
    (all_of_parent_slice (i := 3) (k := 6) nearEightLargeFirstNearBlock192Head0SplitS6SplitT1
    (nearEightLargeFirstNearBlock192Head0SplitS6SplitTail))

theorem nearEightLargeFirstNearBlock192Head0SplitS6 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 498650091216252698623 648147725985517666303 ([222800780807521697791,498650091216252698623,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)).drop 6).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 498650091216252698623 648147725985517666303 ([222800780807521697791,498650091216252698623,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 498650091216252698623 648147725985517666303 ([222800780807521697791,498650091216252698623,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)).drop 6).take 1 = [1545350439897193424527])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock192Head0SplitS6Split)

theorem nearEightLargeFirstNearBlock192Head0SplitS7SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 498650091216252698623 648147725985517666303 1684930904856882839551 (extendProducts ([222800780807521697791,498650091216252698623,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 1684930904856882839551)).drop 0).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 498650091216252698623 648147725985517666303 1684930904856882839551 (extendProducts ([222800780807521697791,498650091216252698623,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 1684930904856882839551)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock192Head0SplitS7SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 498650091216252698623 648147725985517666303 1684930904856882839551 (extendProducts ([222800780807521697791,498650091216252698623,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 1684930904856882839551)).drop 4).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 498650091216252698623 648147725985517666303 1684930904856882839551 (extendProducts ([222800780807521697791,498650091216252698623,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 1684930904856882839551)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock192Head0SplitS7SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 498650091216252698623 648147725985517666303 1684930904856882839551 (extendProducts ([222800780807521697791,498650091216252698623,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 1684930904856882839551)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 498650091216252698623 648147725985517666303 1684930904856882839551 (extendProducts ([222800780807521697791,498650091216252698623,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 1684930904856882839551)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock192Head0SplitS7Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 498650091216252698623 648147725985517666303 1684930904856882839551 (extendProducts ([222800780807521697791,498650091216252698623,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 1684930904856882839551) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeFirstNearBlock192Head0SplitS7SplitT0
    (all_of_parent_slice (i := 4) (k := 5) nearEightLargeFirstNearBlock192Head0SplitS7SplitT1
    (nearEightLargeFirstNearBlock192Head0SplitS7SplitTail))

theorem nearEightLargeFirstNearBlock192Head0SplitS7 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 498650091216252698623 648147725985517666303 ([222800780807521697791,498650091216252698623,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)).drop 7).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 498650091216252698623 648147725985517666303 ([222800780807521697791,498650091216252698623,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 498650091216252698623 648147725985517666303 ([222800780807521697791,498650091216252698623,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)).drop 7).take 1 = [1684930904856882839551])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock192Head0SplitS7Split)

theorem nearEightLargeFirstNearBlock192Head0SplitS8 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 498650091216252698623 648147725985517666303 ([222800780807521697791,498650091216252698623,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)).drop 8).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 498650091216252698623 648147725985517666303 ([222800780807521697791,498650091216252698623,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock192Head0SplitS9 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 498650091216252698623 648147725985517666303 ([222800780807521697791,498650091216252698623,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)).drop 9).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 498650091216252698623 648147725985517666303 ([222800780807521697791,498650091216252698623,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock192Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 498650091216252698623 648147725985517666303 ([222800780807521697791,498650091216252698623,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)).drop 15).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 498650091216252698623 648147725985517666303 ([222800780807521697791,498650091216252698623,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock192Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (222800780807521697791, 498650091216252698623, 648147725985517666303) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock192Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock192Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock192Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock192Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstNearBlock192Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeFirstNearBlock192Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 1) nearEightLargeFirstNearBlock192Head0SplitS6
    (all_of_parent_slice (i := 7) (k := 1) nearEightLargeFirstNearBlock192Head0SplitS7
    (all_of_parent_slice (i := 8) (k := 1) nearEightLargeFirstNearBlock192Head0SplitS8
    (all_of_parent_slice (i := 9) (k := 6) nearEightLargeFirstNearBlock192Head0SplitS9
    (nearEightLargeFirstNearBlock192Head0SplitTail))))))))))

theorem nearEightLargeFirstNearBlock192Head0 :
    ((squareFirstNearHeads192.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads192.drop 0).take 1 = [(222800780807521697791, 498650091216252698623, 648147725985517666303)])
    nearEightLargeFirstNearBlock192Head0Split

theorem nearEightLargeFirstNearBlock192Tail :
    (squareFirstNearHeads192.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock192 :
    squareFirstNearHeads192.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock192Head0
    (nearEightLargeFirstNearBlock192Tail)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
