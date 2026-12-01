import Erdos1052Z11NearEightLargeFirstNearCheck102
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

theorem nearEightLargeFirstNearBlock161Tail :
    (squareFirstNearHeads161.drop 2).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock161 :
    squareFirstNearHeads161.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock161Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock161Head1
    (nearEightLargeFirstNearBlock161Tail))

theorem nearEightLargeFirstNearBlock162Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 1545350439897193424527 1684930904856882839551 (extendProducts ([222800780807521697791,342821937246779184127,1545350439897193424527].foldl extendProducts nearFifthBaseFirstNear) 1684930904856882839551)).drop 0).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 1545350439897193424527 1684930904856882839551 (extendProducts ([222800780807521697791,342821937246779184127,1545350439897193424527].foldl extendProducts nearFifthBaseFirstNear) 1684930904856882839551)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock162Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 1545350439897193424527 1684930904856882839551 (extendProducts ([222800780807521697791,342821937246779184127,1545350439897193424527].foldl extendProducts nearFifthBaseFirstNear) 1684930904856882839551)).drop 4).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 1545350439897193424527 1684930904856882839551 (extendProducts ([222800780807521697791,342821937246779184127,1545350439897193424527].foldl extendProducts nearFifthBaseFirstNear) 1684930904856882839551)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock162Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 1545350439897193424527 1684930904856882839551 (extendProducts ([222800780807521697791,342821937246779184127,1545350439897193424527].foldl extendProducts nearFifthBaseFirstNear) 1684930904856882839551)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 1545350439897193424527 1684930904856882839551 (extendProducts ([222800780807521697791,342821937246779184127,1545350439897193424527].foldl extendProducts nearFifthBaseFirstNear) 1684930904856882839551)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock162Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 1545350439897193424527 1684930904856882839551 (extendProducts ([222800780807521697791,342821937246779184127,1545350439897193424527].foldl extendProducts nearFifthBaseFirstNear) 1684930904856882839551) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeFirstNearBlock162Head0SplitS0SplitT0
    (all_of_parent_slice (i := 4) (k := 5) nearEightLargeFirstNearBlock162Head0SplitS0SplitT1
    (nearEightLargeFirstNearBlock162Head0SplitS0SplitTail))

theorem nearEightLargeFirstNearBlock162Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 1545350439897193424527 ([222800780807521697791,342821937246779184127,1545350439897193424527].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 1545350439897193424527 ([222800780807521697791,342821937246779184127,1545350439897193424527].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 1545350439897193424527 ([222800780807521697791,342821937246779184127,1545350439897193424527].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1 = [1684930904856882839551])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock162Head0SplitS0Split)

theorem nearEightLargeFirstNearBlock162Head0SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 1545350439897193424527 ([222800780807521697791,342821937246779184127,1545350439897193424527].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 1545350439897193424527 ([222800780807521697791,342821937246779184127,1545350439897193424527].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock162Head0SplitS2 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 1545350439897193424527 ([222800780807521697791,342821937246779184127,1545350439897193424527].foldl extendProducts nearFifthBaseFirstNear)).drop 2).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 1545350439897193424527 ([222800780807521697791,342821937246779184127,1545350439897193424527].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock162Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 1545350439897193424527 ([222800780807521697791,342821937246779184127,1545350439897193424527].foldl extendProducts nearFifthBaseFirstNear)).drop 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 1545350439897193424527 ([222800780807521697791,342821937246779184127,1545350439897193424527].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock162Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (222800780807521697791, 342821937246779184127, 1545350439897193424527) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock162Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock162Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 6) nearEightLargeFirstNearBlock162Head0SplitS2
    (nearEightLargeFirstNearBlock162Head0SplitTail)))

theorem nearEightLargeFirstNearBlock162Head0 :
    ((squareFirstNearHeads162.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads162.drop 0).take 1 = [(222800780807521697791, 342821937246779184127, 1545350439897193424527)])
    nearEightLargeFirstNearBlock162Head0Split

theorem nearEightLargeFirstNearBlock162Head1SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 1684930904856882839551 1729323243444820508671 (extendProducts ([222800780807521697791,342821937246779184127,1684930904856882839551].foldl extendProducts nearFifthBaseFirstNear) 1729323243444820508671)).drop 0).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 1684930904856882839551 1729323243444820508671 (extendProducts ([222800780807521697791,342821937246779184127,1684930904856882839551].foldl extendProducts nearFifthBaseFirstNear) 1729323243444820508671)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock162Head1SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 1684930904856882839551 1729323243444820508671 (extendProducts ([222800780807521697791,342821937246779184127,1684930904856882839551].foldl extendProducts nearFifthBaseFirstNear) 1729323243444820508671)).drop 5).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 1684930904856882839551 1729323243444820508671 (extendProducts ([222800780807521697791,342821937246779184127,1684930904856882839551].foldl extendProducts nearFifthBaseFirstNear) 1729323243444820508671)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock162Head1SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 1684930904856882839551 1729323243444820508671 (extendProducts ([222800780807521697791,342821937246779184127,1684930904856882839551].foldl extendProducts nearFifthBaseFirstNear) 1729323243444820508671)).drop 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 1684930904856882839551 1729323243444820508671 (extendProducts ([222800780807521697791,342821937246779184127,1684930904856882839551].foldl extendProducts nearFifthBaseFirstNear) 1729323243444820508671)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock162Head1SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 1684930904856882839551 1729323243444820508671 (extendProducts ([222800780807521697791,342821937246779184127,1684930904856882839551].foldl extendProducts nearFifthBaseFirstNear) 1729323243444820508671) = true := by
  exact all_of_parent_slice (i := 0) (k := 5) nearEightLargeFirstNearBlock162Head1SplitS0SplitT0
    (all_of_parent_slice (i := 5) (k := 3) nearEightLargeFirstNearBlock162Head1SplitS0SplitT1
    (nearEightLargeFirstNearBlock162Head1SplitS0SplitTail))

theorem nearEightLargeFirstNearBlock162Head1SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 1684930904856882839551 ([222800780807521697791,342821937246779184127,1684930904856882839551].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 1684930904856882839551 ([222800780807521697791,342821937246779184127,1684930904856882839551].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 1684930904856882839551 ([222800780807521697791,342821937246779184127,1684930904856882839551].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1 = [1729323243444820508671])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock162Head1SplitS0Split)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
