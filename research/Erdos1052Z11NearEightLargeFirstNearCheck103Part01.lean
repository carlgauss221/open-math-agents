import Erdos1052Z11NearEightLargeFirstNearCheck103Part00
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

theorem nearEightLargeFirstNearBlock162Head1SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 1684930904856882839551 ([222800780807521697791,342821937246779184127,1684930904856882839551].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 1684930904856882839551 ([222800780807521697791,342821937246779184127,1684930904856882839551].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock162Head1SplitS2 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 1684930904856882839551 ([222800780807521697791,342821937246779184127,1684930904856882839551].foldl extendProducts nearFifthBaseFirstNear)).drop 2).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 1684930904856882839551 ([222800780807521697791,342821937246779184127,1684930904856882839551].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock162Head1SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 1684930904856882839551 ([222800780807521697791,342821937246779184127,1684930904856882839551].foldl extendProducts nearFifthBaseFirstNear)).drop 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 1684930904856882839551 ([222800780807521697791,342821937246779184127,1684930904856882839551].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock162Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (222800780807521697791, 342821937246779184127, 1684930904856882839551) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock162Head1SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock162Head1SplitS1
    (all_of_parent_slice (i := 2) (k := 6) nearEightLargeFirstNearBlock162Head1SplitS2
    (nearEightLargeFirstNearBlock162Head1SplitTail)))

theorem nearEightLargeFirstNearBlock162Head1 :
    ((squareFirstNearHeads162.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads162.drop 1).take 1 = [(222800780807521697791, 342821937246779184127, 1684930904856882839551)])
    nearEightLargeFirstNearBlock162Head1Split

theorem nearEightLargeFirstNearBlock162Head2SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 1729323243444820508671 ([222800780807521697791,342821937246779184127,1729323243444820508671].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 1729323243444820508671 ([222800780807521697791,342821937246779184127,1729323243444820508671].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock162Head2SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 1729323243444820508671 ([222800780807521697791,342821937246779184127,1729323243444820508671].foldl extendProducts nearFifthBaseFirstNear)).drop 2).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 1729323243444820508671 ([222800780807521697791,342821937246779184127,1729323243444820508671].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock162Head2SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 1729323243444820508671 ([222800780807521697791,342821937246779184127,1729323243444820508671].foldl extendProducts nearFifthBaseFirstNear)).drop 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 1729323243444820508671 ([222800780807521697791,342821937246779184127,1729323243444820508671].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock162Head2Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (222800780807521697791, 342821937246779184127, 1729323243444820508671) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeFirstNearBlock162Head2SplitS0
    (all_of_parent_slice (i := 2) (k := 5) nearEightLargeFirstNearBlock162Head2SplitS1
    (nearEightLargeFirstNearBlock162Head2SplitTail))

theorem nearEightLargeFirstNearBlock162Head2 :
    ((squareFirstNearHeads162.drop 2).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads162.drop 2).take 1 = [(222800780807521697791, 342821937246779184127, 1729323243444820508671)])
    nearEightLargeFirstNearBlock162Head2Split

theorem nearEightLargeFirstNearBlock162Head3 :
    ((squareFirstNearHeads162.drop 3).take 6).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock162Tail :
    (squareFirstNearHeads162.drop 9).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock162 :
    squareFirstNearHeads162.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock162Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock162Head1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock162Head2
    (all_of_parent_slice (i := 3) (k := 6) nearEightLargeFirstNearBlock162Head3
    (nearEightLargeFirstNearBlock162Tail))))

theorem nearEightLargeFirstNearBlock163Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 487300670404803166207 4380161736887551497871 (extendProducts ([222800780807521697791,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseFirstNear) 4380161736887551497871)).drop 0).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 383634630657928331263 487300670404803166207 4380161736887551497871 (extendProducts ([222800780807521697791,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseFirstNear) 4380161736887551497871)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
