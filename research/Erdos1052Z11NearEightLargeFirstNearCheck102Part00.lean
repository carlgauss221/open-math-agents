import Erdos1052Z11NearEightLargeFirstNearCheck101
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

theorem nearEightLargeFirstNearBlock160Head0SplitS4SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 942757631008264484863 1729323243444820508671 (extendProducts ([222800780807521697791,342821937246779184127,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear) 1729323243444820508671)).drop 3).take 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 942757631008264484863 1729323243444820508671 (extendProducts ([222800780807521697791,342821937246779184127,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear) 1729323243444820508671)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock160Head0SplitS4SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 942757631008264484863 1729323243444820508671 (extendProducts ([222800780807521697791,342821937246779184127,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear) 1729323243444820508671)).drop 11).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 942757631008264484863 1729323243444820508671 (extendProducts ([222800780807521697791,342821937246779184127,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear) 1729323243444820508671)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock160Head0SplitS4Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 942757631008264484863 1729323243444820508671 (extendProducts ([222800780807521697791,342821937246779184127,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear) 1729323243444820508671) = true := by
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeFirstNearBlock160Head0SplitS4SplitT0
    (all_of_parent_slice (i := 3) (k := 8) nearEightLargeFirstNearBlock160Head0SplitS4SplitT1
    (nearEightLargeFirstNearBlock160Head0SplitS4SplitTail))

theorem nearEightLargeFirstNearBlock160Head0SplitS4 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 942757631008264484863 ([222800780807521697791,342821937246779184127,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)).drop 4).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 942757631008264484863 ([222800780807521697791,342821937246779184127,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 942757631008264484863 ([222800780807521697791,342821937246779184127,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)).drop 4).take 1 = [1729323243444820508671])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock160Head0SplitS4Split)

theorem nearEightLargeFirstNearBlock160Head0SplitS5SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 942757631008264484863 2190080839788595206463 (extendProducts ([222800780807521697791,342821937246779184127,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear) 2190080839788595206463)).drop 0).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 942757631008264484863 2190080839788595206463 (extendProducts ([222800780807521697791,342821937246779184127,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear) 2190080839788595206463)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock160Head0SplitS5SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 942757631008264484863 2190080839788595206463 (extendProducts ([222800780807521697791,342821937246779184127,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear) 2190080839788595206463)).drop 5).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 942757631008264484863 2190080839788595206463 (extendProducts ([222800780807521697791,342821937246779184127,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear) 2190080839788595206463)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock160Head0SplitS5SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 942757631008264484863 2190080839788595206463 (extendProducts ([222800780807521697791,342821937246779184127,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear) 2190080839788595206463)).drop 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 942757631008264484863 2190080839788595206463 (extendProducts ([222800780807521697791,342821937246779184127,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear) 2190080839788595206463)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock160Head0SplitS5Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 942757631008264484863 2190080839788595206463 (extendProducts ([222800780807521697791,342821937246779184127,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear) 2190080839788595206463) = true := by
  exact all_of_parent_slice (i := 0) (k := 5) nearEightLargeFirstNearBlock160Head0SplitS5SplitT0
    (all_of_parent_slice (i := 5) (k := 3) nearEightLargeFirstNearBlock160Head0SplitS5SplitT1
    (nearEightLargeFirstNearBlock160Head0SplitS5SplitTail))

theorem nearEightLargeFirstNearBlock160Head0SplitS5 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 942757631008264484863 ([222800780807521697791,342821937246779184127,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)).drop 5).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 942757631008264484863 ([222800780807521697791,342821937246779184127,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 942757631008264484863 ([222800780807521697791,342821937246779184127,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)).drop 5).take 1 = [2190080839788595206463])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock160Head0SplitS5Split)

theorem nearEightLargeFirstNearBlock160Head0SplitS6 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 942757631008264484863 ([222800780807521697791,342821937246779184127,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)).drop 6).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 942757631008264484863 ([222800780807521697791,342821937246779184127,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock160Head0SplitS7 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 942757631008264484863 ([222800780807521697791,342821937246779184127,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)).drop 7).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 942757631008264484863 ([222800780807521697791,342821937246779184127,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock160Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 942757631008264484863 ([222800780807521697791,342821937246779184127,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)).drop 12).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 942757631008264484863 ([222800780807521697791,342821937246779184127,942757631008264484863].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock160Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (222800780807521697791, 342821937246779184127, 942757631008264484863) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock160Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock160Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock160Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock160Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstNearBlock160Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeFirstNearBlock160Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 1) nearEightLargeFirstNearBlock160Head0SplitS6
    (all_of_parent_slice (i := 7) (k := 5) nearEightLargeFirstNearBlock160Head0SplitS7
    (nearEightLargeFirstNearBlock160Head0SplitTail))))))))

theorem nearEightLargeFirstNearBlock160Head0 :
    ((squareFirstNearHeads160.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads160.drop 0).take 1 = [(222800780807521697791, 342821937246779184127, 942757631008264484863)])
    nearEightLargeFirstNearBlock160Head0Split

theorem nearEightLargeFirstNearBlock160Tail :
    (squareFirstNearHeads160.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock160 :
    squareFirstNearHeads160.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock160Head0
    (nearEightLargeFirstNearBlock160Tail)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
