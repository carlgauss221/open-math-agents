import Erdos1052Z11NearEightLargeFirstNearCheck098Part00
import Erdos1052Z11NearEightLargeFirstNearCheck098Part01
import Erdos1052Z11NearEightLargeFirstNearCheck096
import Erdos1052Z11NearEightLargeFirstNearCheck097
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

theorem nearEightLargeFirstNearBlock155Head0SplitS3 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 574669824898593973831 ([222800780807521697791,342821937246779184127,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)).drop 3).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 574669824898593973831 ([222800780807521697791,342821937246779184127,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock155Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 574669824898593973831 ([222800780807521697791,342821937246779184127,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)).drop 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 574669824898593973831 ([222800780807521697791,342821937246779184127,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock155Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (222800780807521697791, 342821937246779184127, 574669824898593973831) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock155Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock155Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock155Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 5) nearEightLargeFirstNearBlock155Head0SplitS3
    (nearEightLargeFirstNearBlock155Head0SplitTail))))

theorem nearEightLargeFirstNearBlock155Head0 :
    ((squareFirstNearHeads155.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads155.drop 0).take 1 = [(222800780807521697791, 342821937246779184127, 574669824898593973831)])
    nearEightLargeFirstNearBlock155Head0Split

theorem nearEightLargeFirstNearBlock155Tail :
    (squareFirstNearHeads155.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock155 :
    squareFirstNearHeads155.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock155Head0
    (nearEightLargeFirstNearBlock155Tail)

theorem nearEightLargeFirstNearBlock156Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 648147725985517666303 2190080839788595206463 (extendProducts ([222800780807521697791,342821937246779184127,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 2190080839788595206463)).drop 0).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 648147725985517666303 2190080839788595206463 (extendProducts ([222800780807521697791,342821937246779184127,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 2190080839788595206463)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock156Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 648147725985517666303 2190080839788595206463 (extendProducts ([222800780807521697791,342821937246779184127,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 2190080839788595206463)).drop 2).take 7).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 648147725985517666303 2190080839788595206463 (extendProducts ([222800780807521697791,342821937246779184127,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 2190080839788595206463)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock156Head0SplitS0SplitT2 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 648147725985517666303 2190080839788595206463 (extendProducts ([222800780807521697791,342821937246779184127,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 2190080839788595206463)).drop 9).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 648147725985517666303 2190080839788595206463 (extendProducts ([222800780807521697791,342821937246779184127,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 2190080839788595206463)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock156Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 648147725985517666303 2190080839788595206463 (extendProducts ([222800780807521697791,342821937246779184127,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 2190080839788595206463)).drop 11).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 648147725985517666303 2190080839788595206463 (extendProducts ([222800780807521697791,342821937246779184127,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 2190080839788595206463)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock156Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 648147725985517666303 2190080839788595206463 (extendProducts ([222800780807521697791,342821937246779184127,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 2190080839788595206463) = true := by
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeFirstNearBlock156Head0SplitS0SplitT0
    (all_of_parent_slice (i := 2) (k := 7) nearEightLargeFirstNearBlock156Head0SplitS0SplitT1
    (all_of_parent_slice (i := 9) (k := 2) nearEightLargeFirstNearBlock156Head0SplitS0SplitT2
    (nearEightLargeFirstNearBlock156Head0SplitS0SplitTail)))

theorem nearEightLargeFirstNearBlock156Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 648147725985517666303 ([222800780807521697791,342821937246779184127,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 648147725985517666303 ([222800780807521697791,342821937246779184127,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 648147725985517666303 ([222800780807521697791,342821937246779184127,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1 = [2190080839788595206463])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock156Head0SplitS0Split)

theorem nearEightLargeFirstNearBlock156Head0SplitS1SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 648147725985517666303 2450808588881491496767 (extendProducts ([222800780807521697791,342821937246779184127,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 2450808588881491496767)).drop 0).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 648147725985517666303 2450808588881491496767 (extendProducts ([222800780807521697791,342821937246779184127,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 2450808588881491496767)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
