import Erdos1052Z11NearEightLargeFirstNearCheck099Part00
import Erdos1052Z11NearEightLargeFirstNearCheck098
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

theorem nearEightLargeFirstNearBlock156Head0SplitS4 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 648147725985517666303 ([222800780807521697791,342821937246779184127,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)).drop 4).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 648147725985517666303 ([222800780807521697791,342821937246779184127,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock156Head0SplitS5SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 648147725985517666303 4633559988187553595391 (extendProducts ([222800780807521697791,342821937246779184127,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 4633559988187553595391)).drop 0).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 648147725985517666303 4633559988187553595391 (extendProducts ([222800780807521697791,342821937246779184127,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 4633559988187553595391)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock156Head0SplitS5SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 648147725985517666303 4633559988187553595391 (extendProducts ([222800780807521697791,342821937246779184127,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 4633559988187553595391)).drop 5).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 648147725985517666303 4633559988187553595391 (extendProducts ([222800780807521697791,342821937246779184127,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 4633559988187553595391)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock156Head0SplitS5SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 648147725985517666303 4633559988187553595391 (extendProducts ([222800780807521697791,342821937246779184127,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 4633559988187553595391)).drop 7).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 648147725985517666303 4633559988187553595391 (extendProducts ([222800780807521697791,342821937246779184127,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 4633559988187553595391)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock156Head0SplitS5Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 648147725985517666303 4633559988187553595391 (extendProducts ([222800780807521697791,342821937246779184127,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 4633559988187553595391) = true := by
  exact all_of_parent_slice (i := 0) (k := 5) nearEightLargeFirstNearBlock156Head0SplitS5SplitT0
    (all_of_parent_slice (i := 5) (k := 2) nearEightLargeFirstNearBlock156Head0SplitS5SplitT1
    (nearEightLargeFirstNearBlock156Head0SplitS5SplitTail))

theorem nearEightLargeFirstNearBlock156Head0SplitS5 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 648147725985517666303 ([222800780807521697791,342821937246779184127,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)).drop 5).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 648147725985517666303 ([222800780807521697791,342821937246779184127,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 648147725985517666303 ([222800780807521697791,342821937246779184127,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)).drop 5).take 1 = [4633559988187553595391])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock156Head0SplitS5Split)

theorem nearEightLargeFirstNearBlock156Head0SplitS6 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 648147725985517666303 ([222800780807521697791,342821937246779184127,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)).drop 6).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 648147725985517666303 ([222800780807521697791,342821937246779184127,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock156Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 648147725985517666303 ([222800780807521697791,342821937246779184127,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)).drop 12).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 648147725985517666303 ([222800780807521697791,342821937246779184127,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock156Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (222800780807521697791, 342821937246779184127, 648147725985517666303) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock156Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock156Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock156Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock156Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstNearBlock156Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeFirstNearBlock156Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 6) nearEightLargeFirstNearBlock156Head0SplitS6
    (nearEightLargeFirstNearBlock156Head0SplitTail)))))))

theorem nearEightLargeFirstNearBlock156Head0 :
    ((squareFirstNearHeads156.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads156.drop 0).take 1 = [(222800780807521697791, 342821937246779184127, 648147725985517666303)])
    nearEightLargeFirstNearBlock156Head0Split

theorem nearEightLargeFirstNearBlock156Tail :
    (squareFirstNearHeads156.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock156 :
    squareFirstNearHeads156.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock156Head0
    (nearEightLargeFirstNearBlock156Tail)

theorem nearEightLargeFirstNearBlock157Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 842465452428012702013 1197513616878056488663 (extendProducts ([222800780807521697791,342821937246779184127,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear) 1197513616878056488663)).drop 0).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 342821937246779184127 842465452428012702013 1197513616878056488663 (extendProducts ([222800780807521697791,342821937246779184127,842465452428012702013].foldl extendProducts nearFifthBaseFirstNear) 1197513616878056488663)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
