import Erdos1052Z11NearEightLargeFirstFartherCheck079Part03
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearFifthDenominatorBaseProducts
import Erdos1052Z11NearSquareFirstFartherHeads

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

theorem nearEightLargeFirstFartherBlock121Head0SplitS1SplitT2 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 111400390403704158943 177917354031751407391 222800780807521697791 342821937246779184127 (extendProducts ([111400390403704158943,177917354031751407391,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther) 342821937246779184127)).drop 5).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 111400390403704158943 177917354031751407391 222800780807521697791 342821937246779184127 (extendProducts ([111400390403704158943,177917354031751407391,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther) 342821937246779184127)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock121Head0SplitS1SplitT3 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 111400390403704158943 177917354031751407391 222800780807521697791 342821937246779184127 (extendProducts ([111400390403704158943,177917354031751407391,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther) 342821937246779184127)).drop 10).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 111400390403704158943 177917354031751407391 222800780807521697791 342821937246779184127 (extendProducts ([111400390403704158943,177917354031751407391,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther) 342821937246779184127)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock121Head0SplitS1SplitTail :
    ((squareFifthChoices 57541523965341613 40509232342592651263 111400390403704158943 177917354031751407391 222800780807521697791 342821937246779184127 (extendProducts ([111400390403704158943,177917354031751407391,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther) 342821937246779184127)).drop 15).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 111400390403704158943 177917354031751407391 222800780807521697791 342821937246779184127 (extendProducts ([111400390403704158943,177917354031751407391,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther) 342821937246779184127)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock121Head0SplitS1Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 111400390403704158943 177917354031751407391 222800780807521697791 342821937246779184127 (extendProducts ([111400390403704158943,177917354031751407391,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther) 342821937246779184127) = true := by
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeFirstFartherBlock121Head0SplitS1SplitT0
    (all_of_parent_slice (i := 3) (k := 2) nearEightLargeFirstFartherBlock121Head0SplitS1SplitT1
    (all_of_parent_slice (i := 5) (k := 5) nearEightLargeFirstFartherBlock121Head0SplitS1SplitT2
    (all_of_parent_slice (i := 10) (k := 5) nearEightLargeFirstFartherBlock121Head0SplitS1SplitT3
    (nearEightLargeFirstFartherBlock121Head0SplitS1SplitTail))))

theorem nearEightLargeFirstFartherBlock121Head0SplitS1 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 111400390403704158943 177917354031751407391 222800780807521697791 ([111400390403704158943,177917354031751407391,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 111400390403704158943 177917354031751407391 222800780807521697791 ([111400390403704158943,177917354031751407391,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 40509232342592651263 111400390403704158943 177917354031751407391 222800780807521697791 ([111400390403704158943,177917354031751407391,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther)).drop 1).take 1 = [342821937246779184127])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstFartherBlock121Head0SplitS1Split)

theorem nearEightLargeFirstFartherBlock121Head0SplitS2SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 111400390403704158943 177917354031751407391 222800780807521697791 383634630657928331263 (extendProducts ([111400390403704158943,177917354031751407391,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther) 383634630657928331263)).drop 0).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 111400390403704158943 177917354031751407391 222800780807521697791 383634630657928331263 (extendProducts ([111400390403704158943,177917354031751407391,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther) 383634630657928331263)) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearEightLargePrefixTraversal
