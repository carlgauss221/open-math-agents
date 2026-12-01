import Erdos1052Z11NearEightLargeFirstFartherCheck080Part03
import Erdos1052Z11NearEightLargeFirstFartherCheck079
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

theorem nearEightLargeFirstFartherBlock122Head1SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 111400390403704158943 177917354031751407391 342821937246779184127 383634630657928331263 (extendProducts ([111400390403704158943,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 383634630657928331263)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 111400390403704158943 177917354031751407391 342821937246779184127 383634630657928331263 (extendProducts ([111400390403704158943,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 383634630657928331263)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock122Head1SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 111400390403704158943 177917354031751407391 342821937246779184127 383634630657928331263 (extendProducts ([111400390403704158943,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 383634630657928331263)).drop 3).take 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 111400390403704158943 177917354031751407391 342821937246779184127 383634630657928331263 (extendProducts ([111400390403704158943,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 383634630657928331263)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock122Head1SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 40509232342592651263 111400390403704158943 177917354031751407391 342821937246779184127 383634630657928331263 (extendProducts ([111400390403704158943,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 383634630657928331263)).drop 11).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 111400390403704158943 177917354031751407391 342821937246779184127 383634630657928331263 (extendProducts ([111400390403704158943,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 383634630657928331263)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock122Head1SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 111400390403704158943 177917354031751407391 342821937246779184127 383634630657928331263 (extendProducts ([111400390403704158943,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 383634630657928331263) = true := by
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeFirstFartherBlock122Head1SplitS0SplitT0
    (all_of_parent_slice (i := 3) (k := 8) nearEightLargeFirstFartherBlock122Head1SplitS0SplitT1
    (nearEightLargeFirstFartherBlock122Head1SplitS0SplitTail))

theorem nearEightLargeFirstFartherBlock122Head1SplitS0 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 111400390403704158943 177917354031751407391 342821937246779184127 ([111400390403704158943,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 111400390403704158943 177917354031751407391 342821937246779184127 ([111400390403704158943,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 40509232342592651263 111400390403704158943 177917354031751407391 342821937246779184127 ([111400390403704158943,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1 = [383634630657928331263])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstFartherBlock122Head1SplitS0Split)

theorem nearEightLargeFirstFartherBlock122Head1SplitS1 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 111400390403704158943 177917354031751407391 342821937246779184127 ([111400390403704158943,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)).drop 1).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 111400390403704158943 177917354031751407391 342821937246779184127 ([111400390403704158943,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock122Head1SplitS2 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 111400390403704158943 177917354031751407391 342821937246779184127 ([111400390403704158943,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)).drop 3).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 111400390403704158943 177917354031751407391 342821937246779184127 ([111400390403704158943,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock122Head1SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 111400390403704158943 177917354031751407391 342821937246779184127 ([111400390403704158943,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)).drop 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 111400390403704158943 177917354031751407391 342821937246779184127 ([111400390403704158943,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock122Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (111400390403704158943, 177917354031751407391, 342821937246779184127) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock122Head1SplitS0
    (all_of_parent_slice (i := 1) (k := 2) nearEightLargeFirstFartherBlock122Head1SplitS1
    (all_of_parent_slice (i := 3) (k := 5) nearEightLargeFirstFartherBlock122Head1SplitS2
    (nearEightLargeFirstFartherBlock122Head1SplitTail)))

theorem nearEightLargeFirstFartherBlock122Head1 :
    ((squareFirstFartherHeads122.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads122.drop 1).take 1 = [(111400390403704158943, 177917354031751407391, 342821937246779184127)])
    nearEightLargeFirstFartherBlock122Head1Split

end OMA.Erdos1052Z11NearEightLargePrefixTraversal
