import Erdos1052Z11NearEightLargeFirstFartherCheck007Part01
import Erdos1052Z11NearEightLargeFirstFartherCheck006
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

theorem nearEightLargeFirstFartherBlock13Head5 :
    ((squareFirstFartherHeads13.drop 5).take 6).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock13Tail :
    (squareFirstFartherHeads13.drop 11).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock13 :
    squareFirstFartherHeads13.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock13Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock13Head1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstFartherBlock13Head2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstFartherBlock13Head3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstFartherBlock13Head4
    (all_of_parent_slice (i := 5) (k := 6) nearEightLargeFirstFartherBlock13Head5
    (nearEightLargeFirstFartherBlock13Tail))))))

theorem nearEightLargeFirstFartherBlock14Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 314422407899058274303 342821937246779184127 ([62331255119565671263,314422407899058274303,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 314422407899058274303 342821937246779184127 ([62331255119565671263,314422407899058274303,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock14Head0SplitS1 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 314422407899058274303 342821937246779184127 ([62331255119565671263,314422407899058274303,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 314422407899058274303 342821937246779184127 ([62331255119565671263,314422407899058274303,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock14Head0SplitS2 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 314422407899058274303 342821937246779184127 ([62331255119565671263,314422407899058274303,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 314422407899058274303 342821937246779184127 ([62331255119565671263,314422407899058274303,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock14Head0SplitS3 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 314422407899058274303 342821937246779184127 ([62331255119565671263,314422407899058274303,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)).drop 3).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 62331255119565671263 314422407899058274303 342821937246779184127 ([62331255119565671263,314422407899058274303,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
