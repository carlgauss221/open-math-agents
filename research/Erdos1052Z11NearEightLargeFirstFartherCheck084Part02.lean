import Erdos1052Z11NearEightLargeFirstFartherCheck084Part01
import Erdos1052Z11NearEightLargeFirstFartherCheck083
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

theorem nearEightLargeFirstFartherBlock127Head0SplitS8 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 117845041088275939327 177917354031751407391 222800780807521697791 ([117845041088275939327,177917354031751407391,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther)).drop 8).take 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 117845041088275939327 177917354031751407391 222800780807521697791 ([117845041088275939327,177917354031751407391,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock127Head0SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 117845041088275939327 177917354031751407391 222800780807521697791 ([117845041088275939327,177917354031751407391,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther)).drop 15).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 117845041088275939327 177917354031751407391 222800780807521697791 ([117845041088275939327,177917354031751407391,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock127Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (117845041088275939327, 177917354031751407391, 222800780807521697791) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock127Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock127Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstFartherBlock127Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstFartherBlock127Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstFartherBlock127Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeFirstFartherBlock127Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 1) nearEightLargeFirstFartherBlock127Head0SplitS6
    (all_of_parent_slice (i := 7) (k := 1) nearEightLargeFirstFartherBlock127Head0SplitS7
    (all_of_parent_slice (i := 8) (k := 7) nearEightLargeFirstFartherBlock127Head0SplitS8
    (nearEightLargeFirstFartherBlock127Head0SplitTail)))))))))

theorem nearEightLargeFirstFartherBlock127Head0 :
    ((squareFirstFartherHeads127.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads127.drop 0).take 1 = [(117845041088275939327, 177917354031751407391, 222800780807521697791)])
    nearEightLargeFirstFartherBlock127Head0Split

theorem nearEightLargeFirstFartherBlock127Tail :
    (squareFirstFartherHeads127.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock127 :
    squareFirstFartherHeads127.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock127Head0
    (nearEightLargeFirstFartherBlock127Tail)

theorem nearEightLargeFirstFartherBlock128Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 117845041088275939327 177917354031751407391 314422407899058274303 342821937246779184127 (extendProducts ([117845041088275939327,177917354031751407391,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther) 342821937246779184127)).drop 0).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 117845041088275939327 177917354031751407391 314422407899058274303 342821937246779184127 (extendProducts ([117845041088275939327,177917354031751407391,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther) 342821937246779184127)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock128Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 117845041088275939327 177917354031751407391 314422407899058274303 342821937246779184127 (extendProducts ([117845041088275939327,177917354031751407391,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther) 342821937246779184127)).drop 2).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 117845041088275939327 177917354031751407391 314422407899058274303 342821937246779184127 (extendProducts ([117845041088275939327,177917354031751407391,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther) 342821937246779184127)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock128Head0SplitS0SplitT2 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 117845041088275939327 177917354031751407391 314422407899058274303 342821937246779184127 (extendProducts ([117845041088275939327,177917354031751407391,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther) 342821937246779184127)).drop 5).take 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 117845041088275939327 177917354031751407391 314422407899058274303 342821937246779184127 (extendProducts ([117845041088275939327,177917354031751407391,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther) 342821937246779184127)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock128Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 40509232342592651263 117845041088275939327 177917354031751407391 314422407899058274303 342821937246779184127 (extendProducts ([117845041088275939327,177917354031751407391,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther) 342821937246779184127)).drop 13).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 117845041088275939327 177917354031751407391 314422407899058274303 342821937246779184127 (extendProducts ([117845041088275939327,177917354031751407391,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther) 342821937246779184127)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock128Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 117845041088275939327 177917354031751407391 314422407899058274303 342821937246779184127 (extendProducts ([117845041088275939327,177917354031751407391,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther) 342821937246779184127) = true := by
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeFirstFartherBlock128Head0SplitS0SplitT0
    (all_of_parent_slice (i := 2) (k := 3) nearEightLargeFirstFartherBlock128Head0SplitS0SplitT1
    (all_of_parent_slice (i := 5) (k := 8) nearEightLargeFirstFartherBlock128Head0SplitS0SplitT2
    (nearEightLargeFirstFartherBlock128Head0SplitS0SplitTail)))

theorem nearEightLargeFirstFartherBlock128Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 117845041088275939327 177917354031751407391 314422407899058274303 ([117845041088275939327,177917354031751407391,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 117845041088275939327 177917354031751407391 314422407899058274303 ([117845041088275939327,177917354031751407391,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 40509232342592651263 117845041088275939327 177917354031751407391 314422407899058274303 ([117845041088275939327,177917354031751407391,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1 = [342821937246779184127])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstFartherBlock128Head0SplitS0Split)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
