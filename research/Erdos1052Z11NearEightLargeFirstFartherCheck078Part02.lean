import Erdos1052Z11NearEightLargeFirstFartherCheck078Part01
import Erdos1052Z11NearEightLargeFirstFartherCheck077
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

theorem nearEightLargeFirstFartherBlock118Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (111400390403704158943, 117845041088275939327, 383634630657928331263) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock118Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock118Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstFartherBlock118Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstFartherBlock118Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstFartherBlock118Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeFirstFartherBlock118Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 8) nearEightLargeFirstFartherBlock118Head0SplitS6
    (nearEightLargeFirstFartherBlock118Head0SplitTail)))))))

theorem nearEightLargeFirstFartherBlock118Head0 :
    ((squareFirstFartherHeads118.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads118.drop 0).take 1 = [(111400390403704158943, 117845041088275939327, 383634630657928331263)])
    nearEightLargeFirstFartherBlock118Head0Split

theorem nearEightLargeFirstFartherBlock118Tail :
    (squareFirstFartherHeads118.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock118 :
    squareFirstFartherHeads118.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock118Head0
    (nearEightLargeFirstFartherBlock118Tail)

theorem nearEightLargeFirstFartherBlock119Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 487300670404803166207 527497616439822516223 (extendProducts ([111400390403704158943,117845041088275939327,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther) 527497616439822516223)).drop 0).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 487300670404803166207 527497616439822516223 (extendProducts ([111400390403704158943,117845041088275939327,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther) 527497616439822516223)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock119Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 487300670404803166207 527497616439822516223 (extendProducts ([111400390403704158943,117845041088275939327,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther) 527497616439822516223)).drop 5).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 487300670404803166207 527497616439822516223 (extendProducts ([111400390403704158943,117845041088275939327,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther) 527497616439822516223)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock119Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 487300670404803166207 527497616439822516223 (extendProducts ([111400390403704158943,117845041088275939327,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther) 527497616439822516223)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 487300670404803166207 527497616439822516223 (extendProducts ([111400390403704158943,117845041088275939327,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther) 527497616439822516223)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock119Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 487300670404803166207 527497616439822516223 (extendProducts ([111400390403704158943,117845041088275939327,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther) 527497616439822516223) = true := by
  exact all_of_parent_slice (i := 0) (k := 5) nearEightLargeFirstFartherBlock119Head0SplitS0SplitT0
    (all_of_parent_slice (i := 5) (k := 5) nearEightLargeFirstFartherBlock119Head0SplitS0SplitT1
    (nearEightLargeFirstFartherBlock119Head0SplitS0SplitTail))

theorem nearEightLargeFirstFartherBlock119Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 487300670404803166207 ([111400390403704158943,117845041088275939327,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 487300670404803166207 ([111400390403704158943,117845041088275939327,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 487300670404803166207 ([111400390403704158943,117845041088275939327,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1 = [527497616439822516223])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstFartherBlock119Head0SplitS0Split)

theorem nearEightLargeFirstFartherBlock119Head0SplitS1 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 487300670404803166207 ([111400390403704158943,117845041088275939327,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 487300670404803166207 ([111400390403704158943,117845041088275939327,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock119Head0SplitS2 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 487300670404803166207 ([111400390403704158943,117845041088275939327,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)).drop 2).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 487300670404803166207 ([111400390403704158943,117845041088275939327,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock119Head0SplitS3 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 487300670404803166207 ([111400390403704158943,117845041088275939327,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)).drop 4).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 487300670404803166207 ([111400390403704158943,117845041088275939327,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock119Head0SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 487300670404803166207 ([111400390403704158943,117845041088275939327,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)).drop 10).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 111400390403704158943 117845041088275939327 487300670404803166207 ([111400390403704158943,117845041088275939327,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock119Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (111400390403704158943, 117845041088275939327, 487300670404803166207) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock119Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock119Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 2) nearEightLargeFirstFartherBlock119Head0SplitS2
    (all_of_parent_slice (i := 4) (k := 6) nearEightLargeFirstFartherBlock119Head0SplitS3
    (nearEightLargeFirstFartherBlock119Head0SplitTail))))

theorem nearEightLargeFirstFartherBlock119Head0 :
    ((squareFirstFartherHeads119.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads119.drop 0).take 1 = [(111400390403704158943, 117845041088275939327, 487300670404803166207)])
    nearEightLargeFirstFartherBlock119Head0Split


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
