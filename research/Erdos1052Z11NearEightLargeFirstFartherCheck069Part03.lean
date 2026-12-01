import Erdos1052Z11NearEightLargeFirstFartherCheck069Part02
import Erdos1052Z11NearEightLargeFirstFartherCheck068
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

theorem nearEightLargeFirstFartherBlock106Head1SplitS1 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 104485412229994807747 117845041088275939327 498650091216252698623 ([104485412229994807747,117845041088275939327,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 104485412229994807747 117845041088275939327 498650091216252698623 ([104485412229994807747,117845041088275939327,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock106Head1SplitS2 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 104485412229994807747 117845041088275939327 498650091216252698623 ([104485412229994807747,117845041088275939327,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther)).drop 2).take 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 104485412229994807747 117845041088275939327 498650091216252698623 ([104485412229994807747,117845041088275939327,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock106Head1SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 104485412229994807747 117845041088275939327 498650091216252698623 ([104485412229994807747,117845041088275939327,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther)).drop 9).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 104485412229994807747 117845041088275939327 498650091216252698623 ([104485412229994807747,117845041088275939327,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock106Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (104485412229994807747, 117845041088275939327, 498650091216252698623) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock106Head1SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock106Head1SplitS1
    (all_of_parent_slice (i := 2) (k := 7) nearEightLargeFirstFartherBlock106Head1SplitS2
    (nearEightLargeFirstFartherBlock106Head1SplitTail)))

theorem nearEightLargeFirstFartherBlock106Head1 :
    ((squareFirstFartherHeads106.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads106.drop 1).take 1 = [(104485412229994807747, 117845041088275939327, 498650091216252698623)])
    nearEightLargeFirstFartherBlock106Head1Split

theorem nearEightLargeFirstFartherBlock106Head2SplitS0 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 104485412229994807747 117845041088275939327 527497616439822516223 ([104485412229994807747,117845041088275939327,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 104485412229994807747 117845041088275939327 527497616439822516223 ([104485412229994807747,117845041088275939327,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock106Head2SplitS1 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 104485412229994807747 117845041088275939327 527497616439822516223 ([104485412229994807747,117845041088275939327,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther)).drop 1).take 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 104485412229994807747 117845041088275939327 527497616439822516223 ([104485412229994807747,117845041088275939327,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock106Head2SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 104485412229994807747 117845041088275939327 527497616439822516223 ([104485412229994807747,117845041088275939327,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther)).drop 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 104485412229994807747 117845041088275939327 527497616439822516223 ([104485412229994807747,117845041088275939327,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock106Head2Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (104485412229994807747, 117845041088275939327, 527497616439822516223) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock106Head2SplitS0
    (all_of_parent_slice (i := 1) (k := 7) nearEightLargeFirstFartherBlock106Head2SplitS1
    (nearEightLargeFirstFartherBlock106Head2SplitTail))

theorem nearEightLargeFirstFartherBlock106Head2 :
    ((squareFirstFartherHeads106.drop 2).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads106.drop 2).take 1 = [(104485412229994807747, 117845041088275939327, 527497616439822516223)])
    nearEightLargeFirstFartherBlock106Head2Split

theorem nearEightLargeFirstFartherBlock106Head3 :
    ((squareFirstFartherHeads106.drop 3).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
