import Erdos1052Z11NearEightLargeFirstFartherCheck033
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

theorem nearEightLargeFirstFartherBlock55Head1 :
    ((squareFirstFartherHeads55.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads55.drop 1).take 1 = [(70243201813508792023, 202913604079687311403, 498650091216252698623)])
    nearEightLargeFirstFartherBlock55Head1Split

theorem nearEightLargeFirstFartherBlock55Head2SplitS0 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 202913604079687311403 527497616439822516223 ([70243201813508792023,202913604079687311403,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 202913604079687311403 527497616439822516223 ([70243201813508792023,202913604079687311403,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock55Head2SplitS1SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 202913604079687311403 527497616439822516223 648147725985517666303 (extendProducts ([70243201813508792023,202913604079687311403,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther) 648147725985517666303)).drop 0).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 202913604079687311403 527497616439822516223 648147725985517666303 (extendProducts ([70243201813508792023,202913604079687311403,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock55Head2SplitS1SplitT1 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 202913604079687311403 527497616439822516223 648147725985517666303 (extendProducts ([70243201813508792023,202913604079687311403,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther) 648147725985517666303)).drop 5).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 202913604079687311403 527497616439822516223 648147725985517666303 (extendProducts ([70243201813508792023,202913604079687311403,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock55Head2SplitS1SplitTail :
    ((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 202913604079687311403 527497616439822516223 648147725985517666303 (extendProducts ([70243201813508792023,202913604079687311403,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther) 648147725985517666303)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 202913604079687311403 527497616439822516223 648147725985517666303 (extendProducts ([70243201813508792023,202913604079687311403,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock55Head2SplitS1Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 202913604079687311403 527497616439822516223 648147725985517666303 (extendProducts ([70243201813508792023,202913604079687311403,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther) 648147725985517666303) = true := by
  exact all_of_parent_slice (i := 0) (k := 5) nearEightLargeFirstFartherBlock55Head2SplitS1SplitT0
    (all_of_parent_slice (i := 5) (k := 5) nearEightLargeFirstFartherBlock55Head2SplitS1SplitT1
    (nearEightLargeFirstFartherBlock55Head2SplitS1SplitTail))

theorem nearEightLargeFirstFartherBlock55Head2SplitS1 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 202913604079687311403 527497616439822516223 ([70243201813508792023,202913604079687311403,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 202913604079687311403 527497616439822516223 ([70243201813508792023,202913604079687311403,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 202913604079687311403 527497616439822516223 ([70243201813508792023,202913604079687311403,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther)).drop 1).take 1 = [648147725985517666303])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstFartherBlock55Head2SplitS1Split)

theorem nearEightLargeFirstFartherBlock55Head2SplitS2 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 202913604079687311403 527497616439822516223 ([70243201813508792023,202913604079687311403,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther)).drop 2).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 202913604079687311403 527497616439822516223 ([70243201813508792023,202913604079687311403,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock55Head2SplitS3 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 202913604079687311403 527497616439822516223 ([70243201813508792023,202913604079687311403,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther)).drop 4).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 202913604079687311403 527497616439822516223 ([70243201813508792023,202913604079687311403,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock55Head2SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 202913604079687311403 527497616439822516223 ([70243201813508792023,202913604079687311403,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther)).drop 9).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 202913604079687311403 527497616439822516223 ([70243201813508792023,202913604079687311403,527497616439822516223].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock55Head2Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (70243201813508792023, 202913604079687311403, 527497616439822516223) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock55Head2SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock55Head2SplitS1
    (all_of_parent_slice (i := 2) (k := 2) nearEightLargeFirstFartherBlock55Head2SplitS2
    (all_of_parent_slice (i := 4) (k := 5) nearEightLargeFirstFartherBlock55Head2SplitS3
    (nearEightLargeFirstFartherBlock55Head2SplitTail))))

theorem nearEightLargeFirstFartherBlock55Head2 :
    ((squareFirstFartherHeads55.drop 2).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads55.drop 2).take 1 = [(70243201813508792023, 202913604079687311403, 527497616439822516223)])
    nearEightLargeFirstFartherBlock55Head2Split


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
