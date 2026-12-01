import Erdos1052Z11NearEightLargeFirstFartherCheck033Part01
import Erdos1052Z11NearEightLargeFirstFartherCheck032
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

theorem nearEightLargeFirstFartherBlock55Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 202913604079687311403 487300670404803166207 ([70243201813508792023,202913604079687311403,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 202913604079687311403 487300670404803166207 ([70243201813508792023,202913604079687311403,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock55Head0SplitS1 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 202913604079687311403 487300670404803166207 ([70243201813508792023,202913604079687311403,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 202913604079687311403 487300670404803166207 ([70243201813508792023,202913604079687311403,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock55Head0SplitS2 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 202913604079687311403 487300670404803166207 ([70243201813508792023,202913604079687311403,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 202913604079687311403 487300670404803166207 ([70243201813508792023,202913604079687311403,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock55Head0SplitS3SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 202913604079687311403 487300670404803166207 648147725985517666303 (extendProducts ([70243201813508792023,202913604079687311403,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther) 648147725985517666303)).drop 0).take 7).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 202913604079687311403 487300670404803166207 648147725985517666303 (extendProducts ([70243201813508792023,202913604079687311403,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock55Head0SplitS3SplitT1 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 202913604079687311403 487300670404803166207 648147725985517666303 (extendProducts ([70243201813508792023,202913604079687311403,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther) 648147725985517666303)).drop 7).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 202913604079687311403 487300670404803166207 648147725985517666303 (extendProducts ([70243201813508792023,202913604079687311403,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock55Head0SplitS3SplitTail :
    ((squareFifthChoices 57541523965341613 40509232342592651263 70243201813508792023 202913604079687311403 487300670404803166207 648147725985517666303 (extendProducts ([70243201813508792023,202913604079687311403,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther) 648147725985517666303)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 202913604079687311403 487300670404803166207 648147725985517666303 (extendProducts ([70243201813508792023,202913604079687311403,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock55Head0SplitS3Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 202913604079687311403 487300670404803166207 648147725985517666303 (extendProducts ([70243201813508792023,202913604079687311403,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther) 648147725985517666303) = true := by
  exact all_of_parent_slice (i := 0) (k := 7) nearEightLargeFirstFartherBlock55Head0SplitS3SplitT0
    (all_of_parent_slice (i := 7) (k := 3) nearEightLargeFirstFartherBlock55Head0SplitS3SplitT1
    (nearEightLargeFirstFartherBlock55Head0SplitS3SplitTail))

theorem nearEightLargeFirstFartherBlock55Head0SplitS3 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 202913604079687311403 487300670404803166207 ([70243201813508792023,202913604079687311403,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)).drop 3).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 202913604079687311403 487300670404803166207 ([70243201813508792023,202913604079687311403,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 202913604079687311403 487300670404803166207 ([70243201813508792023,202913604079687311403,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)).drop 3).take 1 = [648147725985517666303])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstFartherBlock55Head0SplitS3Split)

theorem nearEightLargeFirstFartherBlock55Head0SplitS4 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 202913604079687311403 487300670404803166207 ([70243201813508792023,202913604079687311403,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)).drop 4).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 202913604079687311403 487300670404803166207 ([70243201813508792023,202913604079687311403,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock55Head0SplitS5 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 202913604079687311403 487300670404803166207 ([70243201813508792023,202913604079687311403,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)).drop 6).take 4).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 202913604079687311403 487300670404803166207 ([70243201813508792023,202913604079687311403,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock55Head0SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 202913604079687311403 487300670404803166207 ([70243201813508792023,202913604079687311403,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)).drop 10).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 202913604079687311403 487300670404803166207 ([70243201813508792023,202913604079687311403,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock55Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (70243201813508792023, 202913604079687311403, 487300670404803166207) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock55Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock55Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstFartherBlock55Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstFartherBlock55Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 2) nearEightLargeFirstFartherBlock55Head0SplitS4
    (all_of_parent_slice (i := 6) (k := 4) nearEightLargeFirstFartherBlock55Head0SplitS5
    (nearEightLargeFirstFartherBlock55Head0SplitTail))))))

theorem nearEightLargeFirstFartherBlock55Head0 :
    ((squareFirstFartherHeads55.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads55.drop 0).take 1 = [(70243201813508792023, 202913604079687311403, 487300670404803166207)])
    nearEightLargeFirstFartherBlock55Head0Split


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
