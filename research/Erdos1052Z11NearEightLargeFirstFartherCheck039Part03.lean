import Erdos1052Z11NearEightLargeFirstFartherCheck039Part02
import Erdos1052Z11NearEightLargeFirstFartherCheck038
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

theorem nearEightLargeFirstFartherBlock63Head0SplitS2 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 383634630657928331263 487300670404803166207 ([70243201813508792023,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)).drop 2).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 383634630657928331263 487300670404803166207 ([70243201813508792023,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock63Head0SplitS3 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 383634630657928331263 487300670404803166207 ([70243201813508792023,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)).drop 4).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 383634630657928331263 487300670404803166207 ([70243201813508792023,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock63Head0SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 383634630657928331263 487300670404803166207 ([70243201813508792023,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)).drop 9).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 383634630657928331263 487300670404803166207 ([70243201813508792023,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock63Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (70243201813508792023, 383634630657928331263, 487300670404803166207) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock63Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock63Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 2) nearEightLargeFirstFartherBlock63Head0SplitS2
    (all_of_parent_slice (i := 4) (k := 5) nearEightLargeFirstFartherBlock63Head0SplitS3
    (nearEightLargeFirstFartherBlock63Head0SplitTail))))

theorem nearEightLargeFirstFartherBlock63Head0 :
    ((squareFirstFartherHeads63.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads63.drop 0).take 1 = [(70243201813508792023, 383634630657928331263, 487300670404803166207)])
    nearEightLargeFirstFartherBlock63Head0Split

theorem nearEightLargeFirstFartherBlock63Head1SplitS0 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 383634630657928331263 498650091216252698623 ([70243201813508792023,383634630657928331263,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 383634630657928331263 498650091216252698623 ([70243201813508792023,383634630657928331263,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock63Head1SplitS1 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 383634630657928331263 498650091216252698623 ([70243201813508792023,383634630657928331263,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 383634630657928331263 498650091216252698623 ([70243201813508792023,383634630657928331263,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock63Head1SplitS2 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 383634630657928331263 498650091216252698623 ([70243201813508792023,383634630657928331263,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther)).drop 2).take 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 383634630657928331263 498650091216252698623 ([70243201813508792023,383634630657928331263,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock63Head1SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 383634630657928331263 498650091216252698623 ([70243201813508792023,383634630657928331263,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther)).drop 9).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 70243201813508792023 383634630657928331263 498650091216252698623 ([70243201813508792023,383634630657928331263,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock63Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (70243201813508792023, 383634630657928331263, 498650091216252698623) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock63Head1SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock63Head1SplitS1
    (all_of_parent_slice (i := 2) (k := 7) nearEightLargeFirstFartherBlock63Head1SplitS2
    (nearEightLargeFirstFartherBlock63Head1SplitTail)))

theorem nearEightLargeFirstFartherBlock63Head1 :
    ((squareFirstFartherHeads63.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads63.drop 1).take 1 = [(70243201813508792023, 383634630657928331263, 498650091216252698623)])
    nearEightLargeFirstFartherBlock63Head1Split


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
