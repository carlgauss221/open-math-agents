import Erdos1052Z11NearEightLargeFirstFartherCheck042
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

theorem nearEightLargeFirstFartherBlock68Head0SplitS2 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 487300670404803166207 ([81018465710462545231,111400390403704158943,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 487300670404803166207 ([81018465710462545231,111400390403704158943,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 487300670404803166207 ([81018465710462545231,111400390403704158943,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)).drop 2).take 1 = [1545350439897193424527])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstFartherBlock68Head0SplitS2Split)

theorem nearEightLargeFirstFartherBlock68Head0SplitS3SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 487300670404803166207 1684930904856882839551 (extendProducts ([81018465710462545231,111400390403704158943,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther) 1684930904856882839551)).drop 0).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 487300670404803166207 1684930904856882839551 (extendProducts ([81018465710462545231,111400390403704158943,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther) 1684930904856882839551)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock68Head0SplitS3SplitT1 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 487300670404803166207 1684930904856882839551 (extendProducts ([81018465710462545231,111400390403704158943,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther) 1684930904856882839551)).drop 6).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 487300670404803166207 1684930904856882839551 (extendProducts ([81018465710462545231,111400390403704158943,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther) 1684930904856882839551)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock68Head0SplitS3SplitTail :
    ((squareFifthChoices 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 487300670404803166207 1684930904856882839551 (extendProducts ([81018465710462545231,111400390403704158943,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther) 1684930904856882839551)).drop 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 487300670404803166207 1684930904856882839551 (extendProducts ([81018465710462545231,111400390403704158943,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther) 1684930904856882839551)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock68Head0SplitS3Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 487300670404803166207 1684930904856882839551 (extendProducts ([81018465710462545231,111400390403704158943,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther) 1684930904856882839551) = true := by
  exact all_of_parent_slice (i := 0) (k := 6) nearEightLargeFirstFartherBlock68Head0SplitS3SplitT0
    (all_of_parent_slice (i := 6) (k := 2) nearEightLargeFirstFartherBlock68Head0SplitS3SplitT1
    (nearEightLargeFirstFartherBlock68Head0SplitS3SplitTail))

theorem nearEightLargeFirstFartherBlock68Head0SplitS3 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 487300670404803166207 ([81018465710462545231,111400390403704158943,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)).drop 3).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 487300670404803166207 ([81018465710462545231,111400390403704158943,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 487300670404803166207 ([81018465710462545231,111400390403704158943,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)).drop 3).take 1 = [1684930904856882839551])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstFartherBlock68Head0SplitS3Split)

theorem nearEightLargeFirstFartherBlock68Head0SplitS4SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 487300670404803166207 1729323243444820508671 (extendProducts ([81018465710462545231,111400390403704158943,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther) 1729323243444820508671)).drop 0).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 487300670404803166207 1729323243444820508671 (extendProducts ([81018465710462545231,111400390403704158943,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther) 1729323243444820508671)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock68Head0SplitS4SplitT1 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 487300670404803166207 1729323243444820508671 (extendProducts ([81018465710462545231,111400390403704158943,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther) 1729323243444820508671)).drop 6).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 487300670404803166207 1729323243444820508671 (extendProducts ([81018465710462545231,111400390403704158943,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther) 1729323243444820508671)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock68Head0SplitS4SplitTail :
    ((squareFifthChoices 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 487300670404803166207 1729323243444820508671 (extendProducts ([81018465710462545231,111400390403704158943,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther) 1729323243444820508671)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 487300670404803166207 1729323243444820508671 (extendProducts ([81018465710462545231,111400390403704158943,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther) 1729323243444820508671)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock68Head0SplitS4Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 487300670404803166207 1729323243444820508671 (extendProducts ([81018465710462545231,111400390403704158943,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther) 1729323243444820508671) = true := by
  exact all_of_parent_slice (i := 0) (k := 6) nearEightLargeFirstFartherBlock68Head0SplitS4SplitT0
    (all_of_parent_slice (i := 6) (k := 3) nearEightLargeFirstFartherBlock68Head0SplitS4SplitT1
    (nearEightLargeFirstFartherBlock68Head0SplitS4SplitTail))

theorem nearEightLargeFirstFartherBlock68Head0SplitS4 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 487300670404803166207 ([81018465710462545231,111400390403704158943,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)).drop 4).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 487300670404803166207 ([81018465710462545231,111400390403704158943,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 487300670404803166207 ([81018465710462545231,111400390403704158943,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)).drop 4).take 1 = [1729323243444820508671])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstFartherBlock68Head0SplitS4Split)

theorem nearEightLargeFirstFartherBlock68Head0SplitS5 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 487300670404803166207 ([81018465710462545231,111400390403704158943,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)).drop 5).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 487300670404803166207 ([81018465710462545231,111400390403704158943,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock68Head0SplitS6 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 487300670404803166207 ([81018465710462545231,111400390403704158943,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)).drop 6).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 487300670404803166207 ([81018465710462545231,111400390403704158943,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock68Head0SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 487300670404803166207 ([81018465710462545231,111400390403704158943,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)).drop 12).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 487300670404803166207 ([81018465710462545231,111400390403704158943,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock68Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (81018465710462545231, 111400390403704158943, 487300670404803166207) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock68Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock68Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstFartherBlock68Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstFartherBlock68Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstFartherBlock68Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeFirstFartherBlock68Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 6) nearEightLargeFirstFartherBlock68Head0SplitS6
    (nearEightLargeFirstFartherBlock68Head0SplitTail)))))))

theorem nearEightLargeFirstFartherBlock68Head0 :
    ((squareFirstFartherHeads68.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads68.drop 0).take 1 = [(81018465710462545231, 111400390403704158943, 487300670404803166207)])
    nearEightLargeFirstFartherBlock68Head0Split

theorem nearEightLargeFirstFartherBlock68Tail :
    (squareFirstFartherHeads68.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock68 :
    squareFirstFartherHeads68.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock68Head0
    (nearEightLargeFirstFartherBlock68Tail)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
