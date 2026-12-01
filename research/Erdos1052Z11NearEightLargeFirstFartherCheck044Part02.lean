import Erdos1052Z11NearEightLargeFirstFartherCheck044Part01
import Erdos1052Z11NearEightLargeFirstFartherCheck043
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

theorem nearEightLargeFirstFartherBlock70Head0SplitS7SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 648147725985517666303 1684930904856882839551 (extendProducts ([81018465710462545231,111400390403704158943,648147725985517666303].foldl extendProducts nearFifthBaseFirstFarther) 1684930904856882839551)).drop 0).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 648147725985517666303 1684930904856882839551 (extendProducts ([81018465710462545231,111400390403704158943,648147725985517666303].foldl extendProducts nearFifthBaseFirstFarther) 1684930904856882839551)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock70Head0SplitS7SplitT1 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 648147725985517666303 1684930904856882839551 (extendProducts ([81018465710462545231,111400390403704158943,648147725985517666303].foldl extendProducts nearFifthBaseFirstFarther) 1684930904856882839551)).drop 5).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 648147725985517666303 1684930904856882839551 (extendProducts ([81018465710462545231,111400390403704158943,648147725985517666303].foldl extendProducts nearFifthBaseFirstFarther) 1684930904856882839551)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock70Head0SplitS7SplitTail :
    ((squareFifthChoices 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 648147725985517666303 1684930904856882839551 (extendProducts ([81018465710462545231,111400390403704158943,648147725985517666303].foldl extendProducts nearFifthBaseFirstFarther) 1684930904856882839551)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 648147725985517666303 1684930904856882839551 (extendProducts ([81018465710462545231,111400390403704158943,648147725985517666303].foldl extendProducts nearFifthBaseFirstFarther) 1684930904856882839551)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock70Head0SplitS7Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 648147725985517666303 1684930904856882839551 (extendProducts ([81018465710462545231,111400390403704158943,648147725985517666303].foldl extendProducts nearFifthBaseFirstFarther) 1684930904856882839551) = true := by
  exact all_of_parent_slice (i := 0) (k := 5) nearEightLargeFirstFartherBlock70Head0SplitS7SplitT0
    (all_of_parent_slice (i := 5) (k := 4) nearEightLargeFirstFartherBlock70Head0SplitS7SplitT1
    (nearEightLargeFirstFartherBlock70Head0SplitS7SplitTail))

theorem nearEightLargeFirstFartherBlock70Head0SplitS7 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 648147725985517666303 ([81018465710462545231,111400390403704158943,648147725985517666303].foldl extendProducts nearFifthBaseFirstFarther)).drop 7).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 648147725985517666303 ([81018465710462545231,111400390403704158943,648147725985517666303].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 648147725985517666303 ([81018465710462545231,111400390403704158943,648147725985517666303].foldl extendProducts nearFifthBaseFirstFarther)).drop 7).take 1 = [1684930904856882839551])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstFartherBlock70Head0SplitS7Split)

theorem nearEightLargeFirstFartherBlock70Head0SplitS8 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 648147725985517666303 ([81018465710462545231,111400390403704158943,648147725985517666303].foldl extendProducts nearFifthBaseFirstFarther)).drop 8).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 648147725985517666303 ([81018465710462545231,111400390403704158943,648147725985517666303].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock70Head0SplitS9 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 648147725985517666303 ([81018465710462545231,111400390403704158943,648147725985517666303].foldl extendProducts nearFifthBaseFirstFarther)).drop 9).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 648147725985517666303 ([81018465710462545231,111400390403704158943,648147725985517666303].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock70Head0SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 648147725985517666303 ([81018465710462545231,111400390403704158943,648147725985517666303].foldl extendProducts nearFifthBaseFirstFarther)).drop 14).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 648147725985517666303 ([81018465710462545231,111400390403704158943,648147725985517666303].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock70Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (81018465710462545231, 111400390403704158943, 648147725985517666303) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock70Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock70Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstFartherBlock70Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstFartherBlock70Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstFartherBlock70Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeFirstFartherBlock70Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 1) nearEightLargeFirstFartherBlock70Head0SplitS6
    (all_of_parent_slice (i := 7) (k := 1) nearEightLargeFirstFartherBlock70Head0SplitS7
    (all_of_parent_slice (i := 8) (k := 1) nearEightLargeFirstFartherBlock70Head0SplitS8
    (all_of_parent_slice (i := 9) (k := 5) nearEightLargeFirstFartherBlock70Head0SplitS9
    (nearEightLargeFirstFartherBlock70Head0SplitTail))))))))))

theorem nearEightLargeFirstFartherBlock70Head0 :
    ((squareFirstFartherHeads70.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads70.drop 0).take 1 = [(81018465710462545231, 111400390403704158943, 648147725985517666303)])
    nearEightLargeFirstFartherBlock70Head0Split

theorem nearEightLargeFirstFartherBlock70Tail :
    (squareFirstFartherHeads70.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock70 :
    squareFirstFartherHeads70.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock70Head0
    (nearEightLargeFirstFartherBlock70Tail)

theorem nearEightLargeFirstFartherBlock71Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 921302829984080986111 935394667426513682431 (extendProducts ([81018465710462545231,111400390403704158943,921302829984080986111].foldl extendProducts nearFifthBaseFirstFarther) 935394667426513682431)).drop 0).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 921302829984080986111 935394667426513682431 (extendProducts ([81018465710462545231,111400390403704158943,921302829984080986111].foldl extendProducts nearFifthBaseFirstFarther) 935394667426513682431)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock71Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 921302829984080986111 935394667426513682431 (extendProducts ([81018465710462545231,111400390403704158943,921302829984080986111].foldl extendProducts nearFifthBaseFirstFarther) 935394667426513682431)).drop 5).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 921302829984080986111 935394667426513682431 (extendProducts ([81018465710462545231,111400390403704158943,921302829984080986111].foldl extendProducts nearFifthBaseFirstFarther) 935394667426513682431)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock71Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 921302829984080986111 935394667426513682431 (extendProducts ([81018465710462545231,111400390403704158943,921302829984080986111].foldl extendProducts nearFifthBaseFirstFarther) 935394667426513682431)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 921302829984080986111 935394667426513682431 (extendProducts ([81018465710462545231,111400390403704158943,921302829984080986111].foldl extendProducts nearFifthBaseFirstFarther) 935394667426513682431)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock71Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 921302829984080986111 935394667426513682431 (extendProducts ([81018465710462545231,111400390403704158943,921302829984080986111].foldl extendProducts nearFifthBaseFirstFarther) 935394667426513682431) = true := by
  exact all_of_parent_slice (i := 0) (k := 5) nearEightLargeFirstFartherBlock71Head0SplitS0SplitT0
    (all_of_parent_slice (i := 5) (k := 5) nearEightLargeFirstFartherBlock71Head0SplitS0SplitT1
    (nearEightLargeFirstFartherBlock71Head0SplitS0SplitTail))

theorem nearEightLargeFirstFartherBlock71Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 921302829984080986111 ([81018465710462545231,111400390403704158943,921302829984080986111].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 921302829984080986111 ([81018465710462545231,111400390403704158943,921302829984080986111].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 921302829984080986111 ([81018465710462545231,111400390403704158943,921302829984080986111].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1 = [935394667426513682431])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstFartherBlock71Head0SplitS0Split)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
