import Erdos1052Z11NearEightLargeFirstFartherCheck055Part03
import Erdos1052Z11NearEightLargeFirstFartherCheck054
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

theorem nearEightLargeFirstFartherBlock85Head0SplitS6SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 81018465710462545231 177917354031751407391 342821937246779184127 921302829984080986111 (extendProducts ([81018465710462545231,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 921302829984080986111)).drop 0).take 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 177917354031751407391 342821937246779184127 921302829984080986111 (extendProducts ([81018465710462545231,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 921302829984080986111)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock85Head0SplitS6SplitT1 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 81018465710462545231 177917354031751407391 342821937246779184127 921302829984080986111 (extendProducts ([81018465710462545231,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 921302829984080986111)).drop 8).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 177917354031751407391 342821937246779184127 921302829984080986111 (extendProducts ([81018465710462545231,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 921302829984080986111)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock85Head0SplitS6SplitTail :
    ((squareFifthChoices 57541523965341613 40509232342592651263 81018465710462545231 177917354031751407391 342821937246779184127 921302829984080986111 (extendProducts ([81018465710462545231,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 921302829984080986111)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 177917354031751407391 342821937246779184127 921302829984080986111 (extendProducts ([81018465710462545231,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 921302829984080986111)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock85Head0SplitS6Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 177917354031751407391 342821937246779184127 921302829984080986111 (extendProducts ([81018465710462545231,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 921302829984080986111) = true := by
  exact all_of_parent_slice (i := 0) (k := 8) nearEightLargeFirstFartherBlock85Head0SplitS6SplitT0
    (all_of_parent_slice (i := 8) (k := 2) nearEightLargeFirstFartherBlock85Head0SplitS6SplitT1
    (nearEightLargeFirstFartherBlock85Head0SplitS6SplitTail))

theorem nearEightLargeFirstFartherBlock85Head0SplitS6 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 177917354031751407391 342821937246779184127 ([81018465710462545231,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)).drop 6).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 177917354031751407391 342821937246779184127 ([81018465710462545231,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 177917354031751407391 342821937246779184127 ([81018465710462545231,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)).drop 6).take 1 = [921302829984080986111])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstFartherBlock85Head0SplitS6Split)

theorem nearEightLargeFirstFartherBlock85Head0SplitS7 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 177917354031751407391 342821937246779184127 ([81018465710462545231,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)).drop 7).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 177917354031751407391 342821937246779184127 ([81018465710462545231,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock85Head0SplitS8 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 177917354031751407391 342821937246779184127 ([81018465710462545231,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)).drop 8).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 177917354031751407391 342821937246779184127 ([81018465710462545231,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearEightLargePrefixTraversal
