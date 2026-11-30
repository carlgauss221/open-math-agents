import Erdos1052Z11NearModuloTraversal
import Erdos1052Z11NearSquareFirstFartherHeads

namespace OMA.Erdos1052Z11NearSquareNumerics

open OMA.Erdos1052Z11NearSquareEarlyTraversal (squareHeads squareFourthChoices squareFifthChoices)
open OMA.Erdos1052Z11NearModuloTraversal
  (thresholdProfileCheck thresholdHeadCheck thresholdHeadFourthCheck thresholdAtFifth thresholdAtFourth)
open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)
open OMA.Erdos1052Z11NearExactTwelveBeforeEighth (all_of_parent_slice)

set_option maxRecDepth 45000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem modularFirstFartherHeads85Row0Fourth1 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 177917354031751407391 342821937246779184127 (nearPrefixProducts 57541523965341613 40509232342592651263 [81018465710462545231,177917354031751407391,342821937246779184127])).drop 1).take 2).all (thresholdHeadFourthCheck 57541523965341613 40509232342592651263 (81018465710462545231,177917354031751407391,342821937246779184127)) = true := by
  decide +kernel

theorem modularFirstFartherHeads85Row0Fourth2 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 177917354031751407391 342821937246779184127 (nearPrefixProducts 57541523965341613 40509232342592651263 [81018465710462545231,177917354031751407391,342821937246779184127])).drop 3).take 2).all (thresholdHeadFourthCheck 57541523965341613 40509232342592651263 (81018465710462545231,177917354031751407391,342821937246779184127)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearSquareNumerics
