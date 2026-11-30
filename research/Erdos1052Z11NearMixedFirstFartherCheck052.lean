import Erdos1052Z11NearMixedFirstFartherCheck051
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

theorem modularFirstFartherHeads106Row1Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (104485412229994807747,117845041088275939327,498650091216252698623) = true := by
  decide +kernel

theorem modularFirstFartherHeads106Row2Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (104485412229994807747,117845041088275939327,527497616439822516223) = true := by
  decide +kernel

theorem modularFirstFartherHeads106Row3Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (104485412229994807747,117845041088275939327,648147725985517666303) = true := by
  decide +kernel

theorem modularFirstFartherHeads106Row4Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (104485412229994807747,117845041088275939327,842465452428012702013) = true := by
  decide +kernel

theorem modularFirstFartherHeads106Row5Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (104485412229994807747,117845041088275939327,921302829984080986111) = true := by
  decide +kernel

theorem modularFirstFartherHeads106Row6Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (104485412229994807747,117845041088275939327,942757631008264484863) = true := by
  decide +kernel

theorem modularFirstFartherHeads106Row7Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (104485412229994807747,117845041088275939327,1371287748987116736511) = true := by
  decide +kernel

theorem modularFirstFartherHeads106Checked :
    squareFirstFartherHeads106.all (thresholdHeadCheck 57541523965341613 40509232342592651263) = true := by
  simp only [squareFirstFartherHeads106, List.all_cons, List.all_nil, modularFirstFartherHeads106Row0Complete, modularFirstFartherHeads106Row1Complete, modularFirstFartherHeads106Row2Complete, modularFirstFartherHeads106Row3Complete, modularFirstFartherHeads106Row4Complete, modularFirstFartherHeads106Row5Complete, modularFirstFartherHeads106Row6Complete, modularFirstFartherHeads106Row7Complete, Bool.and_self]

theorem modularFirstFartherHeads107Row0Fourth0 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 104485412229994807747 177917354031751407391 202913604079687311403 (nearPrefixProducts 57541523965341613 40509232342592651263 [104485412229994807747,177917354031751407391,202913604079687311403])).drop 0).take 5).all (thresholdHeadFourthCheck 57541523965341613 40509232342592651263 (104485412229994807747,177917354031751407391,202913604079687311403)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearSquareNumerics
