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

theorem modularFirstFartherHeads89Row0Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (81018465710462545231,177917354031751407391,574669824898593973831) = true := by
  decide +kernel

theorem modularFirstFartherHeads89Row1Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (81018465710462545231,177917354031751407391,648147725985517666303) = true := by
  decide +kernel

theorem modularFirstFartherHeads89Row2Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (81018465710462545231,177917354031751407391,842465452428012702013) = true := by
  decide +kernel

theorem modularFirstFartherHeads89Row3Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (81018465710462545231,177917354031751407391,921302829984080986111) = true := by
  decide +kernel

theorem modularFirstFartherHeads89Row4Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (81018465710462545231,177917354031751407391,935394667426513682431) = true := by
  decide +kernel

theorem modularFirstFartherHeads89Row5Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (81018465710462545231,177917354031751407391,942757631008264484863) = true := by
  decide +kernel

theorem modularFirstFartherHeads89Row6Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (81018465710462545231,177917354031751407391,1197513616878056488663) = true := by
  decide +kernel

theorem modularFirstFartherHeads89Row7Complete :
    thresholdHeadCheck 57541523965341613 40509232342592651263 (81018465710462545231,177917354031751407391,1371287748987116736511) = true := by
  decide +kernel

theorem modularFirstFartherHeads89Checked :
    squareFirstFartherHeads89.all (thresholdHeadCheck 57541523965341613 40509232342592651263) = true := by
  simp only [squareFirstFartherHeads89, List.all_cons, List.all_nil, modularFirstFartherHeads89Row0Complete, modularFirstFartherHeads89Row1Complete, modularFirstFartherHeads89Row2Complete, modularFirstFartherHeads89Row3Complete, modularFirstFartherHeads89Row4Complete, modularFirstFartherHeads89Row5Complete, modularFirstFartherHeads89Row6Complete, modularFirstFartherHeads89Row7Complete, Bool.and_self]

theorem modularFirstFartherHeads90Row0Fourth0 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 222800780807521697791 314422407899058274303 (nearPrefixProducts 57541523965341613 40509232342592651263 [81018465710462545231,222800780807521697791,314422407899058274303])).drop 0).take 1).all (thresholdHeadFourthCheck 57541523965341613 40509232342592651263 (81018465710462545231,222800780807521697791,314422407899058274303)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearSquareNumerics
