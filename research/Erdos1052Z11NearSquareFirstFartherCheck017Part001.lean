import Erdos1052Z11NearSquareFirstFartherCheck017Part000
import Erdos1052Z11NearSquareFirstFartherCheck016
import Erdos1052Z11NearSquareFirstFartherHeads

namespace OMA.Erdos1052Z11NearSquareNumerics

open OMA.Erdos1052Z11NearSquareEarlyTraversal (squareHeads squareFourthChoices squareFifthChoices)
open OMA.Erdos1052Z11NearSquareTraversal
  (squareProfileCheck squareHeadCheck squareHeadFourthCheck squareAtFifth squareAtFourth)
open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)
open OMA.Erdos1052Z11NearExactTwelveBeforeEighth (all_of_parent_slice)

set_option maxRecDepth 45000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem squareFirstFartherHeads16Row1Complete :
    squareHeadCheck 57541523965341613 40509232342592651263 (62331255119565671263,314422407899058274303,498650091216252698623) = true := by
  decide +kernel

theorem squareFirstFartherHeads16Checked :
    squareFirstFartherHeads16.all (squareHeadCheck 57541523965341613 40509232342592651263) = true := by
  simp only [squareFirstFartherHeads16, List.all_cons, List.all_nil, squareFirstFartherHeads16Row0Complete, squareFirstFartherHeads16Row1Complete, Bool.and_self]


end OMA.Erdos1052Z11NearSquareNumerics
