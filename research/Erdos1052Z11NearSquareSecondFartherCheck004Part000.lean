import Erdos1052Z11NearSquareSecondFartherCheck003
import Erdos1052Z11NearSquareSecondFartherHeads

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

theorem squareSecondFartherHeads2Row2Complete :
    squareHeadCheck 57541523968855453 40509232342592651263 (62331255119565671263,177917354031751407391,942757631008264484863) = true := by
  decide +kernel

theorem squareSecondFartherHeads2Checked :
    squareSecondFartherHeads2.all (squareHeadCheck 57541523968855453 40509232342592651263) = true := by
  simp only [squareSecondFartherHeads2, List.all_cons, List.all_nil, squareSecondFartherHeads2Row0Complete, squareSecondFartherHeads2Row1Complete, squareSecondFartherHeads2Row2Complete, Bool.and_self]

theorem squareSecondFartherHeads3Row0Complete :
    squareHeadCheck 57541523968855453 40509232342592651263 (62331255119565671263,177917354031751407391,1371287748987116736511) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearSquareNumerics
