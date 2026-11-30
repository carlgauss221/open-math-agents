import Erdos1052Z11NearSquareFirstFartherCheck025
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

theorem squareFirstFartherHeads24Row14Complete :
    squareHeadCheck 57541523965341613 40509232342592651263 (62331255119565671263,648147725985517666303,935394667426513682431) = true := by
  decide +kernel

theorem squareFirstFartherHeads24Row15Complete :
    squareHeadCheck 57541523965341613 40509232342592651263 (62331255119565671263,648147725985517666303,942757631008264484863) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearSquareNumerics
