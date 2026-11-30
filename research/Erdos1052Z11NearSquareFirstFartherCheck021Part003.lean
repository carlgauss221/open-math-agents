import Erdos1052Z11NearSquareFirstFartherCheck020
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

theorem squareFirstFartherHeads20Row8Fourth0 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 383634630657928331263 487300670404803166207 (nearPrefixProducts 57541523965341613 40509232342592651263 [62331255119565671263,383634630657928331263,487300670404803166207])).drop 0).take 3).all (squareHeadFourthCheck 57541523965341613 40509232342592651263 (62331255119565671263,383634630657928331263,487300670404803166207)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearSquareNumerics
