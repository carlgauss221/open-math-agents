import Erdos1052Z11NearSquareSecondFartherCheck010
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

theorem squareSecondFartherHeads8Row2Complete :
    squareHeadCheck 57541523968855453 40509232342592651263 (62331255119565671263,314422407899058274303,487300670404803166207) = true := by
  decide +kernel

theorem squareSecondFartherHeads8Checked :
    squareSecondFartherHeads8.all (squareHeadCheck 57541523968855453 40509232342592651263) = true := by
  simp only [squareSecondFartherHeads8, List.all_cons, List.all_nil, squareSecondFartherHeads8Row0Complete, squareSecondFartherHeads8Row1Complete, squareSecondFartherHeads8Row2Complete, Bool.and_self]

theorem squareSecondFartherHeads9Row0Complete :
    squareHeadCheck 57541523968855453 40509232342592651263 (62331255119565671263,314422407899058274303,527497616439822516223) = true := by
  decide +kernel

theorem squareSecondFartherHeads9Row1Complete :
    squareHeadCheck 57541523968855453 40509232342592651263 (62331255119565671263,314422407899058274303,574669824898593973831) = true := by
  decide +kernel

theorem squareSecondFartherHeads9Row2Complete :
    squareHeadCheck 57541523968855453 40509232342592651263 (62331255119565671263,314422407899058274303,648147725985517666303) = true := by
  decide +kernel

theorem squareSecondFartherHeads9Row3Complete :
    squareHeadCheck 57541523968855453 40509232342592651263 (62331255119565671263,314422407899058274303,891203123142730227457) = true := by
  decide +kernel

theorem squareSecondFartherHeads9Row4Complete :
    squareHeadCheck 57541523968855453 40509232342592651263 (62331255119565671263,314422407899058274303,921302829984080986111) = true := by
  decide +kernel

theorem squareSecondFartherHeads9Row5Complete :
    squareHeadCheck 57541523968855453 40509232342592651263 (62331255119565671263,314422407899058274303,935394667426513682431) = true := by
  decide +kernel

theorem squareSecondFartherHeads9Row6Complete :
    squareHeadCheck 57541523968855453 40509232342592651263 (62331255119565671263,314422407899058274303,942757631008264484863) = true := by
  decide +kernel

theorem squareSecondFartherHeads9Row7Complete :
    squareHeadCheck 57541523968855453 40509232342592651263 (62331255119565671263,314422407899058274303,1371287748987116736511) = true := by
  decide +kernel

theorem squareSecondFartherHeads9Row8Complete :
    squareHeadCheck 57541523968855453 40509232342592651263 (62331255119565671263,314422407899058274303,1534538522631621049663) = true := by
  decide +kernel

theorem squareSecondFartherHeads9Row9Complete :
    squareHeadCheck 57541523968855453 40509232342592651263 (62331255119565671263,314422407899058274303,1684930904856882839551) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearSquareNumerics
