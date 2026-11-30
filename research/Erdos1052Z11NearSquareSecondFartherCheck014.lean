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

theorem squareSecondFartherHeads11Row0Complete :
    squareHeadCheck 57541523968855453 40509232342592651263 (62331255119565671263,383634630657928331263,527497616439822516223) = true := by
  decide +kernel

theorem squareSecondFartherHeads11Row1Complete :
    squareHeadCheck 57541523968855453 40509232342592651263 (62331255119565671263,383634630657928331263,574669824898593973831) = true := by
  decide +kernel

theorem squareSecondFartherHeads11Row2Complete :
    squareHeadCheck 57541523968855453 40509232342592651263 (62331255119565671263,383634630657928331263,648147725985517666303) = true := by
  decide +kernel

theorem squareSecondFartherHeads11Row3Complete :
    squareHeadCheck 57541523968855453 40509232342592651263 (62331255119565671263,383634630657928331263,891203123142730227457) = true := by
  decide +kernel

theorem squareSecondFartherHeads11Row4Complete :
    squareHeadCheck 57541523968855453 40509232342592651263 (62331255119565671263,383634630657928331263,921302829984080986111) = true := by
  decide +kernel

theorem squareSecondFartherHeads11Row5Complete :
    squareHeadCheck 57541523968855453 40509232342592651263 (62331255119565671263,383634630657928331263,935394667426513682431) = true := by
  decide +kernel

theorem squareSecondFartherHeads11Row6Complete :
    squareHeadCheck 57541523968855453 40509232342592651263 (62331255119565671263,383634630657928331263,942757631008264484863) = true := by
  decide +kernel

theorem squareSecondFartherHeads11Row7Complete :
    squareHeadCheck 57541523968855453 40509232342592651263 (62331255119565671263,383634630657928331263,1371287748987116736511) = true := by
  decide +kernel

theorem squareSecondFartherHeads11Row8Complete :
    squareHeadCheck 57541523968855453 40509232342592651263 (62331255119565671263,383634630657928331263,1534538522631621049663) = true := by
  decide +kernel

theorem squareSecondFartherHeads11Row9Complete :
    squareHeadCheck 57541523968855453 40509232342592651263 (62331255119565671263,383634630657928331263,1545350439897193424527) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearSquareNumerics
