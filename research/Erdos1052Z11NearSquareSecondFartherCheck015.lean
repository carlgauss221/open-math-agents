import Erdos1052Z11NearSquareSecondFartherCheck014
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

theorem squareSecondFartherHeads11Row10Complete :
    squareHeadCheck 57541523968855453 40509232342592651263 (62331255119565671263,487300670404803166207,527497616439822516223) = true := by
  decide +kernel

theorem squareSecondFartherHeads11Row11Complete :
    squareHeadCheck 57541523968855453 40509232342592651263 (62331255119565671263,487300670404803166207,574669824898593973831) = true := by
  decide +kernel

theorem squareSecondFartherHeads11Checked :
    squareSecondFartherHeads11.all (squareHeadCheck 57541523968855453 40509232342592651263) = true := by
  simp only [squareSecondFartherHeads11, List.all_cons, List.all_nil, squareSecondFartherHeads11Row0Complete, squareSecondFartherHeads11Row1Complete, squareSecondFartherHeads11Row2Complete, squareSecondFartherHeads11Row3Complete, squareSecondFartherHeads11Row4Complete, squareSecondFartherHeads11Row5Complete, squareSecondFartherHeads11Row6Complete, squareSecondFartherHeads11Row7Complete, squareSecondFartherHeads11Row8Complete, squareSecondFartherHeads11Row9Complete, squareSecondFartherHeads11Row10Complete, squareSecondFartherHeads11Row11Complete, Bool.and_self]

theorem squareSecondFartherHeads12Row0Complete :
    squareHeadCheck 57541523968855453 40509232342592651263 (62331255119565671263,487300670404803166207,648147725985517666303) = true := by
  decide +kernel

theorem squareSecondFartherHeads12Row1Complete :
    squareHeadCheck 57541523968855453 40509232342592651263 (62331255119565671263,487300670404803166207,891203123142730227457) = true := by
  decide +kernel

theorem squareSecondFartherHeads12Row2Complete :
    squareHeadCheck 57541523968855453 40509232342592651263 (62331255119565671263,487300670404803166207,935394667426513682431) = true := by
  decide +kernel

theorem squareSecondFartherHeads12Row3Complete :
    squareHeadCheck 57541523968855453 40509232342592651263 (62331255119565671263,487300670404803166207,942757631008264484863) = true := by
  decide +kernel

theorem squareSecondFartherHeads12Row4Complete :
    squareHeadCheck 57541523968855453 40509232342592651263 (62331255119565671263,487300670404803166207,1371287748987116736511) = true := by
  decide +kernel

theorem squareSecondFartherHeads12Row5Complete :
    squareHeadCheck 57541523968855453 40509232342592651263 (62331255119565671263,527497616439822516223,574669824898593973831) = true := by
  decide +kernel

theorem squareSecondFartherHeads12Row6Complete :
    squareHeadCheck 57541523968855453 40509232342592651263 (62331255119565671263,527497616439822516223,648147725985517666303) = true := by
  decide +kernel

theorem squareSecondFartherHeads12Row7Complete :
    squareHeadCheck 57541523968855453 40509232342592651263 (62331255119565671263,527497616439822516223,891203123142730227457) = true := by
  decide +kernel

theorem squareSecondFartherHeads12Row8Complete :
    squareHeadCheck 57541523968855453 40509232342592651263 (62331255119565671263,527497616439822516223,921302829984080986111) = true := by
  decide +kernel

theorem squareSecondFartherHeads12Row9Complete :
    squareHeadCheck 57541523968855453 40509232342592651263 (62331255119565671263,527497616439822516223,935394667426513682431) = true := by
  decide +kernel

theorem squareSecondFartherHeads12Row10Complete :
    squareHeadCheck 57541523968855453 40509232342592651263 (62331255119565671263,527497616439822516223,942757631008264484863) = true := by
  decide +kernel

theorem squareSecondFartherHeads12Row11Complete :
    squareHeadCheck 57541523968855453 40509232342592651263 (62331255119565671263,574669824898593973831,648147725985517666303) = true := by
  decide +kernel

theorem squareSecondFartherHeads12Row12Complete :
    squareHeadCheck 57541523968855453 40509232342592651263 (62331255119565671263,574669824898593973831,921302829984080986111) = true := by
  decide +kernel

theorem squareSecondFartherHeads12Row13Complete :
    squareHeadCheck 57541523968855453 40509232342592651263 (62331255119565671263,574669824898593973831,942757631008264484863) = true := by
  decide +kernel

theorem squareSecondFartherHeads12Row14Complete :
    squareHeadCheck 57541523968855453 40509232342592651263 (62331255119565671263,574669824898593973831,1371287748987116736511) = true := by
  decide +kernel

theorem squareSecondFartherHeads12Row15Complete :
    squareHeadCheck 57541523968855453 40509232342592651263 (62331255119565671263,574669824898593973831,1149339649797187947661) = true := by
  decide +kernel

theorem squareSecondFartherHeads12Row16Complete :
    squareHeadCheck 57541523968855453 40509232342592651263 (62331255119565671263,648147725985517666303,891203123142730227457) = true := by
  decide +kernel

theorem squareSecondFartherHeads12Row17Complete :
    squareHeadCheck 57541523968855453 40509232342592651263 (62331255119565671263,648147725985517666303,921302829984080986111) = true := by
  decide +kernel

theorem squareSecondFartherHeads12Row18Complete :
    squareHeadCheck 57541523968855453 40509232342592651263 (62331255119565671263,648147725985517666303,935394667426513682431) = true := by
  decide +kernel

theorem squareSecondFartherHeads12Row19Complete :
    squareHeadCheck 57541523968855453 40509232342592651263 (62331255119565671263,648147725985517666303,942757631008264484863) = true := by
  decide +kernel

theorem squareSecondFartherHeads12Row20Complete :
    squareHeadCheck 57541523968855453 40509232342592651263 (62331255119565671263,891203123142730227457,921302829984080986111) = true := by
  decide +kernel

theorem squareSecondFartherHeads12Row21Complete :
    squareHeadCheck 57541523968855453 40509232342592651263 (62331255119565671263,891203123142730227457,935394667426513682431) = true := by
  decide +kernel

theorem squareSecondFartherHeads12Row22Complete :
    squareHeadCheck 57541523968855453 40509232342592651263 (62331255119565671263,891203123142730227457,942757631008264484863) = true := by
  decide +kernel

theorem squareSecondFartherHeads12Row23Complete :
    squareHeadCheck 57541523968855453 40509232342592651263 (62331255119565671263,921302829984080986111,935394667426513682431) = true := by
  decide +kernel

theorem squareSecondFartherHeads12Checked :
    squareSecondFartherHeads12.all (squareHeadCheck 57541523968855453 40509232342592651263) = true := by
  simp only [squareSecondFartherHeads12, List.all_cons, List.all_nil, squareSecondFartherHeads12Row0Complete, squareSecondFartherHeads12Row1Complete, squareSecondFartherHeads12Row2Complete, squareSecondFartherHeads12Row3Complete, squareSecondFartherHeads12Row4Complete, squareSecondFartherHeads12Row5Complete, squareSecondFartherHeads12Row6Complete, squareSecondFartherHeads12Row7Complete, squareSecondFartherHeads12Row8Complete, squareSecondFartherHeads12Row9Complete, squareSecondFartherHeads12Row10Complete, squareSecondFartherHeads12Row11Complete, squareSecondFartherHeads12Row12Complete, squareSecondFartherHeads12Row13Complete, squareSecondFartherHeads12Row14Complete, squareSecondFartherHeads12Row15Complete, squareSecondFartherHeads12Row16Complete, squareSecondFartherHeads12Row17Complete, squareSecondFartherHeads12Row18Complete, squareSecondFartherHeads12Row19Complete, squareSecondFartherHeads12Row20Complete, squareSecondFartherHeads12Row21Complete, squareSecondFartherHeads12Row22Complete, squareSecondFartherHeads12Row23Complete, Bool.and_self]

theorem squareSecondFartherHeads13Row0Complete :
    squareHeadCheck 57541523968855453 40509232342592651263 (62331255119565671263,921302829984080986111,942757631008264484863) = true := by
  decide +kernel

theorem squareSecondFartherHeads13Row1Complete :
    squareHeadCheck 57541523968855453 40509232342592651263 (62331255119565671263,935394667426513682431,942757631008264484863) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearSquareNumerics
