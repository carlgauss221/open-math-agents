import Erdos1052Z11NearSquareFirstFartherCheck023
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

theorem squareFirstFartherHeads22Row9Complete :
    squareHeadCheck 57541523965341613 40509232342592651263 (62331255119565671263,487300670404803166207,498650091216252698623) = true := by
  decide +kernel

theorem squareFirstFartherHeads22Checked :
    squareFirstFartherHeads22.all (squareHeadCheck 57541523965341613 40509232342592651263) = true := by
  simp only [squareFirstFartherHeads22, List.all_cons, List.all_nil, squareFirstFartherHeads22Row0Complete, squareFirstFartherHeads22Row1Complete, squareFirstFartherHeads22Row2Complete, squareFirstFartherHeads22Row3Complete, squareFirstFartherHeads22Row4Complete, squareFirstFartherHeads22Row5Complete, squareFirstFartherHeads22Row6Complete, squareFirstFartherHeads22Row7Complete, squareFirstFartherHeads22Row8Complete, squareFirstFartherHeads22Row9Complete, Bool.and_self]

theorem squareFirstFartherHeads23Row0Complete :
    squareHeadCheck 57541523965341613 40509232342592651263 (62331255119565671263,487300670404803166207,527497616439822516223) = true := by
  decide +kernel

theorem squareFirstFartherHeads23Row1Complete :
    squareHeadCheck 57541523965341613 40509232342592651263 (62331255119565671263,487300670404803166207,574669824898593973831) = true := by
  decide +kernel

theorem squareFirstFartherHeads23Row2Complete :
    squareHeadCheck 57541523965341613 40509232342592651263 (62331255119565671263,487300670404803166207,648147725985517666303) = true := by
  decide +kernel

theorem squareFirstFartherHeads23Row3Complete :
    squareHeadCheck 57541523965341613 40509232342592651263 (62331255119565671263,487300670404803166207,842465452428012702013) = true := by
  decide +kernel

theorem squareFirstFartherHeads23Row4Complete :
    squareHeadCheck 57541523965341613 40509232342592651263 (62331255119565671263,487300670404803166207,935394667426513682431) = true := by
  decide +kernel

theorem squareFirstFartherHeads23Row5Complete :
    squareHeadCheck 57541523965341613 40509232342592651263 (62331255119565671263,487300670404803166207,942757631008264484863) = true := by
  decide +kernel

theorem squareFirstFartherHeads23Row6Complete :
    squareHeadCheck 57541523965341613 40509232342592651263 (62331255119565671263,487300670404803166207,1371287748987116736511) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearSquareNumerics
