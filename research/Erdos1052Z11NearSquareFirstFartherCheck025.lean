import Erdos1052Z11NearSquareFirstFartherCheck024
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

theorem squareFirstFartherHeads23Row7Complete :
    squareHeadCheck 57541523965341613 40509232342592651263 (62331255119565671263,498650091216252698623,527497616439822516223) = true := by
  decide +kernel

theorem squareFirstFartherHeads23Row8Complete :
    squareHeadCheck 57541523965341613 40509232342592651263 (62331255119565671263,498650091216252698623,574669824898593973831) = true := by
  decide +kernel

theorem squareFirstFartherHeads23Row9Complete :
    squareHeadCheck 57541523965341613 40509232342592651263 (62331255119565671263,498650091216252698623,648147725985517666303) = true := by
  decide +kernel

theorem squareFirstFartherHeads23Row10Complete :
    squareHeadCheck 57541523965341613 40509232342592651263 (62331255119565671263,498650091216252698623,921302829984080986111) = true := by
  decide +kernel

theorem squareFirstFartherHeads23Row11Complete :
    squareHeadCheck 57541523965341613 40509232342592651263 (62331255119565671263,498650091216252698623,935394667426513682431) = true := by
  decide +kernel

theorem squareFirstFartherHeads23Row12Complete :
    squareHeadCheck 57541523965341613 40509232342592651263 (62331255119565671263,498650091216252698623,942757631008264484863) = true := by
  decide +kernel

theorem squareFirstFartherHeads23Row13Complete :
    squareHeadCheck 57541523965341613 40509232342592651263 (62331255119565671263,498650091216252698623,1371287748987116736511) = true := by
  decide +kernel

theorem squareFirstFartherHeads23Checked :
    squareFirstFartherHeads23.all (squareHeadCheck 57541523965341613 40509232342592651263) = true := by
  simp only [squareFirstFartherHeads23, List.all_cons, List.all_nil, squareFirstFartherHeads23Row0Complete, squareFirstFartherHeads23Row1Complete, squareFirstFartherHeads23Row2Complete, squareFirstFartherHeads23Row3Complete, squareFirstFartherHeads23Row4Complete, squareFirstFartherHeads23Row5Complete, squareFirstFartherHeads23Row6Complete, squareFirstFartherHeads23Row7Complete, squareFirstFartherHeads23Row8Complete, squareFirstFartherHeads23Row9Complete, squareFirstFartherHeads23Row10Complete, squareFirstFartherHeads23Row11Complete, squareFirstFartherHeads23Row12Complete, squareFirstFartherHeads23Row13Complete, Bool.and_self]

theorem squareFirstFartherHeads24Row0Complete :
    squareHeadCheck 57541523965341613 40509232342592651263 (62331255119565671263,527497616439822516223,574669824898593973831) = true := by
  decide +kernel

theorem squareFirstFartherHeads24Row1Complete :
    squareHeadCheck 57541523965341613 40509232342592651263 (62331255119565671263,527497616439822516223,648147725985517666303) = true := by
  decide +kernel

theorem squareFirstFartherHeads24Row2Complete :
    squareHeadCheck 57541523965341613 40509232342592651263 (62331255119565671263,527497616439822516223,842465452428012702013) = true := by
  decide +kernel

theorem squareFirstFartherHeads24Row3Complete :
    squareHeadCheck 57541523965341613 40509232342592651263 (62331255119565671263,527497616439822516223,921302829984080986111) = true := by
  decide +kernel

theorem squareFirstFartherHeads24Row4Complete :
    squareHeadCheck 57541523965341613 40509232342592651263 (62331255119565671263,527497616439822516223,935394667426513682431) = true := by
  decide +kernel

theorem squareFirstFartherHeads24Row5Complete :
    squareHeadCheck 57541523965341613 40509232342592651263 (62331255119565671263,527497616439822516223,942757631008264484863) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearSquareNumerics
