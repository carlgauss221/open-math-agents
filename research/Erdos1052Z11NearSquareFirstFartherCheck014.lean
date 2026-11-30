import Erdos1052Z11NearSquareFirstFartherCheck013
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

theorem squareFirstFartherHeads13Row1Complete :
    squareHeadCheck 57541523965341613 40509232342592651263 (62331255119565671263,222800780807521697791,921302829984080986111) = true := by
  decide +kernel

theorem squareFirstFartherHeads13Row2Complete :
    squareHeadCheck 57541523965341613 40509232342592651263 (62331255119565671263,222800780807521697791,935394667426513682431) = true := by
  decide +kernel

theorem squareFirstFartherHeads13Row3Complete :
    squareHeadCheck 57541523965341613 40509232342592651263 (62331255119565671263,222800780807521697791,942757631008264484863) = true := by
  decide +kernel

theorem squareFirstFartherHeads13Row4Complete :
    squareHeadCheck 57541523965341613 40509232342592651263 (62331255119565671263,222800780807521697791,1371287748987116736511) = true := by
  decide +kernel

theorem squareFirstFartherHeads13Row5Complete :
    squareHeadCheck 57541523965341613 40509232342592651263 (62331255119565671263,222800780807521697791,1534538522631621049663) = true := by
  decide +kernel

theorem squareFirstFartherHeads13Row6Complete :
    squareHeadCheck 57541523965341613 40509232342592651263 (62331255119565671263,222800780807521697791,1545350439897193424527) = true := by
  decide +kernel

theorem squareFirstFartherHeads13Row7Complete :
    squareHeadCheck 57541523965341613 40509232342592651263 (62331255119565671263,222800780807521697791,1684930904856882839551) = true := by
  decide +kernel

theorem squareFirstFartherHeads13Row8Complete :
    squareHeadCheck 57541523965341613 40509232342592651263 (62331255119565671263,222800780807521697791,1729323243444820508671) = true := by
  decide +kernel

theorem squareFirstFartherHeads13Row9Complete :
    squareHeadCheck 57541523965341613 40509232342592651263 (62331255119565671263,222800780807521697791,1994594657339799240703) = true := by
  decide +kernel

theorem squareFirstFartherHeads13Row10Complete :
    squareHeadCheck 57541523965341613 40509232342592651263 (62331255119565671263,222800780807521697791,2450808588881491496767) = true := by
  decide +kernel

theorem squareFirstFartherHeads13Checked :
    squareFirstFartherHeads13.all (squareHeadCheck 57541523965341613 40509232342592651263) = true := by
  simp only [squareFirstFartherHeads13, List.all_cons, List.all_nil, squareFirstFartherHeads13Row0Complete, squareFirstFartherHeads13Row1Complete, squareFirstFartherHeads13Row2Complete, squareFirstFartherHeads13Row3Complete, squareFirstFartherHeads13Row4Complete, squareFirstFartherHeads13Row5Complete, squareFirstFartherHeads13Row6Complete, squareFirstFartherHeads13Row7Complete, squareFirstFartherHeads13Row8Complete, squareFirstFartherHeads13Row9Complete, squareFirstFartherHeads13Row10Complete, Bool.and_self]


end OMA.Erdos1052Z11NearSquareNumerics
