import Erdos1052Z11NearSquareFirstFartherCheck017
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

theorem squareFirstFartherHeads17Row1Complete :
    squareHeadCheck 57541523965341613 40509232342592651263 (62331255119565671263,314422407899058274303,574669824898593973831) = true := by
  decide +kernel

theorem squareFirstFartherHeads17Row2Complete :
    squareHeadCheck 57541523965341613 40509232342592651263 (62331255119565671263,314422407899058274303,648147725985517666303) = true := by
  decide +kernel

theorem squareFirstFartherHeads17Row3Complete :
    squareHeadCheck 57541523965341613 40509232342592651263 (62331255119565671263,314422407899058274303,842465452428012702013) = true := by
  decide +kernel

theorem squareFirstFartherHeads17Row4Complete :
    squareHeadCheck 57541523965341613 40509232342592651263 (62331255119565671263,314422407899058274303,921302829984080986111) = true := by
  decide +kernel

theorem squareFirstFartherHeads17Row5Complete :
    squareHeadCheck 57541523965341613 40509232342592651263 (62331255119565671263,314422407899058274303,935394667426513682431) = true := by
  decide +kernel

theorem squareFirstFartherHeads17Row6Complete :
    squareHeadCheck 57541523965341613 40509232342592651263 (62331255119565671263,314422407899058274303,942757631008264484863) = true := by
  decide +kernel

theorem squareFirstFartherHeads17Row7Complete :
    squareHeadCheck 57541523965341613 40509232342592651263 (62331255119565671263,314422407899058274303,1371287748987116736511) = true := by
  decide +kernel

theorem squareFirstFartherHeads17Row8Complete :
    squareHeadCheck 57541523965341613 40509232342592651263 (62331255119565671263,314422407899058274303,1534538522631621049663) = true := by
  decide +kernel

theorem squareFirstFartherHeads17Row9Complete :
    squareHeadCheck 57541523965341613 40509232342592651263 (62331255119565671263,314422407899058274303,1684930904856882839551) = true := by
  decide +kernel

theorem squareFirstFartherHeads17Checked :
    squareFirstFartherHeads17.all (squareHeadCheck 57541523965341613 40509232342592651263) = true := by
  simp only [squareFirstFartherHeads17, List.all_cons, List.all_nil, squareFirstFartherHeads17Row0Complete, squareFirstFartherHeads17Row1Complete, squareFirstFartherHeads17Row2Complete, squareFirstFartherHeads17Row3Complete, squareFirstFartherHeads17Row4Complete, squareFirstFartherHeads17Row5Complete, squareFirstFartherHeads17Row6Complete, squareFirstFartherHeads17Row7Complete, squareFirstFartherHeads17Row8Complete, squareFirstFartherHeads17Row9Complete, Bool.and_self]

theorem squareFirstFartherHeads18Row0Fourth0 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 62331255119565671263 342821937246779184127 383634630657928331263 (nearPrefixProducts 57541523965341613 40509232342592651263 [62331255119565671263,342821937246779184127,383634630657928331263])).drop 0).take 3).all (squareHeadFourthCheck 57541523965341613 40509232342592651263 (62331255119565671263,342821937246779184127,383634630657928331263)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearSquareNumerics
