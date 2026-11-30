import Erdos1052Z11NearModuloFirstNearCheck262
import Erdos1052Z11NearModuloTraversal
import Erdos1052Z11NearSquareFirstNearHeads

namespace OMA.Erdos1052Z11NearSquareNumerics

open OMA.Erdos1052Z11NearSquareEarlyTraversal (squareHeads squareFourthChoices squareFifthChoices)
open OMA.Erdos1052Z11NearModuloTraversal
  (thresholdProfileCheck thresholdHeadCheck thresholdHeadFourthCheck thresholdAtFifth thresholdAtFourth)
open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)
open OMA.Erdos1052Z11NearExactTwelveBeforeEighth (all_of_parent_slice)

set_option maxRecDepth 45000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem squareFirstNearHeads230Row23Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (314422407899058274303,842465452428012702013,935394667426513682431) = true := by
  decide +kernel

theorem squareFirstNearHeads230Checked :
    squareFirstNearHeads230.all (thresholdHeadCheck 57541523965341613 25364273089539473407) = true := by
  simp only [squareFirstNearHeads230, List.all_cons, List.all_nil, squareFirstNearHeads230Row0Complete, squareFirstNearHeads230Row1Complete, squareFirstNearHeads230Row2Complete, squareFirstNearHeads230Row3Complete, squareFirstNearHeads230Row4Complete, squareFirstNearHeads230Row5Complete, squareFirstNearHeads230Row6Complete, squareFirstNearHeads230Row7Complete, squareFirstNearHeads230Row8Complete, squareFirstNearHeads230Row9Complete, squareFirstNearHeads230Row10Complete, squareFirstNearHeads230Row11Complete, squareFirstNearHeads230Row12Complete, squareFirstNearHeads230Row13Complete, squareFirstNearHeads230Row14Complete, squareFirstNearHeads230Row15Complete, squareFirstNearHeads230Row16Complete, squareFirstNearHeads230Row17Complete, squareFirstNearHeads230Row18Complete, squareFirstNearHeads230Row19Complete, squareFirstNearHeads230Row20Complete, squareFirstNearHeads230Row21Complete, squareFirstNearHeads230Row22Complete, squareFirstNearHeads230Row23Complete, Bool.and_self]

theorem squareFirstNearHeads231Checked :
    squareFirstNearHeads231.all (thresholdHeadCheck 57541523965341613 25364273089539473407) = true := by
  decide +kernel

theorem squareFirstNearHeads232Row0Fourth0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 421232720687428272127 (nearPrefixProducts 57541523965341613 25364273089539473407 [342821937246779184127,383634630657928331263,421232720687428272127])).drop 0).take 3).all (thresholdHeadFourthCheck 57541523965341613 25364273089539473407 (342821937246779184127,383634630657928331263,421232720687428272127)) = true := by
  decide +kernel

theorem squareFirstNearHeads232Row0Fourth1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 342821937246779184127 383634630657928331263 421232720687428272127 (nearPrefixProducts 57541523965341613 25364273089539473407 [342821937246779184127,383634630657928331263,421232720687428272127])).drop 3).take 3).all (thresholdHeadFourthCheck 57541523965341613 25364273089539473407 (342821937246779184127,383634630657928331263,421232720687428272127)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearSquareNumerics
