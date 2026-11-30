import Erdos1052Z11NearModuloFirstNearCheck245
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

theorem squareFirstNearHeads214Row1Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (314422407899058274303,342821937246779184127,921302829984080986111) = true := by
  decide +kernel

theorem squareFirstNearHeads214Row2Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (314422407899058274303,342821937246779184127,935394667426513682431) = true := by
  decide +kernel

theorem squareFirstNearHeads214Row3Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (314422407899058274303,342821937246779184127,942757631008264484863) = true := by
  decide +kernel

theorem squareFirstNearHeads214Row4Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (314422407899058274303,342821937246779184127,1197513616878056488663) = true := by
  decide +kernel

theorem squareFirstNearHeads214Row5Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (314422407899058274303,342821937246779184127,1534538522631621049663) = true := by
  decide +kernel

theorem squareFirstNearHeads214Row6Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (314422407899058274303,342821937246779184127,1684930904856882839551) = true := by
  decide +kernel

theorem squareFirstNearHeads214Row7Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (314422407899058274303,342821937246779184127,1994594657339799240703) = true := by
  decide +kernel

theorem squareFirstNearHeads214Row8Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (314422407899058274303,342821937246779184127,2190080839788595206463) = true := by
  decide +kernel

theorem squareFirstNearHeads214Row9Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (314422407899058274303,342821937246779184127,2450808588881491496767) = true := by
  decide +kernel

theorem squareFirstNearHeads214Checked :
    squareFirstNearHeads214.all (thresholdHeadCheck 57541523965341613 25364273089539473407) = true := by
  simp only [squareFirstNearHeads214, List.all_cons, List.all_nil, squareFirstNearHeads214Row0Complete, squareFirstNearHeads214Row1Complete, squareFirstNearHeads214Row2Complete, squareFirstNearHeads214Row3Complete, squareFirstNearHeads214Row4Complete, squareFirstNearHeads214Row5Complete, squareFirstNearHeads214Row6Complete, squareFirstNearHeads214Row7Complete, squareFirstNearHeads214Row8Complete, squareFirstNearHeads214Row9Complete, Bool.and_self]

theorem squareFirstNearHeads215Row0Fourth0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 314422407899058274303 383634630657928331263 421232720687428272127 (nearPrefixProducts 57541523965341613 25364273089539473407 [314422407899058274303,383634630657928331263,421232720687428272127])).drop 0).take 3).all (thresholdHeadFourthCheck 57541523965341613 25364273089539473407 (314422407899058274303,383634630657928331263,421232720687428272127)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearSquareNumerics
