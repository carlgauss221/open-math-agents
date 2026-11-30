import Erdos1052Z11NearModuloFirstNearCheck239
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

theorem squareFirstNearHeads205Row15Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (222800780807521697791,921302829984080986111,1684930904856882839551) = true := by
  decide +kernel

theorem squareFirstNearHeads205Row16Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (222800780807521697791,921302829984080986111,1729323243444820508671) = true := by
  decide +kernel

theorem squareFirstNearHeads205Row17Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (222800780807521697791,921302829984080986111,1994594657339799240703) = true := by
  decide +kernel

theorem squareFirstNearHeads205Row18Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (222800780807521697791,921302829984080986111,2190080839788595206463) = true := by
  decide +kernel

theorem squareFirstNearHeads205Row19Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (222800780807521697791,935394667426513682431,942757631008264484863) = true := by
  decide +kernel

theorem squareFirstNearHeads205Row20Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (222800780807521697791,935394667426513682431,1197513616878056488663) = true := by
  decide +kernel

theorem squareFirstNearHeads205Checked :
    squareFirstNearHeads205.all (thresholdHeadCheck 57541523965341613 25364273089539473407) = true := by
  simp only [squareFirstNearHeads205, List.all_cons, List.all_nil, squareFirstNearHeads205Row0Complete, squareFirstNearHeads205Row1Complete, squareFirstNearHeads205Row2Complete, squareFirstNearHeads205Row3Complete, squareFirstNearHeads205Row4Complete, squareFirstNearHeads205Row5Complete, squareFirstNearHeads205Row6Complete, squareFirstNearHeads205Row7Complete, squareFirstNearHeads205Row8Complete, squareFirstNearHeads205Row9Complete, squareFirstNearHeads205Row10Complete, squareFirstNearHeads205Row11Complete, squareFirstNearHeads205Row12Complete, squareFirstNearHeads205Row13Complete, squareFirstNearHeads205Row14Complete, squareFirstNearHeads205Row15Complete, squareFirstNearHeads205Row16Complete, squareFirstNearHeads205Row17Complete, squareFirstNearHeads205Row18Complete, squareFirstNearHeads205Row19Complete, squareFirstNearHeads205Row20Complete, Bool.and_self]

theorem squareFirstNearHeads206Checked :
    squareFirstNearHeads206.all (thresholdHeadCheck 57541523965341613 25364273089539473407) = true := by
  decide +kernel

theorem squareFirstNearHeads207Checked :
    squareFirstNearHeads207.all (thresholdHeadCheck 57541523965341613 25364273089539473407) = true := by
  decide +kernel

theorem squareFirstNearHeads208Row0Fourth0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 314422407899058274303 342821937246779184127 383634630657928331263 (nearPrefixProducts 57541523965341613 25364273089539473407 [314422407899058274303,342821937246779184127,383634630657928331263])).drop 0).take 1).all (thresholdHeadFourthCheck 57541523965341613 25364273089539473407 (314422407899058274303,342821937246779184127,383634630657928331263)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearSquareNumerics
