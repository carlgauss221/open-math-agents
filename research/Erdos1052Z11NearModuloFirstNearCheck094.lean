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

theorem squareFirstNearHeads81Checked :
    squareFirstNearHeads81.all (thresholdHeadCheck 57541523965341613 25364273089539473407) = true := by
  decide +kernel

theorem squareFirstNearHeads82Row0Fourth0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 842465452428012702013 (nearPrefixProducts 57541523965341613 25364273089539473407 [177917354031751407391,383634630657928331263,842465452428012702013])).drop 0).take 1).all (thresholdHeadFourthCheck 57541523965341613 25364273089539473407 (177917354031751407391,383634630657928331263,842465452428012702013)) = true := by
  decide +kernel

theorem squareFirstNearHeads82Row0Fourth1Fifth0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 842465452428012702013 96363567882850084585471 (extendProducts (nearPrefixProducts 57541523965341613 25364273089539473407 [177917354031751407391,383634630657928331263,842465452428012702013]) 96363567882850084585471)).drop 0).take 6).all (fun t => thresholdAtFifth 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 842465452428012702013 96363567882850084585471 t (extendProducts (extendProducts (nearPrefixProducts 57541523965341613 25364273089539473407 [177917354031751407391,383634630657928331263,842465452428012702013]) 96363567882850084585471) t)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearSquareNumerics
