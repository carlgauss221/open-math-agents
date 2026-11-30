import Erdos1052Z11NearModuloFirstNearCheck084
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

theorem squareFirstNearHeads73Row1Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (177917354031751407391,314422407899058274303,4380161736887551497871) = true := by
  decide +kernel

theorem squareFirstNearHeads73Row2Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (177917354031751407391,314422407899058274303,4633559988187553595391) = true := by
  decide +kernel

theorem squareFirstNearHeads73Row3Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (177917354031751407391,314422407899058274303,6586324892829310687651) = true := by
  decide +kernel

theorem squareFirstNearHeads73Row4Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (177917354031751407391,314422407899058274303,8439961874473915773151) = true := by
  decide +kernel

theorem squareFirstNearHeads73Row5Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (177917354031751407391,314422407899058274303,9803234355525965987071) = true := by
  decide +kernel

theorem squareFirstNearHeads73Row6Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (177917354031751407391,314422407899058274303,9803234355530954362111) = true := by
  decide +kernel

theorem squareFirstNearHeads73Row7Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (177917354031751407391,314422407899058274303,10884592478940280645777) = true := by
  decide +kernel

theorem squareFirstNearHeads73Row8Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (177917354031751407391,314422407899058274303,10953302443211727306751) = true := by
  decide +kernel

theorem squareFirstNearHeads73Row9Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (177917354031751407391,314422407899058274303,13479447061990845223993) = true := by
  decide +kernel

theorem squareFirstNearHeads73Checked :
    squareFirstNearHeads73.all (thresholdHeadCheck 57541523965341613 25364273089539473407) = true := by
  simp only [squareFirstNearHeads73, List.all_cons, List.all_nil, squareFirstNearHeads73Row0Complete, squareFirstNearHeads73Row1Complete, squareFirstNearHeads73Row2Complete, squareFirstNearHeads73Row3Complete, squareFirstNearHeads73Row4Complete, squareFirstNearHeads73Row5Complete, squareFirstNearHeads73Row6Complete, squareFirstNearHeads73Row7Complete, squareFirstNearHeads73Row8Complete, squareFirstNearHeads73Row9Complete, Bool.and_self]

theorem squareFirstNearHeads74Row0Fourth0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 342821937246779184127 1197513616878056488663 (nearPrefixProducts 57541523965341613 25364273089539473407 [177917354031751407391,342821937246779184127,1197513616878056488663])).drop 0).take 1).all (thresholdHeadFourthCheck 57541523965341613 25364273089539473407 (177917354031751407391,342821937246779184127,1197513616878056488663)) = true := by
  decide +kernel

theorem squareFirstNearHeads74Row0Fourth1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 342821937246779184127 1197513616878056488663 (nearPrefixProducts 57541523965341613 25364273089539473407 [177917354031751407391,342821937246779184127,1197513616878056488663])).drop 1).take 1).all (thresholdHeadFourthCheck 57541523965341613 25364273089539473407 (177917354031751407391,342821937246779184127,1197513616878056488663)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearSquareNumerics
