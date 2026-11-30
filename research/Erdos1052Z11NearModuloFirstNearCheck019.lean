import Erdos1052Z11NearModuloFirstNearCheck018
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

theorem squareFirstNearHeads12Row1Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (111400390403704158943,4380161736887551497871,10884592478940280645777) = true := by
  decide +kernel

theorem squareFirstNearHeads12Checked :
    squareFirstNearHeads12.all (thresholdHeadCheck 57541523965341613 25364273089539473407) = true := by
  simp only [squareFirstNearHeads12, List.all_cons, List.all_nil, squareFirstNearHeads12Row0Complete, squareFirstNearHeads12Row1Complete, Bool.and_self]

theorem squareFirstNearHeads13Row0Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (111400390403704158943,4380161736887551497871,10953302443211727306751) = true := by
  decide +kernel

theorem squareFirstNearHeads13Row1Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (111400390403704158943,4380161736887551497871,18505519322966204489971) = true := by
  decide +kernel

theorem squareFirstNearHeads13Row2Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (111400390403704158943,4380161736887551497871,19606468684492554823507) = true := by
  decide +kernel

theorem squareFirstNearHeads13Row3Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (111400390403704158943,4380161736887551497871,27869410607018449829887) = true := by
  decide +kernel

theorem squareFirstNearHeads13Row4Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (111400390403704158943,4380161736887551497871,30168330516741023596543) = true := by
  decide +kernel

theorem squareFirstNearHeads13Row5Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (111400390403704158943,4380161736887551497871,39212932150208625594367) = true := by
  decide +kernel

theorem squareFirstNearHeads13Row6Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (111400390403704158943,4380161736887551497871,35041293895100411982967) = true := by
  decide +kernel

theorem squareFirstNearHeads13Row7Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (111400390403704158943,4633559988187553595391,6586324892829310687651) = true := by
  decide +kernel

theorem squareFirstNearHeads13Checked :
    squareFirstNearHeads13.all (thresholdHeadCheck 57541523965341613 25364273089539473407) = true := by
  simp only [squareFirstNearHeads13, List.all_cons, List.all_nil, squareFirstNearHeads13Row0Complete, squareFirstNearHeads13Row1Complete, squareFirstNearHeads13Row2Complete, squareFirstNearHeads13Row3Complete, squareFirstNearHeads13Row4Complete, squareFirstNearHeads13Row5Complete, squareFirstNearHeads13Row6Complete, squareFirstNearHeads13Row7Complete, Bool.and_self]


end OMA.Erdos1052Z11NearSquareNumerics
