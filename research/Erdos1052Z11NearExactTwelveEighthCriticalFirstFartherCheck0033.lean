import Erdos1052Z11NearExactTwelveEighthCriticalFloorCheck
import Erdos1052Z11NearExactTwelveEighthCriticalFirstFartherHeadData

namespace OMA.Erdos1052Z11NearExactTwelveEighthCritical
open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)
open OMA.Erdos1052Z11NearExactTwelveBeforeEighth (all_of_parent_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem firstFartherHeadBlock78OK :
    firstFartherHeadBlock78.all (criticalHeadCheck 57541523965341613 40509232342592651263) = true := by
  have hFast : firstFartherHeadBlock78.all (floorHeadCheck 57541523965341613 40509232342592651263) = true := by
    decide +kernel
  exact critical_head_list_of_floor hFast

theorem firstFartherHeadBlock79OK :
    firstFartherHeadBlock79.all (criticalHeadCheck 57541523965341613 40509232342592651263) = true := by
  have hFast : firstFartherHeadBlock79.all (floorHeadCheck 57541523965341613 40509232342592651263) = true := by
    decide +kernel
  exact critical_head_list_of_floor hFast

theorem firstFartherHeadBlock80OK :
    firstFartherHeadBlock80.all (criticalHeadCheck 57541523965341613 40509232342592651263) = true := by
  have hFast : firstFartherHeadBlock80.all (floorHeadCheck 57541523965341613 40509232342592651263) = true := by
    decide +kernel
  exact critical_head_list_of_floor hFast

theorem firstFartherHeadBlock81OK :
    firstFartherHeadBlock81.all (criticalHeadCheck 57541523965341613 40509232342592651263) = true := by
  have hFast : firstFartherHeadBlock81.all (floorHeadCheck 57541523965341613 40509232342592651263) = true := by
    decide +kernel
  exact critical_head_list_of_floor hFast

theorem firstFartherHeadBlock82S0 :
    (((criticalFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 342821937246779184127 (nearPrefixProducts 57541523965341613 40509232342592651263 [70243201813508792023,222800780807521697791,342821937246779184127])).drop 0).take 1).all (fun s => criticalAtFourth 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 342821937246779184127 s (extendProducts (nearPrefixProducts 57541523965341613 40509232342592651263 [70243201813508792023,222800780807521697791,342821937246779184127]) s)) = true := by
  have hFast : (((criticalFourthChoices 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 342821937246779184127 (nearPrefixProducts 57541523965341613 40509232342592651263 [70243201813508792023,222800780807521697791,342821937246779184127])).drop 0).take 1).all (fun s => floorAtFourth 57541523965341613 40509232342592651263 70243201813508792023 222800780807521697791 342821937246779184127 s (extendProducts (nearPrefixProducts 57541523965341613 40509232342592651263 [70243201813508792023,222800780807521697791,342821937246779184127]) s)) = true := by
    decide +kernel
  exact critical_fourth_list_of_floor hFast


end OMA.Erdos1052Z11NearExactTwelveEighthCritical
