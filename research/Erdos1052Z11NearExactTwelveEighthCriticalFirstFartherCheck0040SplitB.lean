import Erdos1052Z11NearExactTwelveEighthCriticalFloorCheck
import Erdos1052Z11NearExactTwelveEighthCriticalFirstFartherCheck0040SplitA
import Erdos1052Z11NearExactTwelveEighthCriticalFirstFartherHeadData

namespace OMA.Erdos1052Z11NearExactTwelveEighthCritical
open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)
open OMA.Erdos1052Z11NearExactTwelveBeforeEighth (all_of_parent_slice)

set_option maxRecDepth 42000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem firstFartherHeadBlock100OK :
    firstFartherHeadBlock100.all (criticalHeadCheck 57541523965341613 40509232342592651263) = true := by
  have hFast : firstFartherHeadBlock100.all (floorHeadCheck 57541523965341613 40509232342592651263) = true := by
    decide +kernel
  exact critical_head_list_of_floor hFast

theorem firstFartherHeadBlock101OK :
    firstFartherHeadBlock101.all (criticalHeadCheck 57541523965341613 40509232342592651263) = true := by
  have hFast : firstFartherHeadBlock101.all (floorHeadCheck 57541523965341613 40509232342592651263) = true := by
    decide +kernel
  exact critical_head_list_of_floor hFast

theorem firstFartherHeadBlock102OK :
    firstFartherHeadBlock102.all (criticalHeadCheck 57541523965341613 40509232342592651263) = true := by
  have hFast : firstFartherHeadBlock102.all (floorHeadCheck 57541523965341613 40509232342592651263) = true := by
    decide +kernel
  exact critical_head_list_of_floor hFast

theorem firstFartherHeadBlock103S0 :
    (((criticalFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 383634630657928331263 (nearPrefixProducts 57541523965341613 40509232342592651263 [81018465710462545231,111400390403704158943,383634630657928331263])).drop 0).take 3).all (fun s => criticalAtFourth 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 383634630657928331263 s (extendProducts (nearPrefixProducts 57541523965341613 40509232342592651263 [81018465710462545231,111400390403704158943,383634630657928331263]) s)) = true := by
  have hFast : (((criticalFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 383634630657928331263 (nearPrefixProducts 57541523965341613 40509232342592651263 [81018465710462545231,111400390403704158943,383634630657928331263])).drop 0).take 3).all (fun s => floorAtFourth 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 383634630657928331263 s (extendProducts (nearPrefixProducts 57541523965341613 40509232342592651263 [81018465710462545231,111400390403704158943,383634630657928331263]) s)) = true := by
    decide +kernel
  exact critical_fourth_list_of_floor hFast


end OMA.Erdos1052Z11NearExactTwelveEighthCritical
