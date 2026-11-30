import Erdos1052Z11NearExactTenEarlySourceFirstNearData0
import Erdos1052Z11NearExactTenEarlySourceFirstNearData1
import Erdos1052Z11NearExactTenEarlySourceFirstNearData2
import Erdos1052Z11NearExactTenEarlySourceFirstNearData3
import Erdos1052Z11NearExactTenEarlySourceFirstNearData4
import Erdos1052Z11NearExactTenEarlySourceFirstNearData5
import Erdos1052Z11NearExactTenEarlySourceFirstNearData6
import Erdos1052Z11NearExactTenEarlySourceFirstNearData7
import Erdos1052Z11NearExactTenEarlySourceFirstFartherData0
import Erdos1052Z11NearExactTenEarlySourceFirstFartherData1
import Erdos1052Z11NearExactTenEarlySourceFirstFartherData2
import Erdos1052Z11NearExactTenEarlySourceFirstFartherData3
import Erdos1052Z11NearExactTenEarlySourceFirstFartherData4
import Erdos1052Z11NearExactTenEarlySourceFirstFartherData5
import Erdos1052Z11NearExactTenEarlySourceFirstFartherData6
import Erdos1052Z11NearExactTenEarlySourceFirstFartherData7
import Erdos1052Z11NearExactTenEarlySourceSecondNearData0
import Erdos1052Z11NearExactTenEarlySourceSecondNearData1
import Erdos1052Z11NearExactTenEarlySourceSecondNearData2
import Erdos1052Z11NearExactTenEarlySourceSecondNearData3
import Erdos1052Z11NearExactTenEarlySourceSecondNearData4
import Erdos1052Z11NearExactTenEarlySourceSecondNearData5
import Erdos1052Z11NearExactTenEarlySourceSecondNearData6
import Erdos1052Z11NearExactTenEarlySourceSecondNearData7
import Erdos1052Z11NearExactTenEarlySourceSecondFartherData0
import Erdos1052Z11NearExactTenEarlySourceSecondFartherData1
import Erdos1052Z11NearExactTenEarlySourceSecondFartherData2
import Erdos1052Z11NearExactTenEarlySourceSecondFartherData3
import Erdos1052Z11NearExactTenEarlySourceSecondFartherData4
import Erdos1052Z11NearExactTenEarlySourceSecondFartherData5
import Erdos1052Z11NearExactTenEarlySourceSecondFartherData6
import Erdos1052Z11NearExactTenEarlySourceSecondFartherData7

namespace OMA.Erdos1052Z11NearExactTenEarlySourceGaps
open OMA.Erdos1052Z11NearExactTenSeedCore (CoreTree coreFloor coreUpper)

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def firstNearSourceTree : CoreTree :=
  .branch 16103 3157641034160478259916516863
    (.branch 8051 123569481804180031356474825
      (.branch 4025 8479993011661440639424251
        (firstNearChunk0)
        (firstNearChunk1))
      (.branch 4026 771443139443440812485721087
        (firstNearChunk2)
        (firstNearChunk3)))
    (.branch 8052 28268449351799087902510723881
      (.branch 4026 10045473314478586204262855295
        (firstNearChunk4)
        (firstNearChunk5))
      (.branch 4026 71814335957858816206909370367
        (firstNearChunk6)
        (firstNearChunk7)))

def firstFartherSourceTree : CoreTree :=
  .branch 15952 3085772517286822479158079135
    (.branch 7976 122604049848928001383596031
      (.branch 3988 8016244303254591411453775
        (firstFartherChunk0)
        (firstFartherChunk1))
      (.branch 3988 760541844078097308888251391
        (firstFartherChunk2)
        (firstFartherChunk3)))
    (.branch 7976 28268368846012416661256566431
      (.branch 3988 9903520314283042199192993775
        (firstFartherChunk4)
        (firstFartherChunk5))
      (.branch 3988 71298364846088137661986358143
        (firstFartherChunk6)
        (firstFartherChunk7)))

def secondNearSourceTree : CoreTree :=
  .branch 15309 3240834765731278984625436991
    (.branch 7654 138280335351388951147446183
      (.branch 3827 9273545449103669448206271
        (secondNearChunk0)
        (secondNearChunk1))
      (.branch 3827 816071999521122911442833343
        (secondNearChunk2)
        (secondNearChunk3)))
    (.branch 7655 28268449734118741385795907151
      (.branch 3827 10279436262423847639503154287
        (secondNearChunk4)
        (secondNearChunk5))
      (.branch 3828 72912782389860771112815627711
        (secondNearChunk6)
        (secondNearChunk7)))

def secondFartherSourceTree : CoreTree :=
  .branch 15097 3157641392270148523758295551
    (.branch 7548 132591789591841389645983311
      (.branch 3774 8970571237145705467639551
        (secondFartherChunk0)
        (secondFartherChunk1))
      (.branch 3774 789410348096307892920643501
        (secondFartherChunk2)
        (secondFartherChunk3)))
    (.branch 7549 28268449721665581008633674291
      (.branch 3774 10279406853095424240456933247
        (secondFartherChunk4)
        (secondFartherChunk5))
      (.branch 3775 71814335957858816206969334271
        (secondFartherChunk6)
        (secondFartherChunk7)))

def earlySourceTree (b c : ℕ) : CoreTree :=
  if b = 57541523965341613 ∧ c = 25364273089539473407 then firstNearSourceTree
  else if b = 57541523965341613 ∧ c = 40509232342592651263 then firstFartherSourceTree
  else if b = 57541523968855453 ∧ c = 25364273089539473407 then secondNearSourceTree
  else if b = 57541523968855453 ∧ c = 40509232342592651263 then secondFartherSourceTree
  else .leaf []

def nearSeedEarlyGapOK (b c i lo hi : ℕ) : Bool :=
  (earlySourceTree b c).gapOK i lo hi

theorem firstNearSourceTree_valid : firstNearSourceTree.valid coreFloor coreUpper = true := by
  simp only [firstNearSourceTree, CoreTree.valid, CoreTree.size, firstNearChunk0_valid, firstNearChunk1_valid, firstNearChunk2_valid, firstNearChunk3_valid, firstNearChunk4_valid, firstNearChunk5_valid, firstNearChunk6_valid, firstNearChunk7_valid]
  all_goals decide +kernel

theorem firstFartherSourceTree_valid : firstFartherSourceTree.valid coreFloor coreUpper = true := by
  simp only [firstFartherSourceTree, CoreTree.valid, CoreTree.size, firstFartherChunk0_valid, firstFartherChunk1_valid, firstFartherChunk2_valid, firstFartherChunk3_valid, firstFartherChunk4_valid, firstFartherChunk5_valid, firstFartherChunk6_valid, firstFartherChunk7_valid]
  all_goals decide +kernel

theorem secondNearSourceTree_valid : secondNearSourceTree.valid coreFloor coreUpper = true := by
  simp only [secondNearSourceTree, CoreTree.valid, CoreTree.size, secondNearChunk0_valid, secondNearChunk1_valid, secondNearChunk2_valid, secondNearChunk3_valid, secondNearChunk4_valid, secondNearChunk5_valid, secondNearChunk6_valid, secondNearChunk7_valid]
  all_goals decide +kernel

theorem secondFartherSourceTree_valid : secondFartherSourceTree.valid coreFloor coreUpper = true := by
  simp only [secondFartherSourceTree, CoreTree.valid, CoreTree.size, secondFartherChunk0_valid, secondFartherChunk1_valid, secondFartherChunk2_valid, secondFartherChunk3_valid, secondFartherChunk4_valid, secondFartherChunk5_valid, secondFartherChunk6_valid, secondFartherChunk7_valid]
  all_goals decide +kernel

end OMA.Erdos1052Z11NearExactTenEarlySourceGaps
