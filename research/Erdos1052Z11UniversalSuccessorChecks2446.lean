import Erdos1052Z11UniversalSuccessorChecks2446000
import Erdos1052Z11UniversalSuccessorChecks2446001
import Erdos1052Z11UniversalSuccessorChecks2446002
import Erdos1052Z11UniversalSuccessorChecks2446003
import Erdos1052Z11UniversalSuccessorChecks2446004
import Erdos1052Z11UniversalSuccessorChecks2446005
import Erdos1052Z11UniversalSuccessorChecks2446006
import Erdos1052Z11UniversalSuccessorChecks2446007
import Erdos1052Z11UniversalSuccessorChecks2446008
import Erdos1052Z11UniversalSuccessorChecks2446009
import Erdos1052Z11UniversalSuccessorChecks2446010
import Erdos1052Z11UniversalSuccessorChecks2446012
import Erdos1052Z11UniversalSuccessorChecks2446014
import Erdos1052Z11UniversalSuccessorChecks2446BatchTail
import Erdos1052Z11UniversalSuccessorChecks2446Batch011
import Erdos1052Z11UniversalSuccessorChecks2446Batch015
import Erdos1052Z11UniversalSuccessorChecks2446Batch017
import Erdos1052Z11UniversalSuccessorChecks2446Batch019
import Erdos1052Z11UniversalSuccessorChecks2446Batch021
import Erdos1052Z11UniversalSuccessorChecks2446Batch023
import Erdos1052Z11UniversalSuccessorChecks2446Batch025
import Erdos1052Z11UniversalSuccessorChecks2446Batch027
import Erdos1052Z11UniversalSuccessorChecks2446Batch029
import Erdos1052Z11UniversalSuccessorChecks2446Batch031
import Erdos1052Z11UniversalSuccessorChecks2446Batch033
import Erdos1052Z11UniversalSuccessorChecks2446Batch036
import Erdos1052Z11UniversalSuccessorChecks2446Batch040

namespace OMA.Erdos1052Z11UniversalSuccessorChecks2446

open OMA.Erdos1052Z11UniversalSuccessorData2446
  (exteriorLimit2446 universalExteriorPrimes2446 universalTerminalBases2446)
open OMA.Erdos1052Z11NearExactTenSeedCore (CoreTree)

set_option maxRecDepth 15000
set_option maxHeartbeats 9500000

private def checkedTree : CoreTree :=
  .branch 2192 9739548506481515955008821
  (.branch 265 648147725985517666303
  (.branch 64 57541523965341613
  (.branch 14 3429742051
  (.branch 5 907039141
  (.leaf checkedBases000)
  (.branch 4 2147483647
  (.leaf checkedBases001)
  (.leaf checkedBases002)))
  (.branch 9 27437936767
  (.leaf checkedBases003)
  (.branch 7 2078764168447
  (.leaf checkedBases004)
  (.leaf checkedBases005))))
  (.branch 50 55700194467635153437
  (.branch 21 2374668459772609267
  (.leaf checkedBases006)
  (.branch 15 8979215896555802437
  (.leaf checkedBases007)
  (.leaf checkedBases008)))
  (.branch 29 104485412229994807747
  (.leaf checkedBases009)
  (.branch 20 354400487402098988161
  (.leaf checkedBases010)
  (.leaf checkedBases011)))))
  (.branch 201 114073671855294082177663
  (.branch 76 6739723530995422611997
  (.branch 34 1545350439897193424527
  (.leaf checkedBases012)
  (.branch 23 4219968861807675709441
  (.leaf checkedBases013)
  (.leaf checkedBases014)))
  (.branch 42 17520646718308761651703
  (.leaf checkedBases015)
  (.branch 29 52312028114205820387327
  (.leaf checkedBases016)
  (.leaf checkedBases017))))
  (.branch 125 814242839527223340821533
  (.branch 54 296547835363798594927867
  (.leaf checkedBases018)
  (.branch 37 543963300269915450732503
  (.leaf checkedBases019)
  (.leaf checkedBases020)))
  (.branch 71 1725364309386117604118881
  (.leaf checkedBases021)
  (.branch 49 4351706402159323605860023
  (.leaf checkedBases022)
  (.leaf checkedBases023))))))
  (.branch 1927 368102252682731474717387577823
  (.branch 770 1766778107668490611957121023
  (.branch 236 123569128203906465627232339
  (.branch 97 23137787189699336612500591
  (.leaf checkedBases024)
  (.branch 68 57949404614371588155763903
  (.leaf checkedBases025)
  (.leaf checkedBases026)))
  (.branch 139 271359779933547538836093943
  (.leaf checkedBases027)
  (.branch 99 746239459893741117199327231
  (.leaf checkedBases028)
  (.leaf checkedBases029))))
  (.branch 534 29903814596611567588091101183
  (.branch 234 4453329202141097001772731583
  (.leaf checkedBases030)
  (.branch 170 10045473314478586204262854327
  (.leaf checkedBases031)
  (.leaf checkedBases032)))
  (.branch 300 73486925985869598582510313471
  (.leaf checkedBases033)
  (.branch 200 163185973901067383658282971881
  (.leaf checkedBases034)
  (.leaf checkedBases035)))))
  (.branch 1157 6466849568357902680426924065281
  (.branch 600 1809180782251613722281201481411
  (.branch 300 587895415600450387161823722751
  (.leaf checkedBases036)
  (.branch 200 1111489770051161459913233759743
  (.leaf checkedBases037)
  (.leaf checkedBases038)))
  (.branch 300 2889439226514202783522198417363
  (.leaf checkedBases039)
  (.branch 200 4283371667844366581579546361811
  (.leaf checkedBases040)
  (.leaf checkedBases041))))
  (.branch 557 21052285465444039965705255256063
  (.branch 300 9950493308112314413824452046427
  (.leaf checkedBases042)
  (.branch 200 15310752865450454750239242665983
  (.leaf checkedBases043)
  (.leaf checkedBases044)))
  (.branch 257 30621503031402421506039887325349
  (.leaf checkedBases045)
  (.branch 157 45869825541284208082533392630161
  (.leaf checkedBases046)
  (.leaf checkedBases047))))))

private theorem tree_covers_bases : universalTerminalBases2446.all checkedTree.contains = true := by
  decide +kernel

private theorem checked_tree_covered : SuccessorBasesCovered2446 checkedTree.toList :=
  successor_bases_append2446
  (successor_bases_append2446
  (successor_bases_append2446
  (successor_bases_append2446
  (successor_bases_append2446
  (checked_bases_000)
  (successor_bases_append2446
  (checked_bases_001)
  (checked_bases_002)))
  (successor_bases_append2446
  (checked_bases_003)
  (successor_bases_append2446
  (checked_bases_004)
  (checked_bases_005))))
  (successor_bases_append2446
  (successor_bases_append2446
  (checked_bases_006)
  (successor_bases_append2446
  (checked_bases_007)
  (checked_bases_008)))
  (successor_bases_append2446
  (checked_bases_009)
  (successor_bases_append2446
  (checked_bases_010)
  (checked_bases_011)))))
  (successor_bases_append2446
  (successor_bases_append2446
  (successor_bases_append2446
  (checked_bases_012)
  (successor_bases_append2446
  (checked_bases_013)
  (checked_bases_014)))
  (successor_bases_append2446
  (checked_bases_015)
  (successor_bases_append2446
  (checked_bases_016)
  (checked_bases_017))))
  (successor_bases_append2446
  (successor_bases_append2446
  (checked_bases_018)
  (successor_bases_append2446
  (checked_bases_019)
  (checked_bases_020)))
  (successor_bases_append2446
  (checked_bases_021)
  (successor_bases_append2446
  (checked_bases_022)
  (checked_bases_023))))))
  (successor_bases_append2446
  (successor_bases_append2446
  (successor_bases_append2446
  (successor_bases_append2446
  (checked_bases_024)
  (successor_bases_append2446
  (checked_bases_025)
  (checked_bases_026)))
  (successor_bases_append2446
  (checked_bases_027)
  (successor_bases_append2446
  (checked_bases_028)
  (checked_bases_029))))
  (successor_bases_append2446
  (successor_bases_append2446
  (checked_bases_030)
  (successor_bases_append2446
  (checked_bases_031)
  (checked_bases_032)))
  (successor_bases_append2446
  (checked_bases_033)
  (successor_bases_append2446
  (checked_bases_034)
  (checked_bases_035)))))
  (successor_bases_append2446
  (successor_bases_append2446
  (successor_bases_append2446
  (checked_bases_036)
  (successor_bases_append2446
  (checked_bases_037)
  (checked_bases_038)))
  (successor_bases_append2446
  (checked_bases_039)
  (successor_bases_append2446
  (checked_bases_040)
  (checked_bases_041))))
  (successor_bases_append2446
  (successor_bases_append2446
  (checked_bases_042)
  (successor_bases_append2446
  (checked_bases_043)
  (checked_bases_044)))
  (successor_bases_append2446
  (checked_bases_045)
  (successor_bases_append2446
  (checked_bases_046)
  (checked_bases_047))))))

/-- Every prime admissible as a successor of a universal base is catalogued. -/
theorem universal_successor_covered2446 {A a j p : ℕ}
    (hA : A ∈ universalTerminalBases2446) (ha : 1 ≤ a) (hp : p.Prime)
    (hFloor : 25364273089539473407 ≤ p)
    (hClose : p ≤ 40937834332561810274 → p = 25364273089539473407 ∨ p = 40509232342592651263)
    (hMod : p % 3 = 1) (hLimit : p ≤ exteriorLimit2446)
    (hEq : p + 1 = 2 ^ a * 11 ^ j * A) : p ∈ universalExteriorPrimes2446 :=
  checked_tree_covered (CoreTree.mem_of_contains (List.all_eq_true.mp tree_covers_bases A hA))
    ha hp hFloor hClose hMod hLimit hEq

#print axioms universal_successor_covered2446

end OMA.Erdos1052Z11UniversalSuccessorChecks2446
