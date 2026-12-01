import Erdos1052Z11ExtendedSuccessorChecks2446Block000
import Erdos1052Z11ExtendedSuccessorChecks2446Block003
import Erdos1052Z11ExtendedSuccessorChecks2446Block006
import Erdos1052Z11ExtendedSuccessorChecks2446Block009
import Erdos1052Z11ExtendedSuccessorChecks2446Block012
import Erdos1052Z11ExtendedSuccessorChecks2446Block015
import Erdos1052Z11ExtendedSuccessorChecks2446Block018
import Erdos1052Z11ExtendedSuccessorChecks2446Block021
import Erdos1052Z11ExtendedSuccessorChecks2446Block024
import Erdos1052Z11ExtendedSuccessorChecks2446Block027
import Erdos1052Z11ExtendedSuccessorChecks2446Block030
import Erdos1052Z11ExtendedSuccessorChecks2446Block032
import Erdos1052Z11ExtendedSuccessorChecks2446Block035
import Erdos1052Z11ExtendedSuccessorChecks2446Block037
import Erdos1052Z11ExtendedSuccessorChecks2446Block039
import Erdos1052Z11ExtendedSuccessorChecks2446Block041
import Erdos1052Z11ExtendedSuccessorChecks2446Block043
import Erdos1052Z11ExtendedSuccessorChecks2446Block045
import Erdos1052Z11ExtendedSuccessorChecks2446Block048
import Erdos1052Z11ExtendedSuccessorChecks2446Block050
import Erdos1052Z11ExtendedSuccessorChecks2446Block053
import Erdos1052Z11ExtendedSuccessorChecks2446Block055
import Erdos1052Z11ExtendedSuccessorChecks2446Block058
import Erdos1052Z11ExtendedSuccessorChecks2446Block060
import Erdos1052Z11ExtendedSuccessorChecks2446Block062
import Erdos1052Z11ExtendedSuccessorChecks2446Block064
import Erdos1052Z11ExtendedSuccessorChecks2446Block066
import Erdos1052Z11ExtendedSuccessorChecks2446Block068
import Erdos1052Z11ExtendedSuccessorChecks2446Block070
import Erdos1052Z11ExtendedSuccessorChecks2446Block073
import Erdos1052Z11ExtendedSuccessorChecks2446Block076
import Erdos1052Z11ExtendedSuccessorChecks2446Block078
import Erdos1052Z11ExtendedSuccessorChecks2446Block080
import Erdos1052Z11ExtendedSuccessorChecks2446Block083
import Erdos1052Z11ExtendedSuccessorChecks2446Block085
import Erdos1052Z11ExtendedSuccessorChecks2446Block087
import Erdos1052Z11ExtendedSuccessorChecks2446Block090
import Erdos1052Z11ExtendedSuccessorChecks2446Block093
import Erdos1052Z11ExtendedSuccessorChecks2446Block097
import Erdos1052Z11ExtendedSuccessorChecks2446Block101
import Erdos1052Z11ExtendedSuccessorChecks2446Block105
import Erdos1052Z11ExtendedSuccessorChecks2446Block109
import Erdos1052Z11ExtendedSuccessorChecks2446Block113
import Erdos1052Z11ExtendedSuccessorChecks2446Block117
import Erdos1052Z11ExtendedSuccessorChecks2446Block121

namespace OMA.Erdos1052Z11ExtendedSuccessorChecks2446

open OMA.Erdos1052Z11UniversalSuccessorData2446 (exteriorLimit2446)
open OMA.Erdos1052Z11ExtendedSuccessorData2446
  (extendedExteriorLimit2446 extendedExteriorPrimes2446 extendedTerminalBases2446)

set_option maxRecDepth 30000
set_option maxHeartbeats 12000000

private def checkedBases : List ℕ :=
  ((((((checkedBases000) ++
              ((checkedBases001) ++
                (checkedBases002))) ++
            (((checkedBases003) ++
                (checkedBases004)) ++
              ((checkedBases005) ++
                (checkedBases006)))) ++
          ((((checkedBases007) ++
                (checkedBases008)) ++
              ((checkedBases009) ++
                (checkedBases010))) ++
            (((checkedBases011) ++
                (checkedBases012)) ++
              ((checkedBases013) ++
                (checkedBases014))))) ++
        ((((checkedBases015) ++
              ((checkedBases016) ++
                (checkedBases017))) ++
            (((checkedBases018) ++
                (checkedBases019)) ++
              ((checkedBases020) ++
                (checkedBases021)))) ++
          ((((checkedBases022) ++
                (checkedBases023)) ++
              ((checkedBases024) ++
                (checkedBases025))) ++
            (((checkedBases026) ++
                (checkedBases027)) ++
              ((checkedBases028) ++
                (checkedBases029)))))) ++
      (((((checkedBases030) ++
              ((checkedBases031) ++
                (checkedBases032))) ++
            (((checkedBases033) ++
                (checkedBases034)) ++
              ((checkedBases035) ++
                (checkedBases036)))) ++
          ((((checkedBases037) ++
                (checkedBases038)) ++
              ((checkedBases039) ++
                (checkedBases040))) ++
            (((checkedBases041) ++
                (checkedBases042)) ++
              ((checkedBases043) ++
                (checkedBases044))))) ++
        (((((checkedBases045) ++
                (checkedBases046)) ++
              ((checkedBases047) ++
                (checkedBases048))) ++
            (((checkedBases049) ++
                (checkedBases050)) ++
              ((checkedBases051) ++
                (checkedBases052)))) ++
          ((((checkedBases053) ++
                (checkedBases054)) ++
              ((checkedBases055) ++
                (checkedBases056))) ++
            (((checkedBases057) ++
                (checkedBases058)) ++
              ((checkedBases059) ++
                (checkedBases060))))))) ++
    ((((((checkedBases061) ++
              ((checkedBases062) ++
                (checkedBases063))) ++
            (((checkedBases064) ++
                (checkedBases065)) ++
              ((checkedBases066) ++
                (checkedBases067)))) ++
          ((((checkedBases068) ++
                (checkedBases069)) ++
              ((checkedBases070) ++
                (checkedBases071))) ++
            (((checkedBases072) ++
                (checkedBases073)) ++
              ((checkedBases074) ++
                (checkedBases075))))) ++
        (((((checkedBases076) ++
                (checkedBases077)) ++
              ((checkedBases078) ++
                (checkedBases079))) ++
            (((checkedBases080) ++
                (checkedBases081)) ++
              ((checkedBases082) ++
                (checkedBases083)))) ++
          ((((checkedBases084) ++
                (checkedBases085)) ++
              ((checkedBases086) ++
                (checkedBases087))) ++
            (((checkedBases088) ++
                (checkedBases089)) ++
              ((checkedBases090) ++
                (checkedBases091)))))) ++
      (((((checkedBases092) ++
              ((checkedBases093) ++
                (checkedBases094))) ++
            (((checkedBases095) ++
                (checkedBases096)) ++
              ((checkedBases097) ++
                (checkedBases098)))) ++
          ((((checkedBases099) ++
                (checkedBases100)) ++
              ((checkedBases101) ++
                (checkedBases102))) ++
            (((checkedBases103) ++
                (checkedBases104)) ++
              ((checkedBases105) ++
                (checkedBases106))))) ++
        (((((checkedBases107) ++
                (checkedBases108)) ++
              ((checkedBases109) ++
                (checkedBases110))) ++
            (((checkedBases111) ++
                (checkedBases112)) ++
              ((checkedBases113) ++
                (checkedBases114)))) ++
          ((((checkedBases115) ++
                (checkedBases116)) ++
              ((checkedBases117) ++
                (checkedBases118))) ++
            (((checkedBases119) ++
                (checkedBases120)) ++
              ((checkedBases121) ++
                (checkedBases122)))))))

private theorem checked_bases_eq : extendedTerminalBases2446 = checkedBases :=
  eq_of_beq (by decide +kernel)

private theorem checked_bases_covered : ExtendedSuccessorBasesCovered2446 checkedBases :=
  extended_successor_bases_append2446
    (extended_successor_bases_append2446
      (extended_successor_bases_append2446
        (extended_successor_bases_append2446
          (extended_successor_bases_append2446
            (extended_successor_bases_append2446
              (checked_bases_000)
              (extended_successor_bases_append2446
                (checked_bases_001)
                (checked_bases_002)))
            (extended_successor_bases_append2446
              (extended_successor_bases_append2446
                (checked_bases_003)
                (checked_bases_004))
              (extended_successor_bases_append2446
                (checked_bases_005)
                (checked_bases_006))))
          (extended_successor_bases_append2446
            (extended_successor_bases_append2446
              (extended_successor_bases_append2446
                (checked_bases_007)
                (checked_bases_008))
              (extended_successor_bases_append2446
                (checked_bases_009)
                (checked_bases_010)))
            (extended_successor_bases_append2446
              (extended_successor_bases_append2446
                (checked_bases_011)
                (checked_bases_012))
              (extended_successor_bases_append2446
                (checked_bases_013)
                (checked_bases_014)))))
        (extended_successor_bases_append2446
          (extended_successor_bases_append2446
            (extended_successor_bases_append2446
              (checked_bases_015)
              (extended_successor_bases_append2446
                (checked_bases_016)
                (checked_bases_017)))
            (extended_successor_bases_append2446
              (extended_successor_bases_append2446
                (checked_bases_018)
                (checked_bases_019))
              (extended_successor_bases_append2446
                (checked_bases_020)
                (checked_bases_021))))
          (extended_successor_bases_append2446
            (extended_successor_bases_append2446
              (extended_successor_bases_append2446
                (checked_bases_022)
                (checked_bases_023))
              (extended_successor_bases_append2446
                (checked_bases_024)
                (checked_bases_025)))
            (extended_successor_bases_append2446
              (extended_successor_bases_append2446
                (checked_bases_026)
                (checked_bases_027))
              (extended_successor_bases_append2446
                (checked_bases_028)
                (checked_bases_029))))))
      (extended_successor_bases_append2446
        (extended_successor_bases_append2446
          (extended_successor_bases_append2446
            (extended_successor_bases_append2446
              (checked_bases_030)
              (extended_successor_bases_append2446
                (checked_bases_031)
                (checked_bases_032)))
            (extended_successor_bases_append2446
              (extended_successor_bases_append2446
                (checked_bases_033)
                (checked_bases_034))
              (extended_successor_bases_append2446
                (checked_bases_035)
                (checked_bases_036))))
          (extended_successor_bases_append2446
            (extended_successor_bases_append2446
              (extended_successor_bases_append2446
                (checked_bases_037)
                (checked_bases_038))
              (extended_successor_bases_append2446
                (checked_bases_039)
                (checked_bases_040)))
            (extended_successor_bases_append2446
              (extended_successor_bases_append2446
                (checked_bases_041)
                (checked_bases_042))
              (extended_successor_bases_append2446
                (checked_bases_043)
                (checked_bases_044)))))
        (extended_successor_bases_append2446
          (extended_successor_bases_append2446
            (extended_successor_bases_append2446
              (extended_successor_bases_append2446
                (checked_bases_045)
                (checked_bases_046))
              (extended_successor_bases_append2446
                (checked_bases_047)
                (checked_bases_048)))
            (extended_successor_bases_append2446
              (extended_successor_bases_append2446
                (checked_bases_049)
                (checked_bases_050))
              (extended_successor_bases_append2446
                (checked_bases_051)
                (checked_bases_052))))
          (extended_successor_bases_append2446
            (extended_successor_bases_append2446
              (extended_successor_bases_append2446
                (checked_bases_053)
                (checked_bases_054))
              (extended_successor_bases_append2446
                (checked_bases_055)
                (checked_bases_056)))
            (extended_successor_bases_append2446
              (extended_successor_bases_append2446
                (checked_bases_057)
                (checked_bases_058))
              (extended_successor_bases_append2446
                (checked_bases_059)
                (checked_bases_060)))))))
    (extended_successor_bases_append2446
      (extended_successor_bases_append2446
        (extended_successor_bases_append2446
          (extended_successor_bases_append2446
            (extended_successor_bases_append2446
              (checked_bases_061)
              (extended_successor_bases_append2446
                (checked_bases_062)
                (checked_bases_063)))
            (extended_successor_bases_append2446
              (extended_successor_bases_append2446
                (checked_bases_064)
                (checked_bases_065))
              (extended_successor_bases_append2446
                (checked_bases_066)
                (checked_bases_067))))
          (extended_successor_bases_append2446
            (extended_successor_bases_append2446
              (extended_successor_bases_append2446
                (checked_bases_068)
                (checked_bases_069))
              (extended_successor_bases_append2446
                (checked_bases_070)
                (checked_bases_071)))
            (extended_successor_bases_append2446
              (extended_successor_bases_append2446
                (checked_bases_072)
                (checked_bases_073))
              (extended_successor_bases_append2446
                (checked_bases_074)
                (checked_bases_075)))))
        (extended_successor_bases_append2446
          (extended_successor_bases_append2446
            (extended_successor_bases_append2446
              (extended_successor_bases_append2446
                (checked_bases_076)
                (checked_bases_077))
              (extended_successor_bases_append2446
                (checked_bases_078)
                (checked_bases_079)))
            (extended_successor_bases_append2446
              (extended_successor_bases_append2446
                (checked_bases_080)
                (checked_bases_081))
              (extended_successor_bases_append2446
                (checked_bases_082)
                (checked_bases_083))))
          (extended_successor_bases_append2446
            (extended_successor_bases_append2446
              (extended_successor_bases_append2446
                (checked_bases_084)
                (checked_bases_085))
              (extended_successor_bases_append2446
                (checked_bases_086)
                (checked_bases_087)))
            (extended_successor_bases_append2446
              (extended_successor_bases_append2446
                (checked_bases_088)
                (checked_bases_089))
              (extended_successor_bases_append2446
                (checked_bases_090)
                (checked_bases_091))))))
      (extended_successor_bases_append2446
        (extended_successor_bases_append2446
          (extended_successor_bases_append2446
            (extended_successor_bases_append2446
              (checked_bases_092)
              (extended_successor_bases_append2446
                (checked_bases_093)
                (checked_bases_094)))
            (extended_successor_bases_append2446
              (extended_successor_bases_append2446
                (checked_bases_095)
                (checked_bases_096))
              (extended_successor_bases_append2446
                (checked_bases_097)
                (checked_bases_098))))
          (extended_successor_bases_append2446
            (extended_successor_bases_append2446
              (extended_successor_bases_append2446
                (checked_bases_099)
                (checked_bases_100))
              (extended_successor_bases_append2446
                (checked_bases_101)
                (checked_bases_102)))
            (extended_successor_bases_append2446
              (extended_successor_bases_append2446
                (checked_bases_103)
                (checked_bases_104))
              (extended_successor_bases_append2446
                (checked_bases_105)
                (checked_bases_106)))))
        (extended_successor_bases_append2446
          (extended_successor_bases_append2446
            (extended_successor_bases_append2446
              (extended_successor_bases_append2446
                (checked_bases_107)
                (checked_bases_108))
              (extended_successor_bases_append2446
                (checked_bases_109)
                (checked_bases_110)))
            (extended_successor_bases_append2446
              (extended_successor_bases_append2446
                (checked_bases_111)
                (checked_bases_112))
              (extended_successor_bases_append2446
                (checked_bases_113)
                (checked_bases_114))))
          (extended_successor_bases_append2446
            (extended_successor_bases_append2446
              (extended_successor_bases_append2446
                (checked_bases_115)
                (checked_bases_116))
              (extended_successor_bases_append2446
                (checked_bases_117)
                (checked_bases_118)))
            (extended_successor_bases_append2446
              (extended_successor_bases_append2446
                (checked_bases_119)
                (checked_bases_120))
              (extended_successor_bases_append2446
                (checked_bases_121)
                (checked_bases_122)))))))

/-- Every prime successor in the new interval is present in the extended catalogue. -/
theorem extended_successor_covered2446 {A a j p : ℕ}
    (hA : A ∈ extendedTerminalBases2446) (ha : 1 ≤ a) (hp : p.Prime)
    (hLower : exteriorLimit2446 < p) (hMod : p % 3 = 1)
    (hLimit : p ≤ extendedExteriorLimit2446)
    (hEq : p + 1 = 2 ^ a * 11 ^ j * A) : p ∈ extendedExteriorPrimes2446 :=
  checked_bases_covered (checked_bases_eq ▸ hA) ha hp hLower hMod hLimit hEq

#print axioms extended_successor_covered2446

end OMA.Erdos1052Z11ExtendedSuccessorChecks2446
