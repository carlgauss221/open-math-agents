import Erdos1052Z11FourCoreSuccessorChecks2446Block000
import Erdos1052Z11FourCoreSuccessorChecks2446Block003
import Erdos1052Z11FourCoreSuccessorChecks2446Block006
import Erdos1052Z11FourCoreSuccessorChecks2446Block009
import Erdos1052Z11FourCoreSuccessorChecks2446Block012
import Erdos1052Z11FourCoreSuccessorChecks2446Block015
import Erdos1052Z11FourCoreSuccessorChecks2446Block018
import Erdos1052Z11FourCoreSuccessorChecks2446Block021
import Erdos1052Z11FourCoreSuccessorChecks2446Block023
import Erdos1052Z11FourCoreSuccessorChecks2446Block026
import Erdos1052Z11FourCoreSuccessorChecks2446Block029
import Erdos1052Z11FourCoreSuccessorChecks2446Block031
import Erdos1052Z11FourCoreSuccessorChecks2446Block034
import Erdos1052Z11FourCoreSuccessorChecks2446Block036
import Erdos1052Z11FourCoreSuccessorChecks2446Block038
import Erdos1052Z11FourCoreSuccessorChecks2446Block041
import Erdos1052Z11FourCoreSuccessorChecks2446Block043
import Erdos1052Z11FourCoreSuccessorChecks2446Block046
import Erdos1052Z11FourCoreSuccessorChecks2446Block048
import Erdos1052Z11FourCoreSuccessorChecks2446Block050
import Erdos1052Z11FourCoreSuccessorChecks2446Block052
import Erdos1052Z11FourCoreSuccessorChecks2446Block054
import Erdos1052Z11FourCoreSuccessorChecks2446Block056
import Erdos1052Z11FourCoreSuccessorChecks2446Block058
import Erdos1052Z11FourCoreSuccessorChecks2446Block060
import Erdos1052Z11FourCoreSuccessorChecks2446Block062
import Erdos1052Z11FourCoreSuccessorChecks2446Block064
import Erdos1052Z11FourCoreSuccessorChecks2446Block066
import Erdos1052Z11FourCoreSuccessorChecks2446Block069
import Erdos1052Z11FourCoreSuccessorChecks2446Block072
import Erdos1052Z11FourCoreSuccessorChecks2446Block074
import Erdos1052Z11FourCoreSuccessorChecks2446Block076
import Erdos1052Z11FourCoreSuccessorChecks2446Block079
import Erdos1052Z11FourCoreSuccessorChecks2446Block081
import Erdos1052Z11FourCoreSuccessorChecks2446Block083
import Erdos1052Z11FourCoreSuccessorChecks2446Block086
import Erdos1052Z11FourCoreSuccessorChecks2446Block089
import Erdos1052Z11FourCoreSuccessorChecks2446Block093
import Erdos1052Z11FourCoreSuccessorChecks2446Block097
import Erdos1052Z11FourCoreSuccessorChecks2446Block101
import Erdos1052Z11FourCoreSuccessorChecks2446Block105
import Erdos1052Z11FourCoreSuccessorChecks2446Block109
import Erdos1052Z11FourCoreSuccessorChecks2446Block113
import Erdos1052Z11FourCoreSuccessorChecks2446Block117
import Erdos1052Z11FourCoreSuccessorChecks2446Block121
import Erdos1052Z11FourCoreSuccessorChecks2446Block125
import Erdos1052Z11FourCoreSuccessorChecks2446Block129
import Erdos1052Z11FourCoreSuccessorChecks2446Block133
import Erdos1052Z11FourCoreSuccessorChecks2446Block137
import Erdos1052Z11FourCoreSuccessorChecks2446Block141

namespace OMA.Erdos1052Z11FourCoreSuccessorChecks2446

open OMA.Erdos1052Z11ExtendedSuccessorData2446 (extendedExteriorLimit2446)
open OMA.Erdos1052Z11FourCoreSuccessorData2446
  (fourCoreExteriorLimit2446 fourCoreExteriorPrimes2446 fourCoreTerminalBases2446)

set_option maxRecDepth 55000
set_option maxHeartbeats 12000000

private def checkedBases : List ℕ :=
  (((((((checkedBases000) ++
                (checkedBases001)) ++
              ((checkedBases002) ++
                (checkedBases003))) ++
            (((checkedBases004) ++
                (checkedBases005)) ++
              ((checkedBases006) ++
                (checkedBases007)))) ++
          ((((checkedBases008) ++
                (checkedBases009)) ++
              ((checkedBases010) ++
                (checkedBases011))) ++
            (((checkedBases012) ++
                (checkedBases013)) ++
              ((checkedBases014) ++
                ((checkedBases015) ++
                  (checkedBases016)))))) ++
        (((((checkedBases017) ++
                (checkedBases018)) ++
              ((checkedBases019) ++
                (checkedBases020))) ++
            (((checkedBases021) ++
                (checkedBases022)) ++
              ((checkedBases023) ++
                ((checkedBases024) ++
                  (checkedBases025))))) ++
          ((((checkedBases026) ++
                (checkedBases027)) ++
              ((checkedBases028) ++
                (checkedBases029))) ++
            (((checkedBases030) ++
                (checkedBases031)) ++
              ((checkedBases032) ++
                ((checkedBases033) ++
                  (checkedBases034))))))) ++
      ((((((checkedBases035) ++
                (checkedBases036)) ++
              ((checkedBases037) ++
                (checkedBases038))) ++
            (((checkedBases039) ++
                (checkedBases040)) ++
              ((checkedBases041) ++
                ((checkedBases042) ++
                  (checkedBases043))))) ++
          ((((checkedBases044) ++
                (checkedBases045)) ++
              ((checkedBases046) ++
                (checkedBases047))) ++
            (((checkedBases048) ++
                (checkedBases049)) ++
              ((checkedBases050) ++
                ((checkedBases051) ++
                  (checkedBases052)))))) ++
        (((((checkedBases053) ++
                (checkedBases054)) ++
              ((checkedBases055) ++
                (checkedBases056))) ++
            (((checkedBases057) ++
                (checkedBases058)) ++
              ((checkedBases059) ++
                ((checkedBases060) ++
                  (checkedBases061))))) ++
          ((((checkedBases062) ++
                (checkedBases063)) ++
              ((checkedBases064) ++
                (checkedBases065))) ++
            (((checkedBases066) ++
                (checkedBases067)) ++
              ((checkedBases068) ++
                ((checkedBases069) ++
                  (checkedBases070)))))))) ++
    (((((((checkedBases071) ++
                (checkedBases072)) ++
              ((checkedBases073) ++
                (checkedBases074))) ++
            (((checkedBases075) ++
                (checkedBases076)) ++
              ((checkedBases077) ++
                (checkedBases078)))) ++
          ((((checkedBases079) ++
                (checkedBases080)) ++
              ((checkedBases081) ++
                (checkedBases082))) ++
            (((checkedBases083) ++
                (checkedBases084)) ++
              ((checkedBases085) ++
                ((checkedBases086) ++
                  (checkedBases087)))))) ++
        (((((checkedBases088) ++
                (checkedBases089)) ++
              ((checkedBases090) ++
                (checkedBases091))) ++
            (((checkedBases092) ++
                (checkedBases093)) ++
              ((checkedBases094) ++
                ((checkedBases095) ++
                  (checkedBases096))))) ++
          ((((checkedBases097) ++
                (checkedBases098)) ++
              ((checkedBases099) ++
                (checkedBases100))) ++
            (((checkedBases101) ++
                (checkedBases102)) ++
              ((checkedBases103) ++
                ((checkedBases104) ++
                  (checkedBases105))))))) ++
      ((((((checkedBases106) ++
                (checkedBases107)) ++
              ((checkedBases108) ++
                (checkedBases109))) ++
            (((checkedBases110) ++
                (checkedBases111)) ++
              ((checkedBases112) ++
                ((checkedBases113) ++
                  (checkedBases114))))) ++
          ((((checkedBases115) ++
                (checkedBases116)) ++
              ((checkedBases117) ++
                (checkedBases118))) ++
            (((checkedBases119) ++
                (checkedBases120)) ++
              ((checkedBases121) ++
                ((checkedBases122) ++
                  (checkedBases123)))))) ++
        (((((checkedBases124) ++
                (checkedBases125)) ++
              ((checkedBases126) ++
                (checkedBases127))) ++
            (((checkedBases128) ++
                (checkedBases129)) ++
              ((checkedBases130) ++
                ((checkedBases131) ++
                  (checkedBases132))))) ++
          ((((checkedBases133) ++
                (checkedBases134)) ++
              ((checkedBases135) ++
                (checkedBases136))) ++
            (((checkedBases137) ++
                (checkedBases138)) ++
              ((checkedBases139) ++
                ((checkedBases140) ++
                  (checkedBases141))))))))

private theorem checked_bases_eq : fourCoreTerminalBases2446 = checkedBases :=
  eq_of_beq (by decide +kernel)

private theorem checked_bases_covered : FourCoreSuccessorBasesCovered2446 checkedBases :=
  four_core_successor_bases_append2446
    (four_core_successor_bases_append2446
      (four_core_successor_bases_append2446
        (four_core_successor_bases_append2446
          (four_core_successor_bases_append2446
            (four_core_successor_bases_append2446
              (four_core_successor_bases_append2446
                (checked_bases_000)
                (checked_bases_001))
              (four_core_successor_bases_append2446
                (checked_bases_002)
                (checked_bases_003)))
            (four_core_successor_bases_append2446
              (four_core_successor_bases_append2446
                (checked_bases_004)
                (checked_bases_005))
              (four_core_successor_bases_append2446
                (checked_bases_006)
                (checked_bases_007))))
          (four_core_successor_bases_append2446
            (four_core_successor_bases_append2446
              (four_core_successor_bases_append2446
                (checked_bases_008)
                (checked_bases_009))
              (four_core_successor_bases_append2446
                (checked_bases_010)
                (checked_bases_011)))
            (four_core_successor_bases_append2446
              (four_core_successor_bases_append2446
                (checked_bases_012)
                (checked_bases_013))
              (four_core_successor_bases_append2446
                (checked_bases_014)
                (four_core_successor_bases_append2446
                  (checked_bases_015)
                  (checked_bases_016))))))
        (four_core_successor_bases_append2446
          (four_core_successor_bases_append2446
            (four_core_successor_bases_append2446
              (four_core_successor_bases_append2446
                (checked_bases_017)
                (checked_bases_018))
              (four_core_successor_bases_append2446
                (checked_bases_019)
                (checked_bases_020)))
            (four_core_successor_bases_append2446
              (four_core_successor_bases_append2446
                (checked_bases_021)
                (checked_bases_022))
              (four_core_successor_bases_append2446
                (checked_bases_023)
                (four_core_successor_bases_append2446
                  (checked_bases_024)
                  (checked_bases_025)))))
          (four_core_successor_bases_append2446
            (four_core_successor_bases_append2446
              (four_core_successor_bases_append2446
                (checked_bases_026)
                (checked_bases_027))
              (four_core_successor_bases_append2446
                (checked_bases_028)
                (checked_bases_029)))
            (four_core_successor_bases_append2446
              (four_core_successor_bases_append2446
                (checked_bases_030)
                (checked_bases_031))
              (four_core_successor_bases_append2446
                (checked_bases_032)
                (four_core_successor_bases_append2446
                  (checked_bases_033)
                  (checked_bases_034)))))))
      (four_core_successor_bases_append2446
        (four_core_successor_bases_append2446
          (four_core_successor_bases_append2446
            (four_core_successor_bases_append2446
              (four_core_successor_bases_append2446
                (checked_bases_035)
                (checked_bases_036))
              (four_core_successor_bases_append2446
                (checked_bases_037)
                (checked_bases_038)))
            (four_core_successor_bases_append2446
              (four_core_successor_bases_append2446
                (checked_bases_039)
                (checked_bases_040))
              (four_core_successor_bases_append2446
                (checked_bases_041)
                (four_core_successor_bases_append2446
                  (checked_bases_042)
                  (checked_bases_043)))))
          (four_core_successor_bases_append2446
            (four_core_successor_bases_append2446
              (four_core_successor_bases_append2446
                (checked_bases_044)
                (checked_bases_045))
              (four_core_successor_bases_append2446
                (checked_bases_046)
                (checked_bases_047)))
            (four_core_successor_bases_append2446
              (four_core_successor_bases_append2446
                (checked_bases_048)
                (checked_bases_049))
              (four_core_successor_bases_append2446
                (checked_bases_050)
                (four_core_successor_bases_append2446
                  (checked_bases_051)
                  (checked_bases_052))))))
        (four_core_successor_bases_append2446
          (four_core_successor_bases_append2446
            (four_core_successor_bases_append2446
              (four_core_successor_bases_append2446
                (checked_bases_053)
                (checked_bases_054))
              (four_core_successor_bases_append2446
                (checked_bases_055)
                (checked_bases_056)))
            (four_core_successor_bases_append2446
              (four_core_successor_bases_append2446
                (checked_bases_057)
                (checked_bases_058))
              (four_core_successor_bases_append2446
                (checked_bases_059)
                (four_core_successor_bases_append2446
                  (checked_bases_060)
                  (checked_bases_061)))))
          (four_core_successor_bases_append2446
            (four_core_successor_bases_append2446
              (four_core_successor_bases_append2446
                (checked_bases_062)
                (checked_bases_063))
              (four_core_successor_bases_append2446
                (checked_bases_064)
                (checked_bases_065)))
            (four_core_successor_bases_append2446
              (four_core_successor_bases_append2446
                (checked_bases_066)
                (checked_bases_067))
              (four_core_successor_bases_append2446
                (checked_bases_068)
                (four_core_successor_bases_append2446
                  (checked_bases_069)
                  (checked_bases_070))))))))
    (four_core_successor_bases_append2446
      (four_core_successor_bases_append2446
        (four_core_successor_bases_append2446
          (four_core_successor_bases_append2446
            (four_core_successor_bases_append2446
              (four_core_successor_bases_append2446
                (checked_bases_071)
                (checked_bases_072))
              (four_core_successor_bases_append2446
                (checked_bases_073)
                (checked_bases_074)))
            (four_core_successor_bases_append2446
              (four_core_successor_bases_append2446
                (checked_bases_075)
                (checked_bases_076))
              (four_core_successor_bases_append2446
                (checked_bases_077)
                (checked_bases_078))))
          (four_core_successor_bases_append2446
            (four_core_successor_bases_append2446
              (four_core_successor_bases_append2446
                (checked_bases_079)
                (checked_bases_080))
              (four_core_successor_bases_append2446
                (checked_bases_081)
                (checked_bases_082)))
            (four_core_successor_bases_append2446
              (four_core_successor_bases_append2446
                (checked_bases_083)
                (checked_bases_084))
              (four_core_successor_bases_append2446
                (checked_bases_085)
                (four_core_successor_bases_append2446
                  (checked_bases_086)
                  (checked_bases_087))))))
        (four_core_successor_bases_append2446
          (four_core_successor_bases_append2446
            (four_core_successor_bases_append2446
              (four_core_successor_bases_append2446
                (checked_bases_088)
                (checked_bases_089))
              (four_core_successor_bases_append2446
                (checked_bases_090)
                (checked_bases_091)))
            (four_core_successor_bases_append2446
              (four_core_successor_bases_append2446
                (checked_bases_092)
                (checked_bases_093))
              (four_core_successor_bases_append2446
                (checked_bases_094)
                (four_core_successor_bases_append2446
                  (checked_bases_095)
                  (checked_bases_096)))))
          (four_core_successor_bases_append2446
            (four_core_successor_bases_append2446
              (four_core_successor_bases_append2446
                (checked_bases_097)
                (checked_bases_098))
              (four_core_successor_bases_append2446
                (checked_bases_099)
                (checked_bases_100)))
            (four_core_successor_bases_append2446
              (four_core_successor_bases_append2446
                (checked_bases_101)
                (checked_bases_102))
              (four_core_successor_bases_append2446
                (checked_bases_103)
                (four_core_successor_bases_append2446
                  (checked_bases_104)
                  (checked_bases_105)))))))
      (four_core_successor_bases_append2446
        (four_core_successor_bases_append2446
          (four_core_successor_bases_append2446
            (four_core_successor_bases_append2446
              (four_core_successor_bases_append2446
                (checked_bases_106)
                (checked_bases_107))
              (four_core_successor_bases_append2446
                (checked_bases_108)
                (checked_bases_109)))
            (four_core_successor_bases_append2446
              (four_core_successor_bases_append2446
                (checked_bases_110)
                (checked_bases_111))
              (four_core_successor_bases_append2446
                (checked_bases_112)
                (four_core_successor_bases_append2446
                  (checked_bases_113)
                  (checked_bases_114)))))
          (four_core_successor_bases_append2446
            (four_core_successor_bases_append2446
              (four_core_successor_bases_append2446
                (checked_bases_115)
                (checked_bases_116))
              (four_core_successor_bases_append2446
                (checked_bases_117)
                (checked_bases_118)))
            (four_core_successor_bases_append2446
              (four_core_successor_bases_append2446
                (checked_bases_119)
                (checked_bases_120))
              (four_core_successor_bases_append2446
                (checked_bases_121)
                (four_core_successor_bases_append2446
                  (checked_bases_122)
                  (checked_bases_123))))))
        (four_core_successor_bases_append2446
          (four_core_successor_bases_append2446
            (four_core_successor_bases_append2446
              (four_core_successor_bases_append2446
                (checked_bases_124)
                (checked_bases_125))
              (four_core_successor_bases_append2446
                (checked_bases_126)
                (checked_bases_127)))
            (four_core_successor_bases_append2446
              (four_core_successor_bases_append2446
                (checked_bases_128)
                (checked_bases_129))
              (four_core_successor_bases_append2446
                (checked_bases_130)
                (four_core_successor_bases_append2446
                  (checked_bases_131)
                  (checked_bases_132)))))
          (four_core_successor_bases_append2446
            (four_core_successor_bases_append2446
              (four_core_successor_bases_append2446
                (checked_bases_133)
                (checked_bases_134))
              (four_core_successor_bases_append2446
                (checked_bases_135)
                (checked_bases_136)))
            (four_core_successor_bases_append2446
              (four_core_successor_bases_append2446
                (checked_bases_137)
                (checked_bases_138))
              (four_core_successor_bases_append2446
                (checked_bases_139)
                (four_core_successor_bases_append2446
                  (checked_bases_140)
                  (checked_bases_141))))))))

/-- Every prime successor in the new interval is present in the extended catalogue. -/
theorem four_core_successor_covered2446 {A a j p : ℕ}
    (hA : A ∈ fourCoreTerminalBases2446) (ha : 1 ≤ a) (hp : p.Prime)
    (hLower : extendedExteriorLimit2446 < p) (hMod : p % 3 = 1)
    (hLimit : p ≤ fourCoreExteriorLimit2446)
    (hEq : p + 1 = 2 ^ a * 11 ^ j * A) : p ∈ fourCoreExteriorPrimes2446 :=
  checked_bases_covered (checked_bases_eq ▸ hA) ha hp hLower hMod hLimit hEq

#print axioms four_core_successor_covered2446

end OMA.Erdos1052Z11FourCoreSuccessorChecks2446
