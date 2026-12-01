import Erdos1052Z11PairCoreSuccessorChecks2446Block000
import Erdos1052Z11PairCoreSuccessorChecks2446Block003
import Erdos1052Z11PairCoreSuccessorChecks2446Block006
import Erdos1052Z11PairCoreSuccessorChecks2446Block010
import Erdos1052Z11PairCoreSuccessorChecks2446Block013
import Erdos1052Z11PairCoreSuccessorChecks2446Block016
import Erdos1052Z11PairCoreSuccessorChecks2446Block019
import Erdos1052Z11PairCoreSuccessorChecks2446Block021
import Erdos1052Z11PairCoreSuccessorChecks2446Block023
import Erdos1052Z11PairCoreSuccessorChecks2446Block025
import Erdos1052Z11PairCoreSuccessorChecks2446Block028
import Erdos1052Z11PairCoreSuccessorChecks2446Block031
import Erdos1052Z11PairCoreSuccessorChecks2446Block033
import Erdos1052Z11PairCoreSuccessorChecks2446Block035
import Erdos1052Z11PairCoreSuccessorChecks2446Block037
import Erdos1052Z11PairCoreSuccessorChecks2446Block039
import Erdos1052Z11PairCoreSuccessorChecks2446Block042
import Erdos1052Z11PairCoreSuccessorChecks2446Block044
import Erdos1052Z11PairCoreSuccessorChecks2446Block046
import Erdos1052Z11PairCoreSuccessorChecks2446Block049
import Erdos1052Z11PairCoreSuccessorChecks2446Block051
import Erdos1052Z11PairCoreSuccessorChecks2446Block054
import Erdos1052Z11PairCoreSuccessorChecks2446Block057
import Erdos1052Z11PairCoreSuccessorChecks2446Block060
import Erdos1052Z11PairCoreSuccessorChecks2446Block062
import Erdos1052Z11PairCoreSuccessorChecks2446Block064
import Erdos1052Z11PairCoreSuccessorChecks2446Block066
import Erdos1052Z11PairCoreSuccessorChecks2446Block068
import Erdos1052Z11PairCoreSuccessorChecks2446Block071
import Erdos1052Z11PairCoreSuccessorChecks2446Block074
import Erdos1052Z11PairCoreSuccessorChecks2446Block077
import Erdos1052Z11PairCoreSuccessorChecks2446Block080
import Erdos1052Z11PairCoreSuccessorChecks2446Block083
import Erdos1052Z11PairCoreSuccessorChecks2446Block086
import Erdos1052Z11PairCoreSuccessorChecks2446Block090
import Erdos1052Z11PairCoreSuccessorChecks2446Block094
import Erdos1052Z11PairCoreSuccessorChecks2446Block098
import Erdos1052Z11PairCoreSuccessorChecks2446Block102
import Erdos1052Z11PairCoreSuccessorChecks2446Block106
import Erdos1052Z11PairCoreSuccessorChecks2446Block110
import Erdos1052Z11PairCoreSuccessorChecks2446Block114
import Erdos1052Z11PairCoreSuccessorChecks2446Block118
import Erdos1052Z11PairCoreSuccessorChecks2446Block122
import Erdos1052Z11PairCoreSuccessorChecks2446Block126
import Erdos1052Z11PairCoreSuccessorChecks2446Block130
import Erdos1052Z11PairCoreSuccessorChecks2446Block134
import Erdos1052Z11PairCoreSuccessorChecks2446Block138
import Erdos1052Z11PairCoreSuccessorChecks2446Block140
import Erdos1052Z11PairCoreSuccessorChecks2446Block143
import Erdos1052Z11PairCoreSuccessorChecks2446Block145
import Erdos1052Z11PairCoreSuccessorChecks2446Block148
import Erdos1052Z11PairCoreSuccessorChecks2446Block150
import Erdos1052Z11PairCoreSuccessorChecks2446Block152
import Erdos1052Z11PairCoreSuccessorChecks2446Block155
import Erdos1052Z11PairCoreSuccessorChecks2446Block157
import Erdos1052Z11PairCoreSuccessorChecks2446Block159
import Erdos1052Z11PairCoreSuccessorChecks2446Block162
import Erdos1052Z11PairCoreSuccessorChecks2446Block165
import Erdos1052Z11PairCoreSuccessorChecks2446Block169
import Erdos1052Z11PairCoreSuccessorChecks2446Block173
import Erdos1052Z11PairCoreSuccessorChecks2446Block177
import Erdos1052Z11PairCoreSuccessorChecks2446Block181
import Erdos1052Z11PairCoreSuccessorChecks2446Block185
import Erdos1052Z11PairCoreSuccessorChecks2446Block189
import Erdos1052Z11PairCoreSuccessorChecks2446Block193

namespace OMA.Erdos1052Z11PairCoreSuccessorChecks2446

open OMA.Erdos1052Z11FourCoreSuccessorData2446 (fourCoreExteriorLimit2446)
open OMA.Erdos1052Z11PairCoreSuccessorData2446
  (pairCoreExteriorLimit2446 pairCoreCoreProducts2446 pairCoreExteriorPrimes2446
    pairCoreMixedBases2446 pairCoreTerminalBases2446)

set_option maxRecDepth 60000
set_option maxHeartbeats 12000000

private def checkedCoreBases : List ℕ :=
  (((checkedBases000) ++
        (checkedBases001)) ++
      ((checkedBases002) ++
        ((checkedBases003) ++
          (checkedBases004)))) ++
    (((checkedBases005) ++
        (checkedBases006)) ++
      ((checkedBases007) ++
        ((checkedBases008) ++
          (checkedBases009))))

private theorem checked_core_eq : pairCoreCoreProducts2446 = checkedCoreBases :=
  eq_of_beq (by decide +kernel)

private theorem checked_core_covered : PairCoreSuccessorBasesCovered2446 checkedCoreBases :=
  pair_core_successor_bases_append2446
    (pair_core_successor_bases_append2446
      (pair_core_successor_bases_append2446
        (checked_bases_000)
        (checked_bases_001))
      (pair_core_successor_bases_append2446
        (checked_bases_002)
        (pair_core_successor_bases_append2446
          (checked_bases_003)
          (checked_bases_004))))
    (pair_core_successor_bases_append2446
      (pair_core_successor_bases_append2446
        (checked_bases_005)
        (checked_bases_006))
      (pair_core_successor_bases_append2446
        (checked_bases_007)
        (pair_core_successor_bases_append2446
          (checked_bases_008)
          (checked_bases_009))))

private def checkedExteriorBases : List ℕ :=
  ((((((checkedBases010) ++
              ((checkedBases011) ++
                (checkedBases012))) ++
            (((checkedBases013) ++
                (checkedBases014)) ++
              ((checkedBases015) ++
                (checkedBases016)))) ++
          ((((checkedBases017) ++
                (checkedBases018)) ++
              ((checkedBases019) ++
                (checkedBases020))) ++
            (((checkedBases021) ++
                (checkedBases022)) ++
              ((checkedBases023) ++
                (checkedBases024))))) ++
        (((((checkedBases025) ++
                (checkedBases026)) ++
              ((checkedBases027) ++
                (checkedBases028))) ++
            (((checkedBases029) ++
                (checkedBases030)) ++
              ((checkedBases031) ++
                (checkedBases032)))) ++
          ((((checkedBases033) ++
                (checkedBases034)) ++
              ((checkedBases035) ++
                (checkedBases036))) ++
            (((checkedBases037) ++
                (checkedBases038)) ++
              ((checkedBases039) ++
                (checkedBases040)))))) ++
      ((((((checkedBases041) ++
                (checkedBases042)) ++
              ((checkedBases043) ++
                (checkedBases044))) ++
            (((checkedBases045) ++
                (checkedBases046)) ++
              ((checkedBases047) ++
                (checkedBases048)))) ++
          ((((checkedBases049) ++
                (checkedBases050)) ++
              ((checkedBases051) ++
                (checkedBases052))) ++
            (((checkedBases053) ++
                (checkedBases054)) ++
              ((checkedBases055) ++
                (checkedBases056))))) ++
        (((((checkedBases057) ++
                (checkedBases058)) ++
              ((checkedBases059) ++
                (checkedBases060))) ++
            (((checkedBases061) ++
                (checkedBases062)) ++
              ((checkedBases063) ++
                (checkedBases064)))) ++
          ((((checkedBases065) ++
                (checkedBases066)) ++
              ((checkedBases067) ++
                (checkedBases068))) ++
            (((checkedBases069) ++
                (checkedBases070)) ++
              ((checkedBases071) ++
                (checkedBases072))))))) ++
    (((((((checkedBases073) ++
                (checkedBases074)) ++
              ((checkedBases075) ++
                (checkedBases076))) ++
            (((checkedBases077) ++
                (checkedBases078)) ++
              ((checkedBases079) ++
                (checkedBases080)))) ++
          ((((checkedBases081) ++
                (checkedBases082)) ++
              ((checkedBases083) ++
                (checkedBases084))) ++
            (((checkedBases085) ++
                (checkedBases086)) ++
              ((checkedBases087) ++
                (checkedBases088))))) ++
        (((((checkedBases089) ++
                (checkedBases090)) ++
              ((checkedBases091) ++
                (checkedBases092))) ++
            (((checkedBases093) ++
                (checkedBases094)) ++
              ((checkedBases095) ++
                (checkedBases096)))) ++
          ((((checkedBases097) ++
                (checkedBases098)) ++
              ((checkedBases099) ++
                (checkedBases100))) ++
            (((checkedBases101) ++
                (checkedBases102)) ++
              ((checkedBases103) ++
                (checkedBases104)))))) ++
      ((((((checkedBases105) ++
                (checkedBases106)) ++
              ((checkedBases107) ++
                (checkedBases108))) ++
            (((checkedBases109) ++
                (checkedBases110)) ++
              ((checkedBases111) ++
                (checkedBases112)))) ++
          ((((checkedBases113) ++
                (checkedBases114)) ++
              ((checkedBases115) ++
                (checkedBases116))) ++
            (((checkedBases117) ++
                (checkedBases118)) ++
              ((checkedBases119) ++
                (checkedBases120))))) ++
        (((((checkedBases121) ++
                (checkedBases122)) ++
              ((checkedBases123) ++
                (checkedBases124))) ++
            (((checkedBases125) ++
                (checkedBases126)) ++
              ((checkedBases127) ++
                (checkedBases128)))) ++
          ((((checkedBases129) ++
                (checkedBases130)) ++
              ((checkedBases131) ++
                (checkedBases132))) ++
            (((checkedBases133) ++
                (checkedBases134)) ++
              ((checkedBases135) ++
                (checkedBases136)))))))

private theorem checked_exterior_eq : pairCoreExteriorPrimes2446 = checkedExteriorBases :=
  eq_of_beq (by decide +kernel)

private theorem checked_exterior_covered : PairCoreSuccessorBasesCovered2446 checkedExteriorBases :=
  pair_core_successor_bases_append2446
    (pair_core_successor_bases_append2446
      (pair_core_successor_bases_append2446
        (pair_core_successor_bases_append2446
          (pair_core_successor_bases_append2446
            (pair_core_successor_bases_append2446
              (checked_bases_010)
              (pair_core_successor_bases_append2446
                (checked_bases_011)
                (checked_bases_012)))
            (pair_core_successor_bases_append2446
              (pair_core_successor_bases_append2446
                (checked_bases_013)
                (checked_bases_014))
              (pair_core_successor_bases_append2446
                (checked_bases_015)
                (checked_bases_016))))
          (pair_core_successor_bases_append2446
            (pair_core_successor_bases_append2446
              (pair_core_successor_bases_append2446
                (checked_bases_017)
                (checked_bases_018))
              (pair_core_successor_bases_append2446
                (checked_bases_019)
                (checked_bases_020)))
            (pair_core_successor_bases_append2446
              (pair_core_successor_bases_append2446
                (checked_bases_021)
                (checked_bases_022))
              (pair_core_successor_bases_append2446
                (checked_bases_023)
                (checked_bases_024)))))
        (pair_core_successor_bases_append2446
          (pair_core_successor_bases_append2446
            (pair_core_successor_bases_append2446
              (pair_core_successor_bases_append2446
                (checked_bases_025)
                (checked_bases_026))
              (pair_core_successor_bases_append2446
                (checked_bases_027)
                (checked_bases_028)))
            (pair_core_successor_bases_append2446
              (pair_core_successor_bases_append2446
                (checked_bases_029)
                (checked_bases_030))
              (pair_core_successor_bases_append2446
                (checked_bases_031)
                (checked_bases_032))))
          (pair_core_successor_bases_append2446
            (pair_core_successor_bases_append2446
              (pair_core_successor_bases_append2446
                (checked_bases_033)
                (checked_bases_034))
              (pair_core_successor_bases_append2446
                (checked_bases_035)
                (checked_bases_036)))
            (pair_core_successor_bases_append2446
              (pair_core_successor_bases_append2446
                (checked_bases_037)
                (checked_bases_038))
              (pair_core_successor_bases_append2446
                (checked_bases_039)
                (checked_bases_040))))))
      (pair_core_successor_bases_append2446
        (pair_core_successor_bases_append2446
          (pair_core_successor_bases_append2446
            (pair_core_successor_bases_append2446
              (pair_core_successor_bases_append2446
                (checked_bases_041)
                (checked_bases_042))
              (pair_core_successor_bases_append2446
                (checked_bases_043)
                (checked_bases_044)))
            (pair_core_successor_bases_append2446
              (pair_core_successor_bases_append2446
                (checked_bases_045)
                (checked_bases_046))
              (pair_core_successor_bases_append2446
                (checked_bases_047)
                (checked_bases_048))))
          (pair_core_successor_bases_append2446
            (pair_core_successor_bases_append2446
              (pair_core_successor_bases_append2446
                (checked_bases_049)
                (checked_bases_050))
              (pair_core_successor_bases_append2446
                (checked_bases_051)
                (checked_bases_052)))
            (pair_core_successor_bases_append2446
              (pair_core_successor_bases_append2446
                (checked_bases_053)
                (checked_bases_054))
              (pair_core_successor_bases_append2446
                (checked_bases_055)
                (checked_bases_056)))))
        (pair_core_successor_bases_append2446
          (pair_core_successor_bases_append2446
            (pair_core_successor_bases_append2446
              (pair_core_successor_bases_append2446
                (checked_bases_057)
                (checked_bases_058))
              (pair_core_successor_bases_append2446
                (checked_bases_059)
                (checked_bases_060)))
            (pair_core_successor_bases_append2446
              (pair_core_successor_bases_append2446
                (checked_bases_061)
                (checked_bases_062))
              (pair_core_successor_bases_append2446
                (checked_bases_063)
                (checked_bases_064))))
          (pair_core_successor_bases_append2446
            (pair_core_successor_bases_append2446
              (pair_core_successor_bases_append2446
                (checked_bases_065)
                (checked_bases_066))
              (pair_core_successor_bases_append2446
                (checked_bases_067)
                (checked_bases_068)))
            (pair_core_successor_bases_append2446
              (pair_core_successor_bases_append2446
                (checked_bases_069)
                (checked_bases_070))
              (pair_core_successor_bases_append2446
                (checked_bases_071)
                (checked_bases_072)))))))
    (pair_core_successor_bases_append2446
      (pair_core_successor_bases_append2446
        (pair_core_successor_bases_append2446
          (pair_core_successor_bases_append2446
            (pair_core_successor_bases_append2446
              (pair_core_successor_bases_append2446
                (checked_bases_073)
                (checked_bases_074))
              (pair_core_successor_bases_append2446
                (checked_bases_075)
                (checked_bases_076)))
            (pair_core_successor_bases_append2446
              (pair_core_successor_bases_append2446
                (checked_bases_077)
                (checked_bases_078))
              (pair_core_successor_bases_append2446
                (checked_bases_079)
                (checked_bases_080))))
          (pair_core_successor_bases_append2446
            (pair_core_successor_bases_append2446
              (pair_core_successor_bases_append2446
                (checked_bases_081)
                (checked_bases_082))
              (pair_core_successor_bases_append2446
                (checked_bases_083)
                (checked_bases_084)))
            (pair_core_successor_bases_append2446
              (pair_core_successor_bases_append2446
                (checked_bases_085)
                (checked_bases_086))
              (pair_core_successor_bases_append2446
                (checked_bases_087)
                (checked_bases_088)))))
        (pair_core_successor_bases_append2446
          (pair_core_successor_bases_append2446
            (pair_core_successor_bases_append2446
              (pair_core_successor_bases_append2446
                (checked_bases_089)
                (checked_bases_090))
              (pair_core_successor_bases_append2446
                (checked_bases_091)
                (checked_bases_092)))
            (pair_core_successor_bases_append2446
              (pair_core_successor_bases_append2446
                (checked_bases_093)
                (checked_bases_094))
              (pair_core_successor_bases_append2446
                (checked_bases_095)
                (checked_bases_096))))
          (pair_core_successor_bases_append2446
            (pair_core_successor_bases_append2446
              (pair_core_successor_bases_append2446
                (checked_bases_097)
                (checked_bases_098))
              (pair_core_successor_bases_append2446
                (checked_bases_099)
                (checked_bases_100)))
            (pair_core_successor_bases_append2446
              (pair_core_successor_bases_append2446
                (checked_bases_101)
                (checked_bases_102))
              (pair_core_successor_bases_append2446
                (checked_bases_103)
                (checked_bases_104))))))
      (pair_core_successor_bases_append2446
        (pair_core_successor_bases_append2446
          (pair_core_successor_bases_append2446
            (pair_core_successor_bases_append2446
              (pair_core_successor_bases_append2446
                (checked_bases_105)
                (checked_bases_106))
              (pair_core_successor_bases_append2446
                (checked_bases_107)
                (checked_bases_108)))
            (pair_core_successor_bases_append2446
              (pair_core_successor_bases_append2446
                (checked_bases_109)
                (checked_bases_110))
              (pair_core_successor_bases_append2446
                (checked_bases_111)
                (checked_bases_112))))
          (pair_core_successor_bases_append2446
            (pair_core_successor_bases_append2446
              (pair_core_successor_bases_append2446
                (checked_bases_113)
                (checked_bases_114))
              (pair_core_successor_bases_append2446
                (checked_bases_115)
                (checked_bases_116)))
            (pair_core_successor_bases_append2446
              (pair_core_successor_bases_append2446
                (checked_bases_117)
                (checked_bases_118))
              (pair_core_successor_bases_append2446
                (checked_bases_119)
                (checked_bases_120)))))
        (pair_core_successor_bases_append2446
          (pair_core_successor_bases_append2446
            (pair_core_successor_bases_append2446
              (pair_core_successor_bases_append2446
                (checked_bases_121)
                (checked_bases_122))
              (pair_core_successor_bases_append2446
                (checked_bases_123)
                (checked_bases_124)))
            (pair_core_successor_bases_append2446
              (pair_core_successor_bases_append2446
                (checked_bases_125)
                (checked_bases_126))
              (pair_core_successor_bases_append2446
                (checked_bases_127)
                (checked_bases_128))))
          (pair_core_successor_bases_append2446
            (pair_core_successor_bases_append2446
              (pair_core_successor_bases_append2446
                (checked_bases_129)
                (checked_bases_130))
              (pair_core_successor_bases_append2446
                (checked_bases_131)
                (checked_bases_132)))
            (pair_core_successor_bases_append2446
              (pair_core_successor_bases_append2446
                (checked_bases_133)
                (checked_bases_134))
              (pair_core_successor_bases_append2446
                (checked_bases_135)
                (checked_bases_136)))))))

private def checkedMixedBases : List ℕ :=
  (((((checkedBases137) ++
            ((checkedBases138) ++
              (checkedBases139))) ++
          (((checkedBases140) ++
              (checkedBases141)) ++
            ((checkedBases142) ++
              (checkedBases143)))) ++
        (((checkedBases144) ++
            ((checkedBases145) ++
              (checkedBases146))) ++
          (((checkedBases147) ++
              (checkedBases148)) ++
            ((checkedBases149) ++
              (checkedBases150))))) ++
      ((((checkedBases151) ++
            ((checkedBases152) ++
              (checkedBases153))) ++
          (((checkedBases154) ++
              (checkedBases155)) ++
            ((checkedBases156) ++
              (checkedBases157)))) ++
        ((((checkedBases158) ++
              (checkedBases159)) ++
            ((checkedBases160) ++
              (checkedBases161))) ++
          (((checkedBases162) ++
              (checkedBases163)) ++
            ((checkedBases164) ++
              (checkedBases165)))))) ++
    (((((checkedBases166) ++
            ((checkedBases167) ++
              (checkedBases168))) ++
          (((checkedBases169) ++
              (checkedBases170)) ++
            ((checkedBases171) ++
              (checkedBases172)))) ++
        ((((checkedBases173) ++
              (checkedBases174)) ++
            ((checkedBases175) ++
              (checkedBases176))) ++
          (((checkedBases177) ++
              (checkedBases178)) ++
            ((checkedBases179) ++
              (checkedBases180))))) ++
      ((((checkedBases181) ++
            ((checkedBases182) ++
              (checkedBases183))) ++
          (((checkedBases184) ++
              (checkedBases185)) ++
            ((checkedBases186) ++
              (checkedBases187)))) ++
        ((((checkedBases188) ++
              (checkedBases189)) ++
            ((checkedBases190) ++
              (checkedBases191))) ++
          (((checkedBases192) ++
              (checkedBases193)) ++
            ((checkedBases194) ++
              (checkedBases195))))))

private theorem checked_mixed_eq : pairCoreMixedBases2446 = checkedMixedBases :=
  eq_of_beq (by decide +kernel)

private theorem checked_mixed_covered : PairCoreSuccessorBasesCovered2446 checkedMixedBases :=
  pair_core_successor_bases_append2446
    (pair_core_successor_bases_append2446
      (pair_core_successor_bases_append2446
        (pair_core_successor_bases_append2446
          (pair_core_successor_bases_append2446
            (checked_bases_137)
            (pair_core_successor_bases_append2446
              (checked_bases_138)
              (checked_bases_139)))
          (pair_core_successor_bases_append2446
            (pair_core_successor_bases_append2446
              (checked_bases_140)
              (checked_bases_141))
            (pair_core_successor_bases_append2446
              (checked_bases_142)
              (checked_bases_143))))
        (pair_core_successor_bases_append2446
          (pair_core_successor_bases_append2446
            (checked_bases_144)
            (pair_core_successor_bases_append2446
              (checked_bases_145)
              (checked_bases_146)))
          (pair_core_successor_bases_append2446
            (pair_core_successor_bases_append2446
              (checked_bases_147)
              (checked_bases_148))
            (pair_core_successor_bases_append2446
              (checked_bases_149)
              (checked_bases_150)))))
      (pair_core_successor_bases_append2446
        (pair_core_successor_bases_append2446
          (pair_core_successor_bases_append2446
            (checked_bases_151)
            (pair_core_successor_bases_append2446
              (checked_bases_152)
              (checked_bases_153)))
          (pair_core_successor_bases_append2446
            (pair_core_successor_bases_append2446
              (checked_bases_154)
              (checked_bases_155))
            (pair_core_successor_bases_append2446
              (checked_bases_156)
              (checked_bases_157))))
        (pair_core_successor_bases_append2446
          (pair_core_successor_bases_append2446
            (pair_core_successor_bases_append2446
              (checked_bases_158)
              (checked_bases_159))
            (pair_core_successor_bases_append2446
              (checked_bases_160)
              (checked_bases_161)))
          (pair_core_successor_bases_append2446
            (pair_core_successor_bases_append2446
              (checked_bases_162)
              (checked_bases_163))
            (pair_core_successor_bases_append2446
              (checked_bases_164)
              (checked_bases_165))))))
    (pair_core_successor_bases_append2446
      (pair_core_successor_bases_append2446
        (pair_core_successor_bases_append2446
          (pair_core_successor_bases_append2446
            (checked_bases_166)
            (pair_core_successor_bases_append2446
              (checked_bases_167)
              (checked_bases_168)))
          (pair_core_successor_bases_append2446
            (pair_core_successor_bases_append2446
              (checked_bases_169)
              (checked_bases_170))
            (pair_core_successor_bases_append2446
              (checked_bases_171)
              (checked_bases_172))))
        (pair_core_successor_bases_append2446
          (pair_core_successor_bases_append2446
            (pair_core_successor_bases_append2446
              (checked_bases_173)
              (checked_bases_174))
            (pair_core_successor_bases_append2446
              (checked_bases_175)
              (checked_bases_176)))
          (pair_core_successor_bases_append2446
            (pair_core_successor_bases_append2446
              (checked_bases_177)
              (checked_bases_178))
            (pair_core_successor_bases_append2446
              (checked_bases_179)
              (checked_bases_180)))))
      (pair_core_successor_bases_append2446
        (pair_core_successor_bases_append2446
          (pair_core_successor_bases_append2446
            (checked_bases_181)
            (pair_core_successor_bases_append2446
              (checked_bases_182)
              (checked_bases_183)))
          (pair_core_successor_bases_append2446
            (pair_core_successor_bases_append2446
              (checked_bases_184)
              (checked_bases_185))
            (pair_core_successor_bases_append2446
              (checked_bases_186)
              (checked_bases_187))))
        (pair_core_successor_bases_append2446
          (pair_core_successor_bases_append2446
            (pair_core_successor_bases_append2446
              (checked_bases_188)
              (checked_bases_189))
            (pair_core_successor_bases_append2446
              (checked_bases_190)
              (checked_bases_191)))
          (pair_core_successor_bases_append2446
            (pair_core_successor_bases_append2446
              (checked_bases_192)
              (checked_bases_193))
            (pair_core_successor_bases_append2446
              (checked_bases_194)
              (checked_bases_195))))))


private def checkedBases : List ℕ := checkedCoreBases ++ (checkedExteriorBases ++ checkedMixedBases)

private theorem checked_bases_eq : pairCoreTerminalBases2446 = checkedBases := by
  rw [pairCoreTerminalBases2446, checkedBases, checked_core_eq, checked_exterior_eq, checked_mixed_eq]
  exact List.append_assoc checkedCoreBases checkedExteriorBases checkedMixedBases

private theorem checked_bases_covered : PairCoreSuccessorBasesCovered2446 checkedBases :=
  pair_core_successor_bases_append2446 checked_core_covered
    (pair_core_successor_bases_append2446 checked_exterior_covered checked_mixed_covered)

/-- Every prime successor in the new interval is present in the extended catalogue. -/
theorem pair_core_successor_covered2446 {A a j p : ℕ}
    (hA : A ∈ pairCoreTerminalBases2446) (ha : 1 ≤ a) (hp : p.Prime)
    (hLower : fourCoreExteriorLimit2446 < p) (hMod : p % 3 = 1)
    (hLimit : p ≤ pairCoreExteriorLimit2446)
    (hEq : p + 1 = 2 ^ a * 11 ^ j * A) : p ∈ pairCoreExteriorPrimes2446 :=
  checked_bases_covered (checked_bases_eq ▸ hA) ha hp hLower hMod hLimit hEq

#print axioms pair_core_successor_covered2446

end OMA.Erdos1052Z11PairCoreSuccessorChecks2446
