import Erdos1052Z11NearBinarySmallDivisorDataPart02
import Erdos1052Z11NineTwoBinarySophieCover

namespace OMA.Erdos1052Z11NineTwoBinarySophieCover

open OMA.Erdos1052Z11NearExactTenSeedCore (CoreTree)
open OMA.Erdos1052Z11NearBinarySmallDivisorData

set_option Elab.async false
set_option maxRecDepth 45000
set_option maxHeartbeats 30000000

private def direct : CoreTree :=
  .branch 512 19813
    (.branch 256 18013
      (.branch 128 17137
        (.branch 64 16657
          (.branch 32 16427
            (.branch 16 16301
              (.leaf [16141, 16183, 16187, 16189, 16217, 16223, 16229, 16249])
              (.leaf [16301, 16333, 16339, 16349, 16361, 16381, 16411, 16421]))
            (.branch 16 16529
              (.leaf [16427, 16433, 16447, 16453, 16477, 16481, 16487, 16519])
              (.leaf [16529, 16553, 16561, 16573, 16603, 16607, 16633, 16651])))
          (.branch 32 16901
            (.branch 16 16763
              (.leaf [16657, 16661, 16673, 16691, 16699, 16703, 16729, 16741])
              (.leaf [16763, 16811, 16823, 16831, 16843, 16879, 16883, 16889]))
            (.branch 16 17027
              (.leaf [16901, 16927, 16931, 16937, 16943, 16963, 16993, 17021])
              (.leaf [17027, 17033, 17047, 17053, 17077, 17099, 17117, 17123]))))
        (.branch 64 17497
          (.branch 32 17333
            (.branch 16 17239
              (.leaf [17137, 17167, 17183, 17191, 17203, 17207, 17209, 17231])
              (.leaf [17239, 17257, 17291, 17293, 17299, 17317, 17321, 17327]))
            (.branch 16 17419
              (.leaf [17333, 17351, 17359, 17383, 17387, 17389, 17393, 17401])
              (.leaf [17419, 17431, 17443, 17449, 17467, 17471, 17477, 17491])))
          (.branch 32 17789
            (.branch 16 17627
              (.leaf [17497, 17509, 17539, 17569, 17573, 17579, 17581, 17599])
              (.leaf [17627, 17657, 17669, 17713, 17729, 17737, 17749, 17783]))
            (.branch 16 17891
              (.leaf [17789, 17791, 17807, 17837, 17839, 17851, 17863, 17881])
              (.leaf [17891, 17923, 17929, 17957, 17959, 17971, 17977, 17987])))))
      (.branch 128 18917
        (.branch 64 18401
          (.branch 32 18229
            (.branch 16 18131
              (.leaf [18013, 18041, 18043, 18059, 18077, 18089, 18121, 18127])
              (.leaf [18131, 18133, 18149, 18181, 18191, 18199, 18217, 18223]))
            (.branch 16 18301
              (.leaf [18229, 18233, 18251, 18253, 18257, 18269, 18287, 18289])
              (.leaf [18301, 18307, 18311, 18329, 18341, 18353, 18379, 18397])))
          (.branch 32 18617
            (.branch 16 18503
              (.leaf [18401, 18413, 18427, 18439, 18443, 18461, 18481, 18493])
              (.leaf [18503, 18517, 18523, 18541, 18553, 18583, 18587, 18593]))
            (.branch 16 18743
              (.leaf [18617, 18637, 18671, 18679, 18701, 18713, 18719, 18731])
              (.leaf [18743, 18749, 18757, 18787, 18803, 18859, 18911, 18913]))))
        (.branch 64 19417
          (.branch 32 19207
            (.branch 16 19037
              (.leaf [18917, 18919, 18947, 18973, 18979, 19001, 19013, 19031])
              (.leaf [19037, 19051, 19079, 19081, 19157, 19163, 19181, 19183]))
            (.branch 16 19273
              (.leaf [19207, 19211, 19213, 19219, 19231, 19237, 19249, 19267])
              (.leaf [19273, 19289, 19301, 19309, 19319, 19333, 19379, 19387])))
          (.branch 32 19553
            (.branch 16 19471
              (.leaf [19417, 19427, 19429, 19433, 19441, 19447, 19463, 19469])
              (.leaf [19471, 19477, 19483, 19489, 19501, 19531, 19541, 19543]))
            (.branch 16 19699
              (.leaf [19553, 19559, 19597, 19603, 19609, 19661, 19681, 19697])
              (.leaf [19699, 19717, 19727, 19739, 19751, 19759, 19777, 19801]))))))
    (.branch 256 21863
      (.branch 128 20899
        (.branch 64 20269
          (.branch 32 20029
            (.branch 16 19949
              (.leaf [19813, 19841, 19843, 19853, 19867, 19889, 19913, 19937])
              (.leaf [19949, 19963, 19973, 19979, 19991, 19993, 19997, 20011]))
            (.branch 16 20177
              (.leaf [20029, 20047, 20063, 20107, 20129, 20143, 20147, 20161])
              (.leaf [20177, 20183, 20201, 20219, 20231, 20233, 20249, 20261])))
          (.branch 32 20543
            (.branch 16 20411
              (.leaf [20269, 20297, 20323, 20347, 20359, 20369, 20399, 20407])
              (.leaf [20411, 20441, 20443, 20479, 20483, 20507, 20509, 20533]))
            (.branch 16 20731
              (.leaf [20543, 20549, 20593, 20599, 20627, 20641, 20681, 20717])
              (.leaf [20731, 20749, 20771, 20773, 20789, 20807, 20879, 20897]))))
        (.branch 64 21383
          (.branch 32 21101
            (.branch 16 20983
              (.leaf [20899, 20903, 20921, 20929, 20939, 20947, 20959, 20981])
              (.leaf [20983, 21001, 21011, 21013, 21017, 21031, 21059, 21089]))
            (.branch 16 21269
              (.leaf [21101, 21107, 21121, 21139, 21157, 21163, 21211, 21221])
              (.leaf [21269, 21277, 21283, 21313, 21317, 21341, 21377, 21379])))
          (.branch 32 21587
            (.branch 16 21503
              (.leaf [21383, 21391, 21401, 21419, 21433, 21467, 21487, 21491])
              (.leaf [21503, 21517, 21521, 21523, 21529, 21557, 21559, 21569]))
            (.branch 16 21701
              (.leaf [21587, 21589, 21599, 21611, 21613, 21649, 21661, 21673])
              (.leaf [21701, 21737, 21787, 21803, 21821, 21839, 21851, 21859])))))
      (.branch 128 23027
        (.branch 64 22541
          (.branch 32 22157
            (.branch 16 22039
              (.leaf [21863, 21871, 21893, 21929, 21943, 21961, 22027, 22031])
              (.leaf [22039, 22063, 22067, 22091, 22111, 22123, 22129, 22147]))
            (.branch 16 22303
              (.leaf [22157, 22189, 22193, 22229, 22259, 22271, 22277, 22279])
              (.leaf [22303, 22307, 22369, 22381, 22409, 22447, 22453, 22501])))
          (.branch 32 22769
            (.branch 16 22651
              (.leaf [22541, 22543, 22549, 22571, 22613, 22619, 22621, 22639])
              (.leaf [22651, 22669, 22679, 22697, 22717, 22721, 22741, 22751]))
            (.branch 16 22877
              (.leaf [22769, 22777, 22787, 22807, 22817, 22859, 22861, 22871])
              (.leaf [22877, 22921, 22937, 22963, 22993, 23003, 23011, 23021]))))
        (.branch 64 23557
          (.branch 32 23269
            (.branch 16 23131
              (.leaf [23027, 23029, 23039, 23041, 23057, 23059, 23063, 23071])
              (.leaf [23131, 23159, 23167, 23173, 23189, 23197, 23201, 23251]))
            (.branch 16 23417
              (.leaf [23269, 23293, 23327, 23333, 23339, 23357, 23371, 23399])
              (.leaf [23417, 23431, 23447, 23459, 23473, 23497, 23537, 23549])))
          (.branch 32 23743
            (.branch 16 23663
              (.leaf [23557, 23563, 23581, 23593, 23599, 23609, 23627, 23629])
              (.leaf [23663, 23669, 23671, 23677, 23687, 23689, 23719, 23741]))
            (.branch 16 23827
              (.leaf [23743, 23761, 23767, 23773, 23789, 23801, 23813, 23819])
              (.leaf [23827, 23831, 23833, 23857, 23869, 23873, 23887, 23899]))))))

private def sophie : CoreTree :=
  .branch 139 20563
    (.branch 69 18169
      (.branch 34 17107
        (.branch 17 16619
          (.leaf [16193, 16267, 16273, 16363, 16369, 16417, 16451, 16547])
          (.branch 9 16921
            (.leaf [16619, 16649, 16747, 16787])
            (.leaf [16921, 16979, 16987, 17011, 17041])))
        (.branch 17 17683
          (.leaf [17107, 17377, 17417, 17483, 17489, 17609, 17659, 17681])
          (.branch 9 17827
            (.leaf [17683, 17707, 17747, 17761])
            (.leaf [17827, 17921, 17939, 18049, 18097]))))
      (.branch 35 19403
        (.branch 17 18539
          (.leaf [18169, 18211, 18313, 18371, 18433, 18451, 18457, 18521])
          (.branch 9 19009
            (.leaf [18539, 18691, 18793, 18899])
            (.leaf [19009, 19073, 19121, 19139, 19259])))
        (.branch 18 19891
          (.branch 9 19577
            (.leaf [19403, 19457, 19507, 19571])
            (.leaf [19577, 19753, 19763, 19793, 19819]))
          (.branch 9 20113
            (.leaf [19891, 19961, 20051, 20089])
            (.leaf [20113, 20123, 20353, 20393, 20521])))))
    (.branch 70 22073
      (.branch 35 21323
        (.branch 17 20873
          (.leaf [20563, 20611, 20707, 20747, 20753, 20809, 20849, 20857])
          (.branch 9 21169
            (.leaf [20873, 20963, 21019, 21067])
            (.leaf [21169, 21179, 21187, 21193, 21227])))
        (.branch 18 21713
          (.branch 9 21563
            (.leaf [21323, 21347, 21481, 21499])
            (.leaf [21563, 21577, 21601, 21617, 21683]))
          (.branch 9 21881
            (.leaf [21713, 21739, 21817, 21841])
            (.leaf [21881, 21937, 21977, 22003, 22051]))))
      (.branch 35 22961
        (.branch 17 22481
          (.leaf [22073, 22153, 22171, 22273, 22283, 22291, 22433, 22441])
          (.branch 9 22691
            (.leaf [22481, 22483, 22531, 22643])
            (.leaf [22691, 22699, 22739, 22811, 22907])))
        (.branch 18 23321
          (.branch 9 23203
            (.leaf [22961, 23017, 23081, 23099])
            (.leaf [23203, 23209, 23227, 23291, 23297]))
          (.branch 9 23561
            (.leaf [23321, 23369, 23531, 23539])
            (.leaf [23561, 23603, 23633, 23747, 23753])))))

private def witnessRows0 : List (ℕ × Bool × ℕ) :=
  [(16193, true, 10242761), (16267, false, 5), (16273, true, 5333), (16363, false, 59),
   (16369, true, 5), (16417, true, 23), (16451, true, 7), (16547, false, 5),
   (16619, true, 7), (16649, true, 5), (16747, false, 5), (16787, false, 5),
   (16921, true, 839), (16979, true, 7), (16987, false, 5), (17011, false, 19163),
   (17041, true, 23), (17107, false, 5), (17377, true, 67), (17417, false, 241),
   (17483, true, 7), (17489, true, 5), (17609, true, 5), (17659, false, 71)]
private theorem witnessRows0_checked : witnessRows0.all sophieWitnessCheck = true := by
  decide +kernel

private def witnessRows1 : List (ℕ × Bool × ℕ) :=
  [(17681, false, 97), (17683, true, 73), (17707, false, 5), (17747, false, 5),
   (17761, false, 1153), (17827, false, 5), (17921, true, 23), (17939, true, 7),
   (18049, true, 5), (18097, true, 23), (18169, true, 5), (18211, false, 37),
   (18313, false, 433), (18371, true, 7), (18433, true, 67), (18451, false, 59),
   (18457, false, 433), (18521, true, 163), (18539, true, 7), (18691, true, 73),
   (18793, true, 23), (18899, true, 7), (19009, true, 5), (19073, true, 223)]
private theorem witnessRows1_checked : witnessRows1.all sophieWitnessCheck = true := by
  decide +kernel

private def witnessRows2 : List (ℕ × Bool × ℕ) :=
  [(19121, false, 97), (19139, true, 7), (19259, true, 7), (19403, true, 7),
   (19457, true, 463), (19507, false, 5), (19571, true, 7), (19577, false, 241),
   (19753, true, 67), (19763, true, 7), (19793, false, 97), (19819, false, 67),
   (19891, true, 271), (19961, true, 157), (20051, true, 7), (20089, true, 5),
   (20113, true, 23), (20123, true, 7), (20353, true, 7309), (20393, false, 241),
   (20521, true, 421), (20563, true, 73), (20611, false, 67), (20707, false, 5)]
private theorem witnessRows2_checked : witnessRows2.all sophieWitnessCheck = true := by
  decide +kernel

private def witnessRows3 : List (ℕ × Bool × ℕ) :=
  [(20747, false, 5), (20753, false, 97), (20809, true, 5), (20849, true, 5),
   (20857, false, 433), (20873, false, 241), (20963, true, 7), (21019, false, 37),
   (21067, false, 5), (21169, true, 5), (21179, true, 7), (21187, false, 5),
   (21193, false, 433), (21227, false, 5), (21323, true, 7), (21347, false, 5),
   (21481, false, 433), (21499, false, 47), (21563, true, 7), (21577, false, 433),
   (21601, true, 67), (21617, true, 23), (21683, true, 7), (21713, false, 97)]
private theorem witnessRows3_checked : witnessRows3.all sophieWitnessCheck = true := by
  decide +kernel

private def witnessRows4 : List (ℕ × Bool × ℕ) :=
  [(21739, false, 37), (21817, false, 1297), (21841, false, 577), (21881, true, 23),
   (21937, true, 157), (21977, false, 241), (22003, true, 73), (22051, false, 47),
   (22073, false, 241), (22153, false, 433), (22171, false, 37), (22273, true, 311),
   (22283, true, 7), (22291, true, 73), (22433, false, 193), (22441, false, 433),
   (22481, false, 97), (22483, false, 59), (22531, false, 37), (22643, true, 7),
   (22691, true, 7), (22699, false, 71), (22739, true, 7), (22811, true, 7)]
private theorem witnessRows4_checked : witnessRows4.all sophieWitnessCheck = true := by
  decide +kernel

private def witnessRows5 : List (ℕ × Bool × ℕ) :=
  [(22907, false, 5), (22961, false, 97), (23017, true, 23), (23081, true, 157),
   (23099, true, 7), (23203, false, 191), (23209, true, 5), (23227, false, 5),
   (23291, true, 7), (23297, false, 419329), (23321, false, 241), (23369, true, 5),
   (23531, true, 7), (23539, false, 37), (23561, false, 241), (23603, true, 7),
   (23633, true, 23), (23747, false, 5), (23753, false, 241)]
private theorem witnessRows5_checked : witnessRows5.all sophieWitnessCheck = true := by
  decide +kernel

private theorem witnessThrough1_checked :
    (witnessRows0 ++ witnessRows1).all sophieWitnessCheck = true :=
  sophie_witnesses_append (left := witnessRows0) (right := witnessRows1)
    witnessRows0_checked witnessRows1_checked

private theorem witnessThrough2_checked :
    (witnessRows0 ++ witnessRows1 ++ witnessRows2).all sophieWitnessCheck = true :=
  sophie_witnesses_append (left := witnessRows0 ++ witnessRows1) (right := witnessRows2)
    witnessThrough1_checked witnessRows2_checked

private theorem witnessThrough3_checked :
    (witnessRows0 ++ witnessRows1 ++ witnessRows2 ++ witnessRows3).all sophieWitnessCheck = true :=
  sophie_witnesses_append (left := witnessRows0 ++ witnessRows1 ++ witnessRows2) (right := witnessRows3)
    witnessThrough2_checked witnessRows3_checked

private theorem witnessThrough4_checked :
    (witnessRows0 ++ witnessRows1 ++ witnessRows2 ++ witnessRows3 ++ witnessRows4).all sophieWitnessCheck = true :=
  sophie_witnesses_append (left := witnessRows0 ++ witnessRows1 ++ witnessRows2 ++ witnessRows3) (right := witnessRows4)
    witnessThrough3_checked witnessRows4_checked

private theorem witnessThrough5_checked :
    (witnessRows0 ++ witnessRows1 ++ witnessRows2 ++ witnessRows3 ++ witnessRows4 ++ witnessRows5).all sophieWitnessCheck = true :=
  sophie_witnesses_append (left := witnessRows0 ++ witnessRows1 ++ witnessRows2 ++ witnessRows3 ++ witnessRows4) (right := witnessRows5)
    witnessThrough4_checked witnessRows5_checked

private def witnesses : List (ℕ × Bool × ℕ) :=
  witnessRows0 ++ witnessRows1 ++ witnessRows2 ++ witnessRows3 ++ witnessRows4 ++ witnessRows5

private theorem witnesses_checked : witnesses.all sophieWitnessCheck = true :=
  witnessThrough5_checked

private theorem direct_matches : direct.toList = divisorRowsPart02.indices :=
  beq_iff_eq.mp (by decide +kernel : (direct.toList == divisorRowsPart02.indices) = true)

private theorem sophie_matches : sophie.toList = witnesses.map Prod.fst :=
  beq_iff_eq.mp (by decide +kernel : (sophie.toList == witnesses.map Prod.fst) = true)

private theorem cover0 : sophieWindowCover 16141 1000 direct sophie = true := by
  decide +kernel

private theorem cover1 : sophieWindowCover 17141 1000 direct sophie = true := by
  decide +kernel

private theorem cover2 : sophieWindowCover 18141 1000 direct sophie = true := by
  decide +kernel

private theorem cover3 : sophieWindowCover 19141 1000 direct sophie = true := by
  decide +kernel

private theorem cover4 : sophieWindowCover 20141 1000 direct sophie = true := by
  decide +kernel

private theorem cover5 : sophieWindowCover 21141 1000 direct sophie = true := by
  decide +kernel

private theorem cover6 : sophieWindowCover 22141 1000 direct sophie = true := by
  decide +kernel

private theorem cover7 : sophieWindowCover 23141 768 direct sophie = true := by
  decide +kernel

private theorem coverThrough1 :
    sophieWindowCover 16141 2000 direct sophie = true :=
  sophie_window_cover_join (middle := 17141) (left := 1000) (right := 1000)
    rfl rfl cover0 cover1

private theorem coverThrough2 :
    sophieWindowCover 16141 3000 direct sophie = true :=
  sophie_window_cover_join (middle := 18141) (left := 2000) (right := 1000)
    rfl rfl coverThrough1 cover2

private theorem coverThrough3 :
    sophieWindowCover 16141 4000 direct sophie = true :=
  sophie_window_cover_join (middle := 19141) (left := 3000) (right := 1000)
    rfl rfl coverThrough2 cover3

private theorem coverThrough4 :
    sophieWindowCover 16141 5000 direct sophie = true :=
  sophie_window_cover_join (middle := 20141) (left := 4000) (right := 1000)
    rfl rfl coverThrough3 cover4

private theorem coverThrough5 :
    sophieWindowCover 16141 6000 direct sophie = true :=
  sophie_window_cover_join (middle := 21141) (left := 5000) (right := 1000)
    rfl rfl coverThrough4 cover5

private theorem coverThrough6 :
    sophieWindowCover 16141 7000 direct sophie = true :=
  sophie_window_cover_join (middle := 22141) (left := 6000) (right := 1000)
    rfl rfl coverThrough5 cover6

private theorem coverThrough7 :
    sophieWindowCover 16141 7768 direct sophie = true :=
  sophie_window_cover_join (middle := 23141) (left := 7000) (right := 768)
    rfl rfl coverThrough6 cover7

theorem sophie_index_case_part02 {s : ℕ} (hMax : s ≤ 106835)
    (hLo : 16141 ≤ s) (hHi : s < 23909) (hPrime : s.Prime)
    (hMod : s % 8 = 1 ∨ s % 8 = 3) : SophieIndexCase s :=
  sophie_index_case_of_cover (rows := divisorRowsPart02) direct_matches sophie_matches
    witnesses_checked coverThrough7 hMax hLo hHi hPrime hMod

#print axioms sophie_index_case_part02

end OMA.Erdos1052Z11NineTwoBinarySophieCover
