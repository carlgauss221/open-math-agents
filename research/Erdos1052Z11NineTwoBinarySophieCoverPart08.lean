import Erdos1052Z11NearBinarySmallDivisorDataPart08
import Erdos1052Z11NineTwoBinarySophieCover

namespace OMA.Erdos1052Z11NineTwoBinarySophieCover

open OMA.Erdos1052Z11NearExactTenSeedCore (CoreTree)
open OMA.Erdos1052Z11NearBinarySmallDivisorData

set_option Elab.async false
set_option maxRecDepth 45000
set_option maxHeartbeats 30000000

private def direct : CoreTree :=
  .branch 512 71341
    (.branch 256 69119
      (.branch 128 67931
        (.branch 64 67421
          (.branch 32 67153
            (.branch 16 67033
              (.leaf [66919, 66931, 66943, 66949, 66959, 66973, 66977, 67003])
              (.leaf [67033, 67057, 67061, 67073, 67079, 67103, 67129, 67139]))
            (.branch 16 67261
              (.leaf [67153, 67169, 67189, 67211, 67213, 67219, 67231, 67247])
              (.leaf [67261, 67271, 67289, 67307, 67349, 67399, 67409, 67411])))
          (.branch 32 67679
            (.branch 16 67531
              (.leaf [67421, 67427, 67429, 67447, 67453, 67477, 67493, 67499])
              (.leaf [67531, 67537, 67547, 67567, 67589, 67601, 67631, 67651]))
            (.branch 16 67829
              (.leaf [67679, 67699, 67709, 67759, 67763, 67777, 67801, 67819])
              (.leaf [67829, 67843, 67853, 67867, 67883, 67891, 67901, 67927]))))
        (.branch 64 68581
          (.branch 32 68281
            (.branch 16 68041
              (.leaf [67931, 67939, 67943, 67957, 67967, 67979, 67993, 68023])
              (.leaf [68041, 68087, 68099, 68113, 68161, 68219, 68239, 68279]))
            (.branch 16 68447
              (.leaf [68281, 68311, 68329, 68351, 68371, 68389, 68437, 68443])
              (.leaf [68447, 68449, 68473, 68477, 68489, 68491, 68521, 68543])))
          (.branch 32 68821
            (.branch 16 68737
              (.leaf [68581, 68597, 68611, 68639, 68669, 68699, 68713, 68729])
              (.leaf [68737, 68743, 68749, 68767, 68771, 68791, 68813, 68819]))
            (.branch 16 68917
              (.leaf [68821, 68863, 68879, 68881, 68891, 68897, 68899, 68903])
              (.leaf [68917, 68927, 68947, 69011, 69029, 69067, 69073, 69109])))))
      (.branch 128 70289
        (.branch 64 69677
          (.branch 32 69371
            (.branch 16 69233
              (.leaf [69119, 69143, 69149, 69163, 69191, 69197, 69203, 69221])
              (.leaf [69233, 69239, 69247, 69257, 69263, 69313, 69337, 69341]))
            (.branch 16 69463
              (.leaf [69371, 69379, 69401, 69403, 69427, 69431, 69439, 69457])
              (.leaf [69463, 69467, 69491, 69493, 69499, 69539, 69557, 69653])))
          (.branch 32 70039
            (.branch 16 69847
              (.leaf [69677, 69691, 69761, 69779, 69821, 69827, 69829, 69833])
              (.leaf [69847, 69857, 69877, 69899, 69941, 69959, 70003, 70009]))
            (.branch 16 70177
              (.leaf [70039, 70061, 70079, 70099, 70117, 70121, 70139, 70157])
              (.leaf [70177, 70181, 70199, 70201, 70207, 70229, 70237, 70249]))))
        (.branch 64 70877
          (.branch 32 70573
            (.branch 16 70429
              (.leaf [70289, 70297, 70309, 70321, 70373, 70379, 70381, 70423])
              (.leaf [70429, 70457, 70459, 70481, 70487, 70489, 70529, 70571]))
            (.branch 16 70709
              (.leaf [70573, 70583, 70589, 70619, 70621, 70657, 70663, 70667])
              (.leaf [70709, 70717, 70729, 70769, 70783, 70823, 70849, 70853])))
          (.branch 32 71143
            (.branch 16 71023
              (.leaf [70877, 70879, 70901, 70957, 70969, 70979, 70997, 71011])
              (.leaf [71023, 71039, 71059, 71069, 71081, 71089, 71119, 71129]))
            (.branch 16 71257
              (.leaf [71143, 71161, 71167, 71171, 71191, 71209, 71233, 71249])
              (.leaf [71257, 71261, 71293, 71317, 71327, 71329, 71333, 71339]))))))
    (.branch 256 73453
      (.branch 128 72229
        (.branch 64 71807
          (.branch 32 71527
            (.branch 16 71419
              (.leaf [71341, 71347, 71353, 71359, 71363, 71387, 71389, 71413])
              (.leaf [71419, 71437, 71443, 71453, 71471, 71473, 71483, 71503]))
            (.branch 16 71671
              (.leaf [71527, 71537, 71551, 71563, 71569, 71597, 71633, 71647])
              (.leaf [71671, 71699, 71707, 71711, 71713, 71741, 71761, 71789])))
          (.branch 32 71999
            (.branch 16 71887
              (.leaf [71807, 71809, 71821, 71843, 71861, 71867, 71879, 71881])
              (.leaf [71887, 71899, 71909, 71917, 71933, 71947, 71983, 71993]))
            (.branch 16 72103
              (.leaf [71999, 72019, 72043, 72047, 72053, 72073, 72077, 72091])
              (.leaf [72103, 72139, 72167, 72169, 72173, 72211, 72221, 72227]))))
        (.branch 64 72817
          (.branch 32 72547
            (.branch 16 72367
              (.leaf [72229, 72251, 72253, 72269, 72277, 72313, 72337, 72341])
              (.leaf [72367, 72379, 72421, 72461, 72467, 72469, 72481, 72493]))
            (.branch 16 72673
              (.leaf [72547, 72577, 72613, 72617, 72643, 72647, 72649, 72661])
              (.leaf [72673, 72689, 72701, 72719, 72727, 72733, 72739, 72763])))
          (.branch 32 73061
            (.branch 16 72953
              (.leaf [72817, 72823, 72859, 72883, 72911, 72923, 72937, 72949])
              (.leaf [72953, 72959, 72973, 72977, 73009, 73019, 73037, 73039]))
            (.branch 16 73303
              (.leaf [73061, 73121, 73141, 73189, 73237, 73243, 73259, 73291])
              (.leaf [73303, 73309, 73331, 73351, 73363, 73387, 73417, 73433])))))
      (.branch 128 74551
        (.branch 64 74047
          (.branch 32 73721
            (.branch 16 73613
              (.leaf [73453, 73459, 73523, 73547, 73561, 73571, 73589, 73609])
              (.leaf [73613, 73637, 73651, 73673, 73679, 73693, 73699, 73709]))
            (.branch 16 73859
              (.leaf [73721, 73727, 73751, 73757, 73783, 73819, 73847, 73849])
              (.leaf [73859, 73877, 73907, 73939, 73943, 73973, 74021, 74027])))
          (.branch 32 74353
            (.branch 16 74197
              (.leaf [74047, 74051, 74101, 74143, 74149, 74159, 74167, 74189])
              (.leaf [74197, 74203, 74209, 74219, 74279, 74293, 74297, 74323]))
            (.branch 16 74419
              (.leaf [74353, 74357, 74363, 74377, 74381, 74383, 74411, 74413])
              (.leaf [74419, 74449, 74471, 74489, 74509, 74521, 74527, 74531]))))
        (.branch 64 75169
          (.branch 32 74831
            (.branch 16 74707
              (.leaf [74551, 74561, 74567, 74587, 74609, 74611, 74687, 74699])
              (.leaf [74707, 74713, 74729, 74759, 74761, 74771, 74779, 74827]))
            (.branch 16 74941
              (.leaf [74831, 74857, 74869, 74887, 74903, 74923, 74929, 74933])
              (.leaf [74941, 75013, 75017, 75029, 75037, 75079, 75083, 75109])))
          (.branch 32 75403
            (.branch 16 75323
              (.leaf [75169, 75193, 75217, 75223, 75227, 75253, 75269, 75307])
              (.leaf [75323, 75329, 75337, 75353, 75377, 75389, 75391, 75401]))
            (.branch 16 75527
              (.leaf [75403, 75407, 75431, 75437, 75479, 75503, 75511, 75521])
              (.leaf [75527, 75539, 75553, 75571, 75583, 75617, 75619, 75659]))))))

private def sophie : CoreTree :=
  .branch 131 70793
    (.branch 65 68777
      (.branch 32 67619
        (.branch 16 67339
          (.leaf [66923, 66947, 67043, 67049, 67121, 67187, 67217, 67273])
          (.leaf [67339, 67369, 67433, 67481, 67489, 67523, 67577, 67579]))
        (.branch 16 68227
          (.leaf [67619, 67723, 67961, 67987, 68059, 68147, 68171, 68209])
          (.leaf [68227, 68483, 68507, 68531, 68539, 68633, 68659, 68683])))
      (.branch 33 69859
        (.branch 16 69481
          (.leaf [68777, 68963, 68993, 69001, 69019, 69193, 69259, 69473])
          (.leaf [69481, 69497, 69593, 69697, 69737, 69739, 69763, 69809]))
        (.branch 17 70163
          (.leaf [69859, 69929, 69931, 70001, 70019, 70051, 70067, 70123])
          (.branch 9 70451
            (.leaf [70163, 70241, 70313, 70393])
            (.leaf [70451, 70507, 70537, 70627, 70753])))))
    (.branch 66 73553
      (.branch 33 71987
        (.branch 16 71147
          (.leaf [70793, 70841, 70843, 70867, 70891, 70913, 70921, 70937])
          (.leaf [71147, 71153, 71411, 71593, 71777, 71849, 71963, 71971]))
        (.branch 17 72907
          (.leaf [71987, 72089, 72161, 72307, 72353, 72497, 72707, 72889])
          (.branch 9 73361
            (.leaf [72907, 72931, 73043, 73091])
            (.leaf [73361, 73369, 73379, 73483, 73529]))))
      (.branch 33 74507
        (.branch 16 74017
          (.leaf [73553, 73643, 73681, 73771, 73867, 73883, 73897, 73961])
          (.leaf [74017, 74099, 74131, 74161, 74177, 74201, 74257, 74441]))
        (.branch 17 75041
          (.leaf [74507, 74731, 74747, 74843, 74873, 74891, 74897, 75011])
          (.branch 9 75289
            (.leaf [75041, 75161, 75209, 75211])
            (.leaf [75289, 75347, 75577, 75611, 75641])))))

private def witnessRows0 : List (ℕ × Bool × ℕ) :=
  [(66923, true, 7), (66947, false, 5), (67043, true, 7), (67049, true, 5),
   (67121, false, 97), (67187, false, 5), (67217, false, 97), (67273, true, 67),
   (67339, false, 67), (67369, true, 5), (67433, true, 59), (67481, true, 199),
   (67489, true, 5), (67523, true, 7), (67577, true, 59), (67579, true, 73),
   (67619, true, 7), (67723, false, 59), (67961, false, 241), (67987, false, 5),
   (68059, false, 71), (68147, false, 5), (68171, true, 7), (68209, true, 5)]
private theorem witnessRows0_checked : witnessRows0.all sophieWitnessCheck = true := by
  decide +kernel

private def witnessRows1 : List (ℕ × Bool × ℕ) :=
  [(68227, false, 5), (68483, true, 7), (68507, false, 5), (68531, true, 7),
   (68539, false, 37), (68633, true, 157), (68659, false, 67), (68683, false, 37),
   (68777, true, 23), (68963, true, 7), (68993, false, 769), (69001, false, 433),
   (69019, true, 73), (69193, true, 5879), (69259, false, 37), (69473, false, 193),
   (69481, true, 23), (69497, false, 241), (69593, false, 241), (69697, true, 443),
   (69737, false, 241), (69739, false, 71), (69763, false, 37), (69809, true, 5)]
private theorem witnessRows1_checked : witnessRows1.all sophieWitnessCheck = true := by
  decide +kernel

private def witnessRows2 : List (ℕ × Bool × ℕ) :=
  [(69859, true, 262657), (69929, true, 5), (69931, true, 2593), (70001, false, 97),
   (70019, true, 7), (70051, false, 37), (70067, false, 5), (70123, false, 37),
   (70163, true, 7), (70241, false, 193), (70313, false, 241), (70393, false, 433),
   (70451, true, 7), (70507, false, 5), (70537, true, 23), (70627, false, 5),
   (70753, false, 1153), (70793, false, 241), (70841, false, 241), (70843, false, 37),
   (70867, false, 5), (70891, true, 73), (70913, true, 59), (70921, true, 157)]
private theorem witnessRows2_checked : witnessRows2.all sophieWitnessCheck = true := by
  decide +kernel

private def witnessRows3 : List (ℕ × Bool × ℕ) :=
  [(70937, false, 241), (71147, false, 5), (71153, true, 23), (71411, true, 7),
   (71593, true, 23), (71777, true, 23), (71849, true, 5), (71963, true, 7),
   (71971, true, 73), (71987, false, 5), (72089, true, 5), (72161, false, 193),
   (72307, false, 5), (72353, false, 193), (72497, false, 97), (72707, false, 5),
   (72889, true, 5), (72907, false, 5), (72931, false, 37), (73043, true, 7),
   (73091, true, 7), (73361, true, 23), (73369, true, 5), (73379, true, 7)]
private theorem witnessRows3_checked : witnessRows3.all sophieWitnessCheck = true := by
  decide +kernel

private def witnessRows4 : List (ℕ × Bool × ℕ) :=
  [(73483, true, 73), (73529, true, 5), (73553, false, 97), (73643, true, 7),
   (73681, false, 577), (73771, true, 73), (73867, false, 5), (73883, true, 7),
   (73897, false, 433), (73961, false, 241), (74017, true, 1563017), (74099, true, 7),
   (74131, false, 59), (74161, true, 59), (74177, false, 7297), (74201, false, 241),
   (74257, false, 577), (74441, true, 103), (74507, false, 5), (74731, false, 37),
   (74747, false, 5), (74843, true, 7), (74873, true, 157), (74891, true, 7)]
private theorem witnessRows4_checked : witnessRows4.all sophieWitnessCheck = true := by
  decide +kernel

private def witnessRows5 : List (ℕ × Bool × ℕ) :=
  [(74897, false, 97), (75011, true, 7), (75041, false, 193), (75161, false, 241),
   (75209, true, 5), (75211, true, 73), (75289, true, 5), (75347, false, 5),
   (75577, false, 433), (75611, true, 7), (75641, true, 23)]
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

private theorem direct_matches : direct.toList = divisorRowsPart08.indices :=
  beq_iff_eq.mp (by decide +kernel : (direct.toList == divisorRowsPart08.indices) = true)

private theorem sophie_matches : sophie.toList = witnesses.map Prod.fst :=
  beq_iff_eq.mp (by decide +kernel : (sophie.toList == witnesses.map Prod.fst) = true)

private theorem cover0 : sophieWindowCover 66919 1000 direct sophie = true := by
  decide +kernel

private theorem cover1 : sophieWindowCover 67919 1000 direct sophie = true := by
  decide +kernel

private theorem cover2 : sophieWindowCover 68919 1000 direct sophie = true := by
  decide +kernel

private theorem cover3 : sophieWindowCover 69919 1000 direct sophie = true := by
  decide +kernel

private theorem cover4 : sophieWindowCover 70919 1000 direct sophie = true := by
  decide +kernel

private theorem cover5 : sophieWindowCover 71919 1000 direct sophie = true := by
  decide +kernel

private theorem cover6 : sophieWindowCover 72919 1000 direct sophie = true := by
  decide +kernel

private theorem cover7 : sophieWindowCover 73919 1000 direct sophie = true := by
  decide +kernel

private theorem cover8 : sophieWindowCover 74919 760 direct sophie = true := by
  decide +kernel

private theorem coverThrough1 :
    sophieWindowCover 66919 2000 direct sophie = true :=
  sophie_window_cover_join (middle := 67919) (left := 1000) (right := 1000)
    rfl rfl cover0 cover1

private theorem coverThrough2 :
    sophieWindowCover 66919 3000 direct sophie = true :=
  sophie_window_cover_join (middle := 68919) (left := 2000) (right := 1000)
    rfl rfl coverThrough1 cover2

private theorem coverThrough3 :
    sophieWindowCover 66919 4000 direct sophie = true :=
  sophie_window_cover_join (middle := 69919) (left := 3000) (right := 1000)
    rfl rfl coverThrough2 cover3

private theorem coverThrough4 :
    sophieWindowCover 66919 5000 direct sophie = true :=
  sophie_window_cover_join (middle := 70919) (left := 4000) (right := 1000)
    rfl rfl coverThrough3 cover4

private theorem coverThrough5 :
    sophieWindowCover 66919 6000 direct sophie = true :=
  sophie_window_cover_join (middle := 71919) (left := 5000) (right := 1000)
    rfl rfl coverThrough4 cover5

private theorem coverThrough6 :
    sophieWindowCover 66919 7000 direct sophie = true :=
  sophie_window_cover_join (middle := 72919) (left := 6000) (right := 1000)
    rfl rfl coverThrough5 cover6

private theorem coverThrough7 :
    sophieWindowCover 66919 8000 direct sophie = true :=
  sophie_window_cover_join (middle := 73919) (left := 7000) (right := 1000)
    rfl rfl coverThrough6 cover7

private theorem coverThrough8 :
    sophieWindowCover 66919 8760 direct sophie = true :=
  sophie_window_cover_join (middle := 74919) (left := 8000) (right := 760)
    rfl rfl coverThrough7 cover8

theorem sophie_index_case_part08 {s : ℕ} (hMax : s ≤ 106835)
    (hLo : 66919 ≤ s) (hHi : s < 75679) (hPrime : s.Prime)
    (hMod : s % 8 = 1 ∨ s % 8 = 3) : SophieIndexCase s :=
  sophie_index_case_of_cover (rows := divisorRowsPart08) direct_matches sophie_matches
    witnesses_checked coverThrough8 hMax hLo hHi hPrime hMod

#print axioms sophie_index_case_part08

end OMA.Erdos1052Z11NineTwoBinarySophieCover
