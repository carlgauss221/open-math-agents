import Erdos1052Z11NearBinarySmallDivisorDataPart10
import Erdos1052Z11NineTwoBinarySophieCover

namespace OMA.Erdos1052Z11NineTwoBinarySophieCover

open OMA.Erdos1052Z11NearExactTenSeedCore (CoreTree)
open OMA.Erdos1052Z11NearBinarySmallDivisorData

set_option Elab.async false
set_option maxRecDepth 45000
set_option maxHeartbeats 30000000

private def direct : CoreTree :=
  .branch 512 90373
    (.branch 256 87853
      (.branch 128 86509
        (.branch 64 85999
          (.branch 32 85621
            (.branch 16 85487
              (.leaf [85361, 85369, 85381, 85411, 85427, 85439, 85451, 85453])
              (.leaf [85487, 85513, 85523, 85549, 85577, 85597, 85601, 85607]))
            (.branch 16 85819
              (.leaf [85621, 85627, 85661, 85703, 85711, 85717, 85751, 85781])
              (.leaf [85819, 85831, 85837, 85843, 85853, 85889, 85931, 85933])))
          (.branch 32 86263
            (.branch 16 86161
              (.leaf [85999, 86027, 86029, 86069, 86077, 86113, 86131, 86137])
              (.leaf [86161, 86171, 86197, 86201, 86239, 86243, 86249, 86257]))
            (.branch 16 86353
              (.leaf [86263, 86287, 86291, 86293, 86297, 86311, 86341, 86351])
              (.leaf [86353, 86371, 86399, 86423, 86441, 86453, 86467, 86491]))))
        (.branch 64 87277
          (.branch 32 86861
            (.branch 16 86729
              (.leaf [86509, 86533, 86573, 86587, 86599, 86627, 86677, 86719])
              (.leaf [86729, 86753, 86767, 86771, 86783, 86837, 86851, 86857]))
            (.branch 16 87083
              (.leaf [86861, 86927, 86929, 86939, 87011, 87013, 87037, 87071])
              (.leaf [87083, 87119, 87121, 87133, 87149, 87181, 87221, 87223])))
          (.branch 32 87583
            (.branch 16 87427
              (.leaf [87277, 87281, 87299, 87337, 87359, 87383, 87403, 87407])
              (.leaf [87427, 87433, 87511, 87523, 87547, 87553, 87557, 87559]))
            (.branch 16 87683
              (.leaf [87583, 87613, 87623, 87629, 87631, 87643, 87671, 87679])
              (.leaf [87683, 87697, 87701, 87739, 87743, 87767, 87811, 87833])))))
      (.branch 128 89269
        (.branch 64 88651
          (.branch 32 88211
            (.branch 16 87973
              (.leaf [87853, 87869, 87877, 87911, 87931, 87943, 87959, 87961])
              (.leaf [87973, 87991, 88001, 88003, 88019, 88093, 88117, 88129]))
            (.branch 16 88397
              (.leaf [88211, 88223, 88237, 88241, 88259, 88261, 88301, 88321])
              (.leaf [88397, 88411, 88423, 88469, 88589, 88607, 88609, 88643])))
          (.branch 32 88997
            (.branch 16 88817
              (.leaf [88651, 88667, 88721, 88741, 88747, 88801, 88811, 88813])
              (.leaf [88817, 88819, 88853, 88873, 88897, 88919, 88937, 88951]))
            (.branch 16 89083
              (.leaf [88997, 89003, 89009, 89021, 89041, 89051, 89057, 89071])
              (.leaf [89083, 89087, 89113, 89137, 89189, 89203, 89209, 89261]))))
        (.branch 64 89891
          (.branch 32 89591
            (.branch 16 89443
              (.leaf [89269, 89293, 89303, 89329, 89363, 89399, 89413, 89431])
              (.leaf [89443, 89449, 89459, 89477, 89491, 89519, 89521, 89527]))
            (.branch 16 89689
              (.leaf [89591, 89599, 89633, 89653, 89657, 89659, 89669, 89681])
              (.leaf [89689, 89767, 89779, 89797, 89809, 89819, 89839, 89867])))
          (.branch 32 90121
            (.branch 16 90011
              (.leaf [89891, 89899, 89909, 89923, 89939, 89959, 89983, 90001])
              (.leaf [90011, 90017, 90031, 90059, 90071, 90073, 90089, 90107]))
            (.branch 16 90217
              (.leaf [90121, 90127, 90163, 90187, 90191, 90197, 90199, 90203])
              (.leaf [90217, 90227, 90247, 90271, 90281, 90313, 90353, 90371]))))))
    (.branch 256 92681
      (.branch 128 91631
        (.branch 64 91121
          (.branch 32 90803
            (.branch 16 90599
              (.leaf [90373, 90397, 90407, 90469, 90499, 90523, 90547, 90583])
              (.leaf [90599, 90619, 90647, 90659, 90679, 90709, 90787, 90793]))
            (.branch 16 90911
              (.leaf [90803, 90821, 90823, 90833, 90841, 90847, 90887, 90901])
              (.leaf [90911, 90917, 90947, 90971, 90989, 90997, 91009, 91081])))
          (.branch 32 91369
            (.branch 16 91199
              (.leaf [91121, 91129, 91151, 91153, 91159, 91163, 91183, 91193])
              (.leaf [91199, 91237, 91243, 91249, 91253, 91283, 91303, 91367]))
            (.branch 16 91493
              (.leaf [91369, 91373, 91387, 91393, 91423, 91433, 91457, 91459])
              (.leaf [91493, 91513, 91529, 91571, 91573, 91577, 91591, 91621]))))
        (.branch 64 92233
          (.branch 32 91939
            (.branch 16 91807
              (.leaf [91631, 91639, 91691, 91703, 91711, 91733, 91781, 91801])
              (.leaf [91807, 91811, 91813, 91823, 91837, 91867, 91909, 91921]))
            (.branch 16 92107
              (.leaf [91939, 91943, 91961, 92003, 92033, 92041, 92051, 92083])
              (.leaf [92107, 92111, 92143, 92153, 92177, 92179, 92189, 92203])))
          (.branch 32 92459
            (.branch 16 92357
              (.leaf [92233, 92237, 92243, 92251, 92269, 92311, 92317, 92347])
              (.leaf [92357, 92369, 92377, 92381, 92383, 92387, 92413, 92431]))
            (.branch 16 92581
              (.leaf [92459, 92461, 92467, 92479, 92507, 92551, 92557, 92569])
              (.leaf [92581, 92593, 92623, 92639, 92641, 92647, 92657, 92671])))))
      (.branch 128 93701
        (.branch 64 93133
          (.branch 32 92893
            (.branch 16 92779
              (.leaf [92681, 92693, 92699, 92707, 92717, 92737, 92761, 92767])
              (.leaf [92779, 92789, 92791, 92801, 92809, 92821, 92849, 92863]))
            (.branch 16 93047
              (.leaf [92893, 92899, 92927, 92941, 92951, 92957, 92959, 92993])
              (.leaf [93047, 93053, 93059, 93083, 93089, 93097, 93103, 93131])))
          (.branch 32 93371
            (.branch 16 93253
              (.leaf [93133, 93139, 93151, 93169, 93199, 93229, 93239, 93251])
              (.leaf [93253, 93257, 93263, 93283, 93307, 93323, 93329, 93337]))
            (.branch 16 93523
              (.leaf [93371, 93407, 93419, 93427, 93479, 93481, 93497, 93503])
              (.leaf [93523, 93529, 93563, 93581, 93601, 93607, 93629, 93637]))))
        (.branch 64 94529
          (.branch 32 94117
            (.branch 16 93871
              (.leaf [93701, 93703, 93719, 93739, 93787, 93809, 93827, 93851])
              (.leaf [93871, 93913, 93941, 93949, 93967, 93979, 94009, 94033]))
            (.branch 16 94327
              (.leaf [94117, 94121, 94201, 94207, 94229, 94261, 94307, 94321])
              (.leaf [94327, 94349, 94351, 94379, 94399, 94433, 94447, 94513])))
          (.branch 32 94793
            (.branch 16 94597
              (.leaf [94529, 94531, 94541, 94543, 94547, 94559, 94573, 94583])
              (.leaf [94597, 94603, 94613, 94651, 94709, 94723, 94771, 94789]))
            (.branch 16 94903
              (.leaf [94793, 94811, 94819, 94837, 94841, 94847, 94849, 94873])
              (.leaf [94903, 94993, 94999, 95003, 95021, 95063, 95083, 95087]))))))

private def sophie : CoreTree :=
  .branch 180 89963
    (.branch 90 87793
      (.branch 45 86923
        (.branch 22 86083
          (.branch 11 85667
            (.leaf [85363, 85531, 85571, 85619, 85643])
            (.leaf [85667, 85691, 85793, 85817, 86011, 86017]))
          (.branch 11 86531
            (.leaf [86083, 86179, 86209, 86323, 86369])
            (.leaf [86531, 86539, 86561, 86579, 86689, 86843])))
        (.branch 23 87313
          (.branch 11 87107
            (.leaf [86923, 86969, 86993, 87041, 87049])
            (.leaf [87107, 87179, 87187, 87211, 87251, 87257]))
          (.branch 12 87539
            (.leaf [87313, 87323, 87443, 87473, 87481, 87491])
            (.leaf [87539, 87587, 87641, 87649, 87691, 87721]))))
      (.branch 45 88883
        (.branch 22 88499
          (.branch 11 88177
            (.leaf [87793, 87803, 87881, 87977, 88169])
            (.leaf [88177, 88289, 88337, 88339, 88379, 88427]))
          (.branch 11 88681
            (.leaf [88499, 88513, 88523, 88547, 88657])
            (.leaf [88681, 88729, 88771, 88793, 88843, 88867])))
        (.branch 23 89393
          (.branch 11 89123
            (.leaf [88883, 88969, 88993, 89017, 89107])
            (.leaf [89123, 89153, 89227, 89273, 89371, 89387]))
          (.branch 12 89611
            (.leaf [89393, 89417, 89513, 89561, 89563, 89603])
            (.leaf [89611, 89627, 89753, 89833, 89849, 89897])))))
    (.branch 90 92723
      (.branch 45 91139
        (.branch 22 90617
          (.branch 11 90379
            (.leaf [89963, 89977, 90019, 90067, 90289])
            (.leaf [90379, 90401, 90403, 90473, 90481, 90529]))
          (.branch 11 90931
            (.leaf [90617, 90641, 90697, 90731, 90907])
            (.leaf [90931, 90977, 91019, 91033, 91097, 91099])))
        (.branch 23 91969
          (.branch 11 91499
            (.leaf [91139, 91291, 91297, 91331, 91411])
            (.leaf [91499, 91673, 91753, 91771, 91841, 91873]))
          (.branch 12 92363
            (.leaf [91969, 92009, 92219, 92227, 92297, 92353])
            (.leaf [92363, 92401, 92419, 92489, 92627, 92683]))))
      (.branch 45 93971
        (.branch 22 93281
          (.branch 11 92987
            (.leaf [92723, 92753, 92857, 92867, 92921])
            (.leaf [92987, 93001, 93113, 93179, 93187, 93241]))
          (.branch 11 93761
            (.leaf [93281, 93377, 93491, 93553, 93683])
            (.leaf [93761, 93763, 93811, 93889, 93923, 93937])))
        (.branch 23 94441
          (.branch 11 94169
            (.leaf [93971, 94049, 94057, 94099, 94153])
            (.leaf [94169, 94219, 94273, 94291, 94331, 94427]))
          (.branch 12 94889
            (.leaf [94441, 94483, 94561, 94649, 94747, 94777])
            (.leaf [94889, 94907, 94961, 95009, 95027, 95089])))))

private def witnessRows0 : List (ℕ × Bool × ℕ) :=
  [(85363, true, 73), (85531, false, 37), (85571, true, 7), (85619, true, 7),
   (85643, true, 7), (85667, false, 5), (85691, true, 7), (85793, true, 157),
   (85817, false, 241), (86011, true, 73), (86017, true, 67), (86083, false, 47),
   (86179, false, 37), (86209, true, 5), (86323, false, 37), (86369, true, 5),
   (86531, true, 7), (86539, false, 37), (86561, true, 23), (86579, true, 7),
   (86689, true, 5), (86843, true, 7), (86923, true, 262657), (86969, true, 5)]
private theorem witnessRows0_checked : witnessRows0.all sophieWitnessCheck = true := by
  decide +kernel

private def witnessRows1 : List (ℕ × Bool × ℕ) :=
  [(86993, true, 23), (87041, true, 157), (87049, true, 5), (87107, false, 5),
   (87179, true, 7), (87187, false, 5), (87211, false, 59), (87251, true, 7),
   (87257, true, 23), (87313, false, 577), (87323, true, 7), (87443, true, 7),
   (87473, false, 97), (87481, false, 839809), (87491, true, 7), (87539, true, 7),
   (87587, false, 5), (87641, false, 241), (87649, true, 5), (87691, false, 37),
   (87721, true, 421), (87793, true, 23), (87803, true, 7), (87881, true, 23)]
private theorem witnessRows1_checked : witnessRows1.all sophieWitnessCheck = true := by
  decide +kernel

private def witnessRows2 : List (ℕ × Bool × ℕ) :=
  [(87977, true, 157), (88169, true, 5), (88177, false, 577), (88289, true, 5),
   (88337, false, 97), (88339, false, 37), (88379, true, 7), (88427, false, 5),
   (88499, true, 7), (88513, true, 379), (88523, true, 7), (88547, false, 5),
   (88657, true, 67), (88681, false, 433), (88729, true, 5), (88771, false, 37),
   (88793, false, 241), (88843, false, 37), (88867, false, 5), (88883, true, 7),
   (88969, true, 5), (88993, true, 40847), (89017, true, 23), (89107, false, 5)]
private theorem witnessRows2_checked : witnessRows2.all sophieWitnessCheck = true := by
  decide +kernel

private def witnessRows3 : List (ℕ × Bool × ℕ) :=
  [(89123, true, 7), (89153, true, 59), (89227, false, 5), (89273, false, 241),
   (89371, true, 2593), (89387, false, 5), (89393, false, 97), (89417, false, 241),
   (89513, false, 241), (89561, false, 241), (89563, false, 37), (89603, true, 7),
   (89611, true, 73), (89627, false, 5), (89753, false, 241), (89833, false, 433),
   (89849, true, 5), (89897, true, 23), (89963, true, 7), (89977, true, 67),
   (90019, true, 2593), (90067, false, 5), (90289, true, 5), (90379, false, 971)]
private theorem witnessRows3_checked : witnessRows3.all sophieWitnessCheck = true := by
  decide +kernel

private def witnessRows4 : List (ℕ × Bool × ℕ) :=
  [(90401, true, 59), (90403, true, 73), (90473, true, 157), (90481, false, 577),
   (90529, true, 5), (90617, false, 241), (90641, false, 97), (90697, true, 23),
   (90731, true, 7), (90907, false, 5), (90931, false, 37), (90977, false, 193),
   (91019, true, 7), (91033, true, 67), (91097, true, 59), (91099, false, 67),
   (91139, true, 7), (91291, false, 37), (91297, true, 67), (91331, true, 7),
   (91411, true, 73), (91499, true, 7), (91673, false, 241), (91753, true, 23)]
private theorem witnessRows4_checked : witnessRows4.all sophieWitnessCheck = true := by
  decide +kernel

private def witnessRows5 : List (ℕ × Bool × ℕ) :=
  [(91771, true, 73), (91841, true, 23), (91873, false, 19009), (91969, true, 5),
   (92009, true, 5), (92219, true, 7), (92227, false, 5), (92297, false, 241),
   (92353, true, 67), (92363, true, 7), (92401, true, 59), (92419, false, 67),
   (92489, true, 5), (92627, false, 5), (92683, false, 67), (92723, true, 7),
   (92753, false, 97), (92857, false, 433), (92867, false, 5), (92921, false, 241),
   (92987, false, 5), (93001, false, 433), (93113, false, 241), (93179, true, 7)]
private theorem witnessRows5_checked : witnessRows5.all sophieWitnessCheck = true := by
  decide +kernel

private def witnessRows6 : List (ℕ × Bool × ℕ) :=
  [(93187, false, 5), (93241, true, 23), (93281, true, 157), (93377, true, 463),
   (93491, true, 7), (93553, false, 577), (93683, true, 7), (93761, false, 26881),
   (93763, false, 719), (93811, false, 37), (93889, true, 5), (93923, true, 7),
   (93937, true, 67), (93971, true, 7), (94049, true, 5), (94057, false, 433),
   (94099, false, 37), (94153, false, 433), (94169, true, 5), (94219, true, 73),
   (94273, false, 3457), (94291, true, 73), (94331, true, 7), (94427, false, 5)]
private theorem witnessRows6_checked : witnessRows6.all sophieWitnessCheck = true := by
  decide +kernel

private def witnessRows7 : List (ℕ × Bool × ℕ) :=
  [(94441, true, 421), (94483, true, 1567), (94561, true, 23), (94649, true, 5),
   (94747, false, 5), (94777, false, 433), (94889, true, 5), (94907, false, 5),
   (94961, false, 97), (95009, true, 5), (95027, false, 5), (95089, true, 5)]
private theorem witnessRows7_checked : witnessRows7.all sophieWitnessCheck = true := by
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

private theorem witnessThrough6_checked :
    (witnessRows0 ++ witnessRows1 ++ witnessRows2 ++ witnessRows3 ++ witnessRows4 ++ witnessRows5 ++ witnessRows6).all sophieWitnessCheck = true :=
  sophie_witnesses_append (left := witnessRows0 ++ witnessRows1 ++ witnessRows2 ++ witnessRows3 ++ witnessRows4 ++ witnessRows5) (right := witnessRows6)
    witnessThrough5_checked witnessRows6_checked

private theorem witnessThrough7_checked :
    (witnessRows0 ++ witnessRows1 ++ witnessRows2 ++ witnessRows3 ++ witnessRows4 ++ witnessRows5 ++ witnessRows6 ++ witnessRows7).all sophieWitnessCheck = true :=
  sophie_witnesses_append (left := witnessRows0 ++ witnessRows1 ++ witnessRows2 ++ witnessRows3 ++ witnessRows4 ++ witnessRows5 ++ witnessRows6) (right := witnessRows7)
    witnessThrough6_checked witnessRows7_checked

private def witnesses : List (ℕ × Bool × ℕ) :=
  witnessRows0 ++ witnessRows1 ++ witnessRows2 ++ witnessRows3 ++ witnessRows4 ++ witnessRows5 ++ witnessRows6 ++ witnessRows7

private theorem witnesses_checked : witnesses.all sophieWitnessCheck = true :=
  witnessThrough7_checked

private theorem direct_matches : direct.toList = divisorRowsPart10.indices :=
  beq_iff_eq.mp (by decide +kernel : (direct.toList == divisorRowsPart10.indices) = true)

private theorem sophie_matches : sophie.toList = witnesses.map Prod.fst :=
  beq_iff_eq.mp (by decide +kernel : (sophie.toList == witnesses.map Prod.fst) = true)

private theorem cover0 : sophieWindowCover 85361 1000 direct sophie = true := by
  decide +kernel

private theorem cover1 : sophieWindowCover 86361 1000 direct sophie = true := by
  decide +kernel

private theorem cover2 : sophieWindowCover 87361 1000 direct sophie = true := by
  decide +kernel

private theorem cover3 : sophieWindowCover 88361 1000 direct sophie = true := by
  decide +kernel

private theorem cover4 : sophieWindowCover 89361 1000 direct sophie = true := by
  decide +kernel

private theorem cover5 : sophieWindowCover 90361 1000 direct sophie = true := by
  decide +kernel

private theorem cover6 : sophieWindowCover 91361 1000 direct sophie = true := by
  decide +kernel

private theorem cover7 : sophieWindowCover 92361 1000 direct sophie = true := by
  decide +kernel

private theorem cover8 : sophieWindowCover 93361 1000 direct sophie = true := by
  decide +kernel

private theorem cover9 : sophieWindowCover 94361 740 direct sophie = true := by
  decide +kernel

private theorem coverThrough1 :
    sophieWindowCover 85361 2000 direct sophie = true :=
  sophie_window_cover_join (middle := 86361) (left := 1000) (right := 1000)
    rfl rfl cover0 cover1

private theorem coverThrough2 :
    sophieWindowCover 85361 3000 direct sophie = true :=
  sophie_window_cover_join (middle := 87361) (left := 2000) (right := 1000)
    rfl rfl coverThrough1 cover2

private theorem coverThrough3 :
    sophieWindowCover 85361 4000 direct sophie = true :=
  sophie_window_cover_join (middle := 88361) (left := 3000) (right := 1000)
    rfl rfl coverThrough2 cover3

private theorem coverThrough4 :
    sophieWindowCover 85361 5000 direct sophie = true :=
  sophie_window_cover_join (middle := 89361) (left := 4000) (right := 1000)
    rfl rfl coverThrough3 cover4

private theorem coverThrough5 :
    sophieWindowCover 85361 6000 direct sophie = true :=
  sophie_window_cover_join (middle := 90361) (left := 5000) (right := 1000)
    rfl rfl coverThrough4 cover5

private theorem coverThrough6 :
    sophieWindowCover 85361 7000 direct sophie = true :=
  sophie_window_cover_join (middle := 91361) (left := 6000) (right := 1000)
    rfl rfl coverThrough5 cover6

private theorem coverThrough7 :
    sophieWindowCover 85361 8000 direct sophie = true :=
  sophie_window_cover_join (middle := 92361) (left := 7000) (right := 1000)
    rfl rfl coverThrough6 cover7

private theorem coverThrough8 :
    sophieWindowCover 85361 9000 direct sophie = true :=
  sophie_window_cover_join (middle := 93361) (left := 8000) (right := 1000)
    rfl rfl coverThrough7 cover8

private theorem coverThrough9 :
    sophieWindowCover 85361 9740 direct sophie = true :=
  sophie_window_cover_join (middle := 94361) (left := 9000) (right := 740)
    rfl rfl coverThrough8 cover9

theorem sophie_index_case_part10 {s : ℕ} (hMax : s ≤ 106835)
    (hLo : 85361 ≤ s) (hHi : s < 95101) (hPrime : s.Prime)
    (hMod : s % 8 = 1 ∨ s % 8 = 3) : SophieIndexCase s :=
  sophie_index_case_of_cover (rows := divisorRowsPart10) direct_matches sophie_matches
    witnesses_checked coverThrough9 hMax hLo hHi hPrime hMod

#print axioms sophie_index_case_part10

end OMA.Erdos1052Z11NineTwoBinarySophieCover
