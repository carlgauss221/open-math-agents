import Erdos1052Z11NearBinarySmallDivisorDataPart03
import Erdos1052Z11NineTwoBinarySophieCover

namespace OMA.Erdos1052Z11NineTwoBinarySophieCover

open OMA.Erdos1052Z11NearExactTenSeedCore (CoreTree)
open OMA.Erdos1052Z11NearBinarySmallDivisorData

set_option Elab.async false
set_option maxRecDepth 45000
set_option maxHeartbeats 30000000

private def direct : CoreTree :=
  .branch 512 28087
    (.branch 256 26029
      (.branch 128 24979
        (.branch 64 24443
          (.branch 32 24121
            (.branch 16 24043
              (.leaf [23909, 23929, 23957, 23977, 23993, 24001, 24023, 24029])
              (.leaf [24043, 24071, 24077, 24083, 24091, 24103, 24107, 24113]))
            (.branch 16 24359
              (.leaf [24121, 24133, 24197, 24223, 24229, 24247, 24251, 24337])
              (.leaf [24359, 24371, 24379, 24407, 24413, 24419, 24421, 24439])))
          (.branch 32 24709
            (.branch 16 24571
              (.leaf [24443, 24469, 24473, 24481, 24509, 24517, 24527, 24547])
              (.leaf [24571, 24593, 24611, 24631, 24671, 24677, 24683, 24691]))
            (.branch 16 24841
              (.leaf [24709, 24749, 24763, 24767, 24781, 24793, 24799, 24821])
              (.leaf [24841, 24851, 24859, 24877, 24917, 24943, 24953, 24967]))))
        (.branch 64 25579
          (.branch 32 25339
            (.branch 16 25117
              (.leaf [24979, 25013, 25033, 25037, 25057, 25073, 25087, 25111])
              (.leaf [25117, 25153, 25163, 25183, 25189, 25229, 25253, 25261]))
            (.branch 16 25457
              (.leaf [25339, 25357, 25373, 25409, 25411, 25423, 25439, 25447])
              (.leaf [25457, 25469, 25471, 25523, 25537, 25541, 25561, 25577])))
          (.branch 32 25819
            (.branch 16 25673
              (.leaf [25579, 25583, 25589, 25601, 25609, 25633, 25643, 25667])
              (.leaf [25673, 25679, 25693, 25703, 25733, 25759, 25771, 25799]))
            (.branch 16 25943
              (.leaf [25819, 25847, 25849, 25889, 25903, 25913, 25931, 25939])
              (.leaf [25943, 25951, 25981, 25997, 25999, 26003, 26017, 26021])))))
      (.branch 128 27077
        (.branch 64 26633
          (.branch 32 26339
            (.branch 16 26189
              (.leaf [26029, 26053, 26099, 26111, 26119, 26153, 26161, 26171])
              (.leaf [26189, 26237, 26251, 26263, 26293, 26309, 26317, 26321]))
            (.branch 16 26437
              (.leaf [26339, 26347, 26357, 26371, 26393, 26399, 26417, 26423])
              (.leaf [26437, 26449, 26459, 26497, 26501, 26513, 26557, 26561])))
          (.branch 32 26849
            (.branch 16 26717
              (.leaf [26633, 26641, 26647, 26681, 26693, 26701, 26711, 26713])
              (.leaf [26717, 26723, 26729, 26737, 26777, 26813, 26821, 26839]))
            (.branch 16 26951
              (.leaf [26849, 26861, 26863, 26881, 26891, 26893, 26903, 26927])
              (.leaf [26951, 26959, 26981, 26987, 27031, 27043, 27061, 27073]))))
        (.branch 64 27701
          (.branch 32 27329
            (.branch 16 27191
              (.leaf [27077, 27091, 27103, 27107, 27109, 27127, 27143, 27179])
              (.leaf [27191, 27197, 27211, 27239, 27241, 27253, 27259, 27283]))
            (.branch 16 27481
              (.leaf [27329, 27367, 27397, 27427, 27431, 27437, 27457, 27479])
              (.leaf [27481, 27581, 27583, 27611, 27617, 27631, 27653, 27697])))
          (.branch 32 27893
            (.branch 16 27779
              (.leaf [27701, 27733, 27737, 27739, 27751, 27763, 27767, 27773])
              (.leaf [27779, 27791, 27799, 27803, 27817, 27823, 27851, 27883]))
            (.branch 16 27983
              (.leaf [27893, 27901, 27917, 27919, 27943, 27953, 27961, 27967])
              (.leaf [27983, 27997, 28001, 28027, 28051, 28057, 28069, 28081]))))))
    (.branch 256 29989
      (.branch 128 29009
        (.branch 64 28549
          (.branch 32 28319
            (.branch 16 28219
              (.leaf [28087, 28097, 28099, 28123, 28151, 28163, 28183, 28211])
              (.leaf [28219, 28229, 28277, 28279, 28289, 28297, 28307, 28309]))
            (.branch 16 28439
              (.leaf [28319, 28349, 28393, 28403, 28409, 28411, 28429, 28433])
              (.leaf [28439, 28447, 28463, 28477, 28493, 28499, 28513, 28537])))
          (.branch 32 28703
            (.branch 16 28631
              (.leaf [28549, 28559, 28571, 28573, 28591, 28603, 28619, 28621])
              (.leaf [28631, 28643, 28657, 28661, 28663, 28669, 28687, 28697]))
            (.branch 16 28859
              (.leaf [28703, 28723, 28729, 28751, 28753, 28759, 28807, 28813])
              (.leaf [28859, 28867, 28871, 28879, 28909, 28927, 28933, 28979]))))
        (.branch 64 29483
          (.branch 32 29243
            (.branch 16 29123
              (.leaf [29009, 29017, 29021, 29033, 29059, 29063, 29077, 29101])
              (.leaf [29123, 29137, 29167, 29191, 29201, 29207, 29221, 29231]))
            (.branch 16 29347
              (.leaf [29243, 29251, 29269, 29287, 29297, 29303, 29311, 29339])
              (.leaf [29347, 29363, 29389, 29411, 29423, 29437, 29443, 29473])))
          (.branch 32 29723
            (.branch 16 29587
              (.leaf [29483, 29501, 29527, 29531, 29537, 29569, 29573, 29581])
              (.leaf [29587, 29599, 29629, 29633, 29641, 29669, 29683, 29717]))
            (.branch 16 29851
              (.leaf [29723, 29741, 29753, 29759, 29803, 29819, 29833, 29837])
              (.leaf [29851, 29863, 29873, 29879, 29881, 29927, 29947, 29959])))))
      (.branch 128 30983
        (.branch 64 30431
          (.branch 32 30197
            (.branch 16 30109
              (.leaf [29989, 30011, 30013, 30029, 30059, 30089, 30091, 30103])
              (.leaf [30109, 30113, 30133, 30139, 30161, 30169, 30181, 30187]))
            (.branch 16 30293
              (.leaf [30197, 30203, 30211, 30241, 30253, 30259, 30269, 30271])
              (.leaf [30293, 30307, 30313, 30323, 30347, 30367, 30403, 30427])))
          (.branch 32 30707
            (.branch 16 30557
              (.leaf [30431, 30467, 30491, 30509, 30517, 30529, 30539, 30553])
              (.leaf [30557, 30559, 30577, 30631, 30649, 30671, 30689, 30697]))
            (.branch 16 30851
              (.leaf [30707, 30727, 30757, 30763, 30809, 30817, 30829, 30841])
              (.leaf [30851, 30853, 30869, 30871, 30893, 30937, 30941, 30949]))))
        (.branch 64 31583
          (.branch 32 31237
            (.branch 16 31139
              (.leaf [30983, 31013, 31033, 31051, 31069, 31081, 31091, 31123])
              (.leaf [31139, 31147, 31151, 31181, 31183, 31189, 31219, 31223]))
            (.branch 16 31397
              (.leaf [31237, 31249, 31271, 31277, 31333, 31357, 31379, 31387])
              (.leaf [31397, 31481, 31489, 31517, 31531, 31543, 31547, 31567])))
          (.branch 32 31873
            (.branch 16 31751
              (.leaf [31583, 31649, 31657, 31663, 31687, 31699, 31727, 31741])
              (.leaf [31751, 31769, 31771, 31793, 31817, 31847, 31849, 31859]))
            (.branch 16 32051
              (.leaf [31873, 31883, 31891, 31907, 31957, 31963, 32009, 32027])
              (.leaf [32051, 32059, 32069, 32083, 32099, 32117, 32119, 32143]))))))

private def sophie : CoreTree :=
  .branch 143 27449
    (.branch 71 25867
      (.branch 35 24971
        (.branch 17 24281
          (.leaf [23971, 24019, 24049, 24097, 24137, 24169, 24179, 24203])
          (.branch 9 24697
            (.leaf [24281, 24329, 24499, 24659])
            (.leaf [24697, 24809, 24889, 24907, 24923])))
        (.branch 18 25307
          (.branch 9 25147
            (.leaf [24971, 24977, 25097, 25121])
            (.leaf [25147, 25169, 25171, 25219, 25243]))
          (.branch 9 25747
            (.leaf [25307, 25321, 25603, 25657])
            (.leaf [25747, 25763, 25793, 25801, 25841]))))
      (.branch 36 26683
        (.branch 18 26209
          (.branch 9 26083
            (.leaf [25867, 25873, 25969, 26041])
            (.leaf [26083, 26107, 26113, 26177, 26203]))
          (.branch 9 26297
            (.leaf [26209, 26227, 26249, 26267])
            (.leaf [26297, 26387, 26489, 26539, 26627])))
        (.branch 18 27011
          (.branch 9 26833
            (.leaf [26683, 26699, 26731, 26801])
            (.leaf [26833, 26921, 26947, 26953, 26993]))
          (.branch 9 27281
            (.leaf [27011, 27017, 27059, 27067])
            (.leaf [27281, 27299, 27337, 27361, 27409])))))
    (.branch 72 29921
      (.branch 36 28771
        (.branch 18 27947
          (.branch 9 27689
            (.leaf [27449, 27529, 27539, 27673])
            (.leaf [27689, 27691, 27793, 27809, 27827]))
          (.branch 9 28387
            (.leaf [27947, 28019, 28201, 28283])
            (.leaf [28387, 28547, 28579, 28627, 28649])))
        (.branch 18 29147
          (.branch 9 28921
            (.leaf [28771, 28793, 28817, 28843])
            (.leaf [28921, 28961, 29027, 29129, 29131]))
          (.branch 9 29387
            (.leaf [29147, 29153, 29179, 29209])
            (.leaf [29387, 29401, 29611, 29761, 29867]))))
      (.branch 36 31193
        (.branch 18 30859
          (.branch 9 30497
            (.leaf [29921, 30097, 30137, 30449])
            (.leaf [30497, 30593, 30643, 30713, 30803]))
          (.branch 9 30977
            (.leaf [30859, 30881, 30931, 30971])
            (.leaf [30977, 31019, 31121, 31153, 31177])))
        (.branch 18 31627
          (.branch 9 31321
            (.leaf [31193, 31259, 31267, 31307])
            (.leaf [31321, 31337, 31393, 31513, 31601]))
          (.branch 9 31723
            (.leaf [31627, 31643, 31667, 31721])
            (.leaf [31723, 31729, 32003, 32057, 32089])))))

private def witnessRows0 : List (ℕ × Bool × ℕ) :=
  [(23971, false, 37), (24019, false, 59), (24049, true, 5), (24097, false, 1153),
   (24137, false, 241), (24169, true, 5), (24179, true, 7), (24203, true, 7),
   (24281, true, 59), (24329, true, 5), (24499, true, 262657), (24659, true, 7),
   (24697, true, 23), (24809, true, 5), (24889, true, 5), (24907, false, 5),
   (24923, true, 7), (24971, true, 7), (24977, true, 59), (25097, false, 241),
   (25121, true, 59), (25147, false, 5), (25169, true, 5), (25171, true, 73)]
private theorem witnessRows0_checked : witnessRows0.all sophieWitnessCheck = true := by
  decide +kernel

private def witnessRows1 : List (ℕ × Bool × ℕ) :=
  [(25219, false, 71), (25243, true, 73), (25307, false, 5), (25321, false, 433),
   (25603, true, 73), (25657, true, 23), (25747, false, 5), (25763, true, 7),
   (25793, false, 129793), (25801, false, 433), (25841, true, 23), (25867, false, 5),
   (25873, false, 577), (25969, true, 5), (26041, false, 433), (26083, true, 487),
   (26107, false, 5), (26113, true, 8353), (26177, true, 223), (26203, false, 37),
   (26209, true, 5), (26227, false, 5), (26249, true, 5), (26267, false, 5)]
private theorem witnessRows1_checked : witnessRows1.all sophieWitnessCheck = true := by
  decide +kernel

private def witnessRows2 : List (ℕ × Bool × ℕ) :=
  [(26297, true, 103), (26387, false, 5), (26489, true, 5), (26539, true, 73),
   (26627, false, 5), (26683, false, 67), (26699, true, 7), (26731, true, 80191),
   (26801, true, 23), (26833, true, 59), (26921, false, 241), (26947, false, 5),
   (26953, false, 433), (26993, false, 97), (27011, true, 7), (27017, false, 241),
   (27059, true, 7), (27067, false, 5), (27281, false, 97), (27299, true, 7),
   (27337, true, 23), (27361, true, 223), (27409, true, 5), (27449, true, 5)]
private theorem witnessRows2_checked : witnessRows2.all sophieWitnessCheck = true := by
  decide +kernel

private def witnessRows3 : List (ℕ × Bool × ℕ) :=
  [(27529, true, 5), (27539, true, 7), (27673, true, 59), (27689, true, 5),
   (27691, true, 73), (27793, true, 2531), (27809, true, 5), (27827, false, 5),
   (27947, false, 5), (28019, true, 7), (28201, true, 67), (28283, true, 7),
   (28387, false, 5), (28547, false, 5), (28579, false, 37), (28627, false, 5),
   (28649, true, 5), (28771, true, 73), (28793, false, 241), (28817, false, 97),
   (28843, true, 73), (28921, true, 23), (28961, false, 193), (29027, false, 5)]
private theorem witnessRows3_checked : witnessRows3.all sophieWitnessCheck = true := by
  decide +kernel

private def witnessRows4 : List (ℕ × Bool × ℕ) :=
  [(29129, true, 5), (29131, true, 73), (29147, false, 5), (29153, true, 59),
   (29179, true, 262657), (29209, true, 5), (29387, false, 5), (29401, false, 433),
   (29611, true, 271), (29761, true, 59), (29867, false, 5), (29921, false, 193),
   (30097, true, 1907), (30137, false, 241), (30449, true, 5), (30497, true, 23),
   (30593, true, 23), (30643, false, 67), (30713, false, 241), (30803, true, 7),
   (30859, true, 73), (30881, true, 157), (30931, true, 73), (30971, true, 7)]
private theorem witnessRows4_checked : witnessRows4.all sophieWitnessCheck = true := by
  decide +kernel

private def witnessRows5 : List (ℕ × Bool × ℕ) :=
  [(30977, true, 59239), (31019, true, 7), (31121, true, 23), (31153, true, 59),
   (31177, true, 9619), (31193, true, 103), (31259, true, 7), (31267, false, 5),
   (31307, false, 5), (31321, false, 1297), (31337, false, 241), (31393, true, 70691449),
   (31513, false, 433), (31601, false, 97), (31627, false, 5), (31643, true, 7),
   (31667, false, 5), (31721, false, 241), (31723, true, 73), (31729, true, 5),
   (32003, true, 7), (32057, false, 241), (32089, true, 5)]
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

private theorem direct_matches : direct.toList = divisorRowsPart03.indices :=
  beq_iff_eq.mp (by decide +kernel : (direct.toList == divisorRowsPart03.indices) = true)

private theorem sophie_matches : sophie.toList = witnesses.map Prod.fst :=
  beq_iff_eq.mp (by decide +kernel : (sophie.toList == witnesses.map Prod.fst) = true)

private theorem cover0 : sophieWindowCover 23909 1000 direct sophie = true := by
  decide +kernel

private theorem cover1 : sophieWindowCover 24909 1000 direct sophie = true := by
  decide +kernel

private theorem cover2 : sophieWindowCover 25909 1000 direct sophie = true := by
  decide +kernel

private theorem cover3 : sophieWindowCover 26909 1000 direct sophie = true := by
  decide +kernel

private theorem cover4 : sophieWindowCover 27909 1000 direct sophie = true := by
  decide +kernel

private theorem cover5 : sophieWindowCover 28909 1000 direct sophie = true := by
  decide +kernel

private theorem cover6 : sophieWindowCover 29909 1000 direct sophie = true := by
  decide +kernel

private theorem cover7 : sophieWindowCover 30909 1000 direct sophie = true := by
  decide +kernel

private theorem cover8 : sophieWindowCover 31909 250 direct sophie = true := by
  decide +kernel

private theorem coverThrough1 :
    sophieWindowCover 23909 2000 direct sophie = true :=
  sophie_window_cover_join (middle := 24909) (left := 1000) (right := 1000)
    rfl rfl cover0 cover1

private theorem coverThrough2 :
    sophieWindowCover 23909 3000 direct sophie = true :=
  sophie_window_cover_join (middle := 25909) (left := 2000) (right := 1000)
    rfl rfl coverThrough1 cover2

private theorem coverThrough3 :
    sophieWindowCover 23909 4000 direct sophie = true :=
  sophie_window_cover_join (middle := 26909) (left := 3000) (right := 1000)
    rfl rfl coverThrough2 cover3

private theorem coverThrough4 :
    sophieWindowCover 23909 5000 direct sophie = true :=
  sophie_window_cover_join (middle := 27909) (left := 4000) (right := 1000)
    rfl rfl coverThrough3 cover4

private theorem coverThrough5 :
    sophieWindowCover 23909 6000 direct sophie = true :=
  sophie_window_cover_join (middle := 28909) (left := 5000) (right := 1000)
    rfl rfl coverThrough4 cover5

private theorem coverThrough6 :
    sophieWindowCover 23909 7000 direct sophie = true :=
  sophie_window_cover_join (middle := 29909) (left := 6000) (right := 1000)
    rfl rfl coverThrough5 cover6

private theorem coverThrough7 :
    sophieWindowCover 23909 8000 direct sophie = true :=
  sophie_window_cover_join (middle := 30909) (left := 7000) (right := 1000)
    rfl rfl coverThrough6 cover7

private theorem coverThrough8 :
    sophieWindowCover 23909 8250 direct sophie = true :=
  sophie_window_cover_join (middle := 31909) (left := 8000) (right := 250)
    rfl rfl coverThrough7 cover8

theorem sophie_index_case_part03 {s : ℕ} (hMax : s ≤ 106835)
    (hLo : 23909 ≤ s) (hHi : s < 32159) (hPrime : s.Prime)
    (hMod : s % 8 = 1 ∨ s % 8 = 3) : SophieIndexCase s :=
  sophie_index_case_of_cover (rows := divisorRowsPart03) direct_matches sophie_matches
    witnesses_checked coverThrough8 hMax hLo hHi hPrime hMod

#print axioms sophie_index_case_part03

end OMA.Erdos1052Z11NineTwoBinarySophieCover
