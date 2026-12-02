import Erdos1052Z11NearBinarySmallDivisorDataPart01
import Erdos1052Z11NineTwoBinarySophieCover

namespace OMA.Erdos1052Z11NineTwoBinarySophieCover

open OMA.Erdos1052Z11NearExactTenSeedCore (CoreTree)
open OMA.Erdos1052Z11NearBinarySmallDivisorData

set_option Elab.async false
set_option maxRecDepth 45000
set_option maxHeartbeats 30000000

private def direct : CoreTree :=
  .branch 512 12143
    (.branch 256 10391
      (.branch 128 9587
        (.branch 64 9151
          (.branch 32 8893
            (.branch 16 8753
              (.leaf [8693, 8699, 8713, 8719, 8731, 8737, 8741, 8747])
              (.leaf [8753, 8779, 8807, 8819, 8849, 8863, 8867, 8887]))
            (.branch 16 9013
              (.leaf [8893, 8941, 8963, 8969, 8999, 9001, 9007, 9011])
              (.leaf [9013, 9043, 9059, 9067, 9109, 9127, 9133, 9137])))
          (.branch 32 9349
            (.branch 16 9241
              (.leaf [9151, 9157, 9161, 9173, 9181, 9187, 9203, 9209])
              (.leaf [9241, 9281, 9283, 9293, 9311, 9319, 9323, 9341]))
            (.branch 16 9461
              (.leaf [9349, 9371, 9377, 9391, 9397, 9421, 9431, 9433])
              (.leaf [9461, 9463, 9467, 9479, 9511, 9521, 9547, 9551]))))
        (.branch 64 10067
          (.branch 32 9791
            (.branch 16 9689
              (.leaf [9587, 9601, 9613, 9623, 9629, 9643, 9649, 9679])
              (.leaf [9689, 9719, 9721, 9733, 9739, 9749, 9767, 9787]))
            (.branch 16 9929
              (.leaf [9791, 9803, 9811, 9829, 9839, 9857, 9871, 9883])
              (.leaf [9929, 9931, 9941, 9949, 9967, 10007, 10009, 10061])))
          (.branch 32 10223
            (.branch 16 10139
              (.leaf [10067, 10069, 10079, 10091, 10093, 10099, 10111, 10133])
              (.leaf [10139, 10141, 10159, 10163, 10169, 10177, 10181, 10211]))
            (.branch 16 10289
              (.leaf [10223, 10243, 10247, 10253, 10259, 10267, 10271, 10273])
              (.leaf [10289, 10303, 10313, 10321, 10333, 10337, 10343, 10357])))))
      (.branch 128 11299
        (.branch 64 10867
          (.branch 32 10639
            (.branch 16 10463
              (.leaf [10391, 10399, 10427, 10429, 10433, 10453, 10457, 10459])
              (.leaf [10463, 10501, 10567, 10589, 10601, 10613, 10627, 10631]))
            (.branch 16 10753
              (.leaf [10639, 10657, 10663, 10687, 10709, 10711, 10733, 10739])
              (.leaf [10753, 10771, 10781, 10799, 10837, 10847, 10853, 10859])))
          (.branch 32 11093
            (.branch 16 10993
              (.leaf [10867, 10883, 10903, 10937, 10939, 10957, 10973, 10987])
              (.leaf [10993, 11003, 11047, 11059, 11069, 11071, 11083, 11087]))
            (.branch 16 11197
              (.leaf [11093, 11113, 11117, 11131, 11159, 11161, 11173, 11177])
              (.leaf [11197, 11213, 11243, 11251, 11261, 11273, 11279, 11287]))))
        (.branch 64 11783
          (.branch 32 11497
            (.branch 16 11411
              (.leaf [11299, 11329, 11351, 11353, 11369, 11383, 11393, 11399])
              (.leaf [11411, 11437, 11447, 11467, 11471, 11483, 11489, 11491]))
            (.branch 16 11677
              (.leaf [11497, 11503, 11519, 11579, 11587, 11593, 11621, 11657])
              (.leaf [11677, 11681, 11689, 11699, 11719, 11731, 11777, 11779])))
          (.branch 32 11941
            (.branch 16 11839
              (.leaf [11783, 11801, 11807, 11813, 11821, 11827, 11831, 11833])
              (.leaf [11839, 11863, 11867, 11887, 11897, 11923, 11927, 11933]))
            (.branch 16 12049
              (.leaf [11941, 11953, 11959, 11981, 11987, 12007, 12011, 12041])
              (.leaf [12049, 12071, 12097, 12101, 12107, 12109, 12113, 12119]))))))
    (.branch 256 14281
      (.branch 128 13151
        (.branch 64 12601
          (.branch 32 12377
            (.branch 16 12269
              (.leaf [12143, 12163, 12197, 12211, 12227, 12241, 12251, 12263])
              (.leaf [12269, 12277, 12281, 12289, 12323, 12329, 12343, 12347]))
            (.branch 16 12487
              (.leaf [12377, 12379, 12391, 12401, 12413, 12433, 12451, 12473])
              (.leaf [12487, 12491, 12503, 12517, 12527, 12577, 12583, 12589])))
          (.branch 32 12893
            (.branch 16 12689
              (.leaf [12601, 12613, 12619, 12637, 12641, 12653, 12659, 12671])
              (.leaf [12689, 12697, 12739, 12799, 12809, 12841, 12853, 12889]))
            (.branch 16 13001
              (.leaf [12893, 12899, 12907, 12917, 12923, 12959, 12967, 12973])
              (.leaf [13001, 13037, 13043, 13063, 13093, 13099, 13103, 13147]))))
        (.branch 64 13709
          (.branch 32 13417
            (.branch 16 13297
              (.leaf [13151, 13171, 13177, 13183, 13217, 13219, 13249, 13267])
              (.leaf [13297, 13313, 13327, 13367, 13381, 13397, 13399, 13411]))
            (.branch 16 13567
              (.leaf [13417, 13421, 13451, 13477, 13499, 13513, 13523, 13553])
              (.leaf [13567, 13577, 13591, 13649, 13679, 13691, 13693, 13697])))
          (.branch 32 13997
            (.branch 16 13879
              (.leaf [13709, 13711, 13729, 13759, 13789, 13807, 13859, 13877])
              (.leaf [13879, 13883, 13901, 13921, 13931, 13933, 13963, 13967]))
            (.branch 16 14143
              (.leaf [13997, 13999, 14009, 14011, 14033, 14051, 14071, 14083])
              (.leaf [14143, 14149, 14153, 14159, 14177, 14197, 14243, 14251])))))
      (.branch 128 15233
        (.branch 64 14813
          (.branch 32 14537
            (.branch 16 14411
              (.leaf [14281, 14293, 14303, 14323, 14327, 14347, 14369, 14389])
              (.leaf [14411, 14419, 14431, 14437, 14479, 14503, 14519, 14533]))
            (.branch 16 14639
              (.leaf [14537, 14551, 14557, 14591, 14593, 14621, 14627, 14629])
              (.leaf [14639, 14653, 14683, 14717, 14723, 14741, 14759, 14767])))
          (.branch 32 15053
            (.branch 16 14897
              (.leaf [14813, 14827, 14843, 14851, 14867, 14869, 14887, 14891])
              (.leaf [14897, 14923, 14929, 14939, 14947, 14951, 14983, 15013]))
            (.branch 16 15131
              (.leaf [15053, 15061, 15073, 15083, 15091, 15101, 15107, 15121])
              (.leaf [15131, 15137, 15139, 15149, 15187, 15193, 15199, 15217]))))
        (.branch 64 15643
          (.branch 32 15391
            (.branch 16 15307
              (.leaf [15233, 15241, 15259, 15263, 15271, 15277, 15287, 15299])
              (.leaf [15307, 15313, 15319, 15329, 15359, 15361, 15373, 15377]))
            (.branch 16 15511
              (.leaf [15391, 15401, 15427, 15439, 15461, 15467, 15473, 15493])
              (.leaf [15511, 15527, 15541, 15559, 15569, 15581, 15619, 15629])))
          (.branch 32 15887
            (.branch 16 15737
              (.leaf [15643, 15647, 15649, 15667, 15683, 15727, 15731, 15733])
              (.leaf [15737, 15749, 15787, 15809, 15817, 15823, 15877, 15881]))
            (.branch 16 16057
              (.leaf [15887, 15889, 15907, 15919, 15973, 15991, 16001, 16007])
              (.leaf [16057, 16061, 16063, 16073, 16097, 16103, 16111, 16139]))))))

private def sophie : CoreTree :=
  .branch 140 13003
    (.branch 70 10667
      (.branch 35 9539
        (.branch 17 9091
          (.leaf [8707, 8761, 8803, 8923, 8929, 8971, 9041, 9049])
          (.branch 9 9403
            (.leaf [9091, 9227, 9257, 9337])
            (.leaf [9403, 9419, 9473, 9491, 9497])))
        (.branch 18 9923
          (.branch 9 9817
            (.leaf [9539, 9619, 9697, 9769])
            (.leaf [9817, 9833, 9851, 9859, 9907]))
          (.branch 9 10499
            (.leaf [9923, 10193, 10331, 10369])
            (.leaf [10499, 10513, 10529, 10531, 10651]))))
      (.branch 35 11971
        (.branch 17 11057
          (.leaf [10667, 10691, 10723, 10729, 10889, 10891, 10979, 11027])
          (.branch 9 11443
            (.leaf [11057, 11171, 11257, 11321])
            (.leaf [11443, 11617, 11633, 11939, 11969])))
        (.branch 18 12547
          (.branch 9 12203
            (.leaf [11971, 12043, 12073, 12161])
            (.leaf [12203, 12409, 12457, 12497, 12539]))
          (.branch 9 12713
            (.leaf [12547, 12553, 12569, 12611])
            (.leaf [12713, 12721, 12763, 12953, 12979])))))
    (.branch 70 14489
      (.branch 35 13627
        (.branch 17 13259
          (.leaf [13003, 13009, 13033, 13049, 13121, 13163, 13187, 13241])
          (.branch 9 13339
            (.leaf [13259, 13291, 13331, 13337])
            (.leaf [13339, 13441, 13457, 13537, 13619])))
        (.branch 18 13913
          (.branch 9 13723
            (.leaf [13627, 13633, 13681, 13721])
            (.leaf [13723, 13763, 13841, 13873, 13907]))
          (.branch 9 14249
            (.leaf [13913, 14057, 14081, 14107])
            (.leaf [14249, 14321, 14387, 14401, 14449]))))
      (.branch 35 15289
        (.branch 17 14737
          (.leaf [14489, 14561, 14563, 14633, 14657, 14699, 14713, 14731])
          (.branch 9 14779
            (.leaf [14737, 14747, 14753, 14771])
            (.leaf [14779, 14969, 15017, 15161, 15227])))
        (.branch 18 15803
          (.branch 9 15497
            (.leaf [15289, 15331, 15443, 15451])
            (.leaf [15497, 15601, 15641, 15739, 15761]))
          (.branch 9 15937
            (.leaf [15803, 15859, 15913, 15923])
            (.leaf [15937, 15971, 16033, 16067, 16091])))))

private def witnessRows0 : List (ℕ × Bool × ℕ) :=
  [(8707, false, 5), (8761, true, 23), (8803, false, 47), (8923, false, 37),
   (8929, true, 5), (8971, true, 73), (9041, false, 97), (9049, true, 5),
   (9091, true, 271), (9227, false, 5), (9257, false, 241), (9337, false, 433),
   (9403, false, 59), (9419, true, 7), (9473, true, 23), (9491, true, 7),
   (9497, false, 241), (9539, true, 7), (9619, true, 73), (9697, false, 1153),
   (9769, true, 5), (9817, true, 23), (9833, false, 241), (9851, true, 7)]
private theorem witnessRows0_checked : witnessRows0.all sophieWitnessCheck = true := by
  decide +kernel

private def witnessRows1 : List (ℕ × Bool × ℕ) :=
  [(9859, false, 37), (9907, false, 5), (9923, true, 7), (10193, false, 97),
   (10331, true, 7), (10369, true, 5), (10499, true, 7), (10513, true, 67),
   (10529, true, 5), (10531, true, 487), (10651, false, 37), (10667, false, 5),
   (10691, true, 7), (10723, false, 37), (10729, true, 5), (10889, true, 5),
   (10891, true, 271), (10979, true, 7), (11027, false, 5), (11057, true, 23),
   (11171, true, 7), (11257, false, 433), (11321, true, 23), (11443, false, 37)]
private theorem witnessRows1_checked : witnessRows1.all sophieWitnessCheck = true := by
  decide +kernel

private def witnessRows2 : List (ℕ × Bool × ℕ) :=
  [(11617, false, 1153), (11633, false, 97), (11939, true, 7), (11969, true, 5),
   (11971, true, 271), (12043, false, 59), (12073, true, 269), (12161, true, 157),
   (12203, true, 7), (12409, true, 5), (12457, true, 23), (12497, false, 97),
   (12539, true, 7), (12547, false, 5), (12553, true, 23), (12569, true, 5),
   (12611, true, 7), (12713, false, 241), (12721, true, 23), (12763, true, 262657),
   (12953, false, 241), (12979, false, 14177), (13003, true, 73), (13009, true, 5)]
private theorem witnessRows2_checked : witnessRows2.all sophieWitnessCheck = true := by
  decide +kernel

private def witnessRows3 : List (ℕ × Bool × ℕ) :=
  [(13033, false, 33975937), (13049, true, 5), (13121, true, 443), (13163, true, 7),
   (13187, false, 5), (13241, true, 103), (13259, true, 7), (13291, true, 73),
   (13331, true, 7), (13337, true, 23), (13339, true, 2593), (13441, false, 17047297),
   (13457, false, 97), (13537, true, 467), (13619, true, 7), (13627, false, 5),
   (13633, false, 3457), (13681, true, 67), (13721, true, 157), (13723, true, 73),
   (13763, true, 7), (13841, true, 59), (13873, true, 23), (13907, false, 5)]
private theorem witnessRows3_checked : witnessRows3.all sophieWitnessCheck = true := by
  decide +kernel

private def witnessRows4 : List (ℕ × Bool × ℕ) :=
  [(13913, false, 241), (14057, true, 103), (14081, true, 991), (14107, false, 5),
   (14249, true, 5), (14321, false, 97), (14387, false, 5), (14401, true, 23),
   (14449, true, 5), (14489, true, 5), (14561, false, 193), (14563, false, 13007),
   (14633, true, 163), (14657, true, 23), (14699, true, 7), (14713, false, 433),
   (14731, true, 73), (14737, true, 67), (14747, false, 5), (14753, true, 23),
   (14771, true, 7), (14779, true, 262657), (14969, true, 5), (15017, true, 23)]
private theorem witnessRows4_checked : witnessRows4.all sophieWitnessCheck = true := by
  decide +kernel

private def witnessRows5 : List (ℕ × Bool × ℕ) :=
  [(15161, false, 241), (15227, false, 5), (15289, true, 5), (15331, false, 37),
   (15443, true, 7), (15451, true, 73), (15497, false, 241), (15601, false, 577),
   (15641, false, 241), (15739, true, 73), (15761, false, 97), (15803, true, 7),
   (15859, false, 67), (15913, true, 647), (15923, true, 7), (15937, true, 379),
   (15971, true, 7), (16033, false, 1153), (16067, false, 5), (16091, true, 7)]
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

private theorem direct_matches : direct.toList = divisorRowsPart01.indices :=
  beq_iff_eq.mp (by decide +kernel : (direct.toList == divisorRowsPart01.indices) = true)

private theorem sophie_matches : sophie.toList = witnesses.map Prod.fst :=
  beq_iff_eq.mp (by decide +kernel : (sophie.toList == witnesses.map Prod.fst) = true)

private theorem cover0 : sophieWindowCover 8693 1000 direct sophie = true := by
  decide +kernel

private theorem cover1 : sophieWindowCover 9693 1000 direct sophie = true := by
  decide +kernel

private theorem cover2 : sophieWindowCover 10693 1000 direct sophie = true := by
  decide +kernel

private theorem cover3 : sophieWindowCover 11693 1000 direct sophie = true := by
  decide +kernel

private theorem cover4 : sophieWindowCover 12693 1000 direct sophie = true := by
  decide +kernel

private theorem cover5 : sophieWindowCover 13693 1000 direct sophie = true := by
  decide +kernel

private theorem cover6 : sophieWindowCover 14693 1000 direct sophie = true := by
  decide +kernel

private theorem cover7 : sophieWindowCover 15693 448 direct sophie = true := by
  decide +kernel

private theorem coverThrough1 :
    sophieWindowCover 8693 2000 direct sophie = true :=
  sophie_window_cover_join (middle := 9693) (left := 1000) (right := 1000)
    rfl rfl cover0 cover1

private theorem coverThrough2 :
    sophieWindowCover 8693 3000 direct sophie = true :=
  sophie_window_cover_join (middle := 10693) (left := 2000) (right := 1000)
    rfl rfl coverThrough1 cover2

private theorem coverThrough3 :
    sophieWindowCover 8693 4000 direct sophie = true :=
  sophie_window_cover_join (middle := 11693) (left := 3000) (right := 1000)
    rfl rfl coverThrough2 cover3

private theorem coverThrough4 :
    sophieWindowCover 8693 5000 direct sophie = true :=
  sophie_window_cover_join (middle := 12693) (left := 4000) (right := 1000)
    rfl rfl coverThrough3 cover4

private theorem coverThrough5 :
    sophieWindowCover 8693 6000 direct sophie = true :=
  sophie_window_cover_join (middle := 13693) (left := 5000) (right := 1000)
    rfl rfl coverThrough4 cover5

private theorem coverThrough6 :
    sophieWindowCover 8693 7000 direct sophie = true :=
  sophie_window_cover_join (middle := 14693) (left := 6000) (right := 1000)
    rfl rfl coverThrough5 cover6

private theorem coverThrough7 :
    sophieWindowCover 8693 7448 direct sophie = true :=
  sophie_window_cover_join (middle := 15693) (left := 7000) (right := 448)
    rfl rfl coverThrough6 cover7

theorem sophie_index_case_part01 {s : ℕ} (hMax : s ≤ 106835)
    (hLo : 8693 ≤ s) (hHi : s < 16141) (hPrime : s.Prime)
    (hMod : s % 8 = 1 ∨ s % 8 = 3) : SophieIndexCase s :=
  sophie_index_case_of_cover (rows := divisorRowsPart01) direct_matches sophie_matches
    witnesses_checked coverThrough7 hMax hLo hHi hPrime hMod

#print axioms sophie_index_case_part01

end OMA.Erdos1052Z11NineTwoBinarySophieCover
