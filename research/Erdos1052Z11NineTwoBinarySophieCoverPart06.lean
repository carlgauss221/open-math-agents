import Erdos1052Z11NearBinarySmallDivisorDataPart06
import Erdos1052Z11NineTwoBinarySophieCover

namespace OMA.Erdos1052Z11NineTwoBinarySophieCover

open OMA.Erdos1052Z11NearExactTenSeedCore (CoreTree)
open OMA.Erdos1052Z11NearBinarySmallDivisorData

set_option Elab.async false
set_option maxRecDepth 45000
set_option maxHeartbeats 30000000

private def direct : CoreTree :=
  .branch 512 54037
    (.branch 256 51817
      (.branch 128 50593
        (.branch 64 49943
          (.branch 32 49663
            (.branch 16 49547
              (.leaf [49411, 49429, 49451, 49459, 49477, 49481, 49523, 49537])
              (.leaf [49547, 49549, 49559, 49597, 49603, 49613, 49633, 49639]))
            (.branch 16 49757
              (.leaf [49663, 49669, 49681, 49697, 49727, 49739, 49741, 49747])
              (.leaf [49757, 49801, 49807, 49843, 49871, 49891, 49919, 49939])))
          (.branch 32 50273
            (.branch 16 50077
              (.leaf [49943, 49957, 49991, 50023, 50033, 50047, 50051, 50053])
              (.leaf [50077, 50093, 50129, 50147, 50177, 50227, 50231, 50261]))
            (.branch 16 50417
              (.leaf [50273, 50291, 50311, 50321, 50341, 50359, 50363, 50411])
              (.leaf [50417, 50497, 50503, 50513, 50527, 50543, 50581, 50591]))))
        (.branch 64 51307
          (.branch 32 50969
            (.branch 16 50789
              (.leaf [50593, 50647, 50651, 50671, 50683, 50707, 50741, 50773])
              (.leaf [50789, 50821, 50849, 50857, 50891, 50909, 50951, 50957]))
            (.branch 16 51131
              (.leaf [50969, 50971, 50989, 51031, 51043, 51059, 51071, 51109])
              (.leaf [51131, 51133, 51193, 51199, 51229, 51241, 51283, 51287])))
          (.branch 32 51521
            (.branch 16 51431
              (.leaf [51307, 51329, 51343, 51349, 51361, 51383, 51407, 51419])
              (.leaf [51431, 51461, 51479, 51481, 51487, 51503, 51511, 51517]))
            (.branch 16 51679
              (.leaf [51521, 51539, 51551, 51563, 51599, 51631, 51637, 51659])
              (.leaf [51679, 51691, 51719, 51721, 51749, 51767, 51787, 51797])))))
      (.branch 128 52981
        (.branch 64 52391
          (.branch 32 52051
            (.branch 16 51913
              (.leaf [51817, 51839, 51853, 51869, 51871, 51893, 51899, 51907])
              (.leaf [51913, 51949, 51971, 51973, 51977, 51991, 52009, 52027]))
            (.branch 16 52223
              (.leaf [52051, 52057, 52069, 52081, 52121, 52147, 52163, 52177])
              (.leaf [52223, 52237, 52249, 52253, 52259, 52267, 52369, 52387])))
          (.branch 32 52691
            (.branch 16 52561
              (.leaf [52391, 52433, 52453, 52457, 52489, 52511, 52529, 52543])
              (.leaf [52561, 52567, 52571, 52579, 52609, 52631, 52639, 52667]))
            (.branch 16 52859
              (.leaf [52691, 52711, 52727, 52757, 52807, 52813, 52817, 52837])
              (.leaf [52859, 52861, 52879, 52883, 52889, 52901, 52903, 52973]))))
        (.branch 64 53507
          (.branch 32 53201
            (.branch 16 53101
              (.leaf [52981, 52999, 53003, 53017, 53051, 53069, 53077, 53093])
              (.leaf [53101, 53113, 53117, 53129, 53149, 53173, 53189, 53197]))
            (.branch 16 53359
              (.leaf [53201, 53239, 53279, 53281, 53299, 53309, 53323, 53353])
              (.leaf [53359, 53377, 53381, 53411, 53437, 53441, 53453, 53479])))
          (.branch 32 53791
            (.branch 16 53617
              (.leaf [53507, 53527, 53549, 53551, 53569, 53591, 53593, 53611])
              (.leaf [53617, 53623, 53629, 53639, 53657, 53681, 53719, 53777]))
            (.branch 16 53923
              (.leaf [53791, 53813, 53819, 53831, 53849, 53857, 53881, 53917])
              (.leaf [53923, 53927, 53939, 53959, 53987, 53993, 54001, 54011]))))))
    (.branch 256 56263
      (.branch 128 55171
        (.branch 64 54667
          (.branch 32 54361
            (.branch 16 54181
              (.leaf [54037, 54059, 54083, 54133, 54139, 54151, 54163, 54167])
              (.leaf [54181, 54269, 54287, 54293, 54311, 54319, 54323, 54331]))
            (.branch 16 54559
              (.leaf [54361, 54421, 54449, 54497, 54499, 54503, 54517, 54547])
              (.leaf [54559, 54581, 54583, 54601, 54617, 54623, 54629, 54647])))
          (.branch 32 54949
            (.branch 16 54787
              (.leaf [54667, 54673, 54679, 54709, 54713, 54751, 54767, 54779])
              (.leaf [54787, 54799, 54833, 54869, 54877, 54881, 54907, 54919]))
            (.branch 16 55061
              (.leaf [54949, 54973, 54979, 55001, 55009, 55021, 55049, 55051])
              (.leaf [55061, 55073, 55079, 55103, 55117, 55127, 55147, 55163]))))
        (.branch 64 55733
          (.branch 32 55457
            (.branch 16 55333
              (.leaf [55171, 55213, 55219, 55229, 55243, 55259, 55313, 55331])
              (.leaf [55333, 55337, 55343, 55373, 55399, 55411, 55439, 55441]))
            (.branch 16 55639
              (.leaf [55457, 55469, 55541, 55579, 55609, 55621, 55631, 55633])
              (.leaf [55639, 55661, 55663, 55667, 55673, 55697, 55717, 55721])))
          (.branch 32 55997
            (.branch 16 55837
              (.leaf [55733, 55763, 55793, 55807, 55813, 55819, 55823, 55829])
              (.leaf [55837, 55843, 55849, 55889, 55897, 55903, 55927, 55931]))
            (.branch 16 56167
              (.leaf [55997, 56003, 56009, 56039, 56041, 56053, 56099, 56123])
              (.leaf [56167, 56179, 56197, 56207, 56209, 56237, 56239, 56249])))))
      (.branch 128 57301
        (.branch 64 56731
          (.branch 32 56509
            (.branch 16 56417
              (.leaf [56263, 56267, 56269, 56311, 56333, 56377, 56383, 56393])
              (.leaf [56417, 56437, 56443, 56453, 56467, 56473, 56479, 56503]))
            (.branch 16 56611
              (.leaf [56509, 56527, 56531, 56533, 56569, 56591, 56597, 56599])
              (.leaf [56611, 56629, 56633, 56659, 56663, 56671, 56687, 56701])))
          (.branch 32 57041
            (.branch 16 56891
              (.leaf [56731, 56737, 56747, 56767, 56773, 56807, 56813, 56873])
              (.leaf [56891, 56897, 56909, 56923, 56929, 56941, 56989, 56999]))
            (.branch 16 57173
              (.leaf [57041, 57047, 57077, 57089, 57107, 57119, 57143, 57163])
              (.leaf [57173, 57191, 57193, 57203, 57221, 57251, 57259, 57283]))))
        (.branch 64 57791
          (.branch 32 57601
            (.branch 16 57487
              (.leaf [57301, 57347, 57367, 57389, 57397, 57413, 57427, 57457])
              (.leaf [57487, 57493, 57527, 57529, 57559, 57571, 57587, 57593]))
            (.branch 16 57709
              (.leaf [57601, 57637, 57641, 57649, 57653, 57667, 57689, 57697])
              (.leaf [57709, 57713, 57719, 57727, 57731, 57737, 57781, 57787])))
          (.branch 32 58043
            (.branch 16 57899
              (.leaf [57791, 57803, 57809, 57829, 57839, 57853, 57859, 57881])
              (.leaf [57899, 57901, 57917, 57947, 57973, 57977, 58013, 58027]))
            (.branch 16 58217
              (.leaf [58043, 58061, 58067, 58073, 58129, 58147, 58171, 58207])
              (.leaf [58217, 58231, 58243, 58271, 58309, 58321, 58337, 58363]))))))

private def sophie : CoreTree :=
  .branch 160 53633
    (.branch 80 51449
      (.branch 40 50539
        (.branch 20 49937
          (.branch 10 49627
            (.leaf [49417, 49433, 49499, 49529, 49531])
            (.leaf [49627, 49667, 49787, 49811, 49921]))
          (.branch 10 50329
            (.leaf [49937, 49993, 50123, 50131, 50153])
            (.leaf [50329, 50377, 50387, 50441, 50459])))
        (.branch 20 50929
          (.branch 10 50777
            (.leaf [50539, 50587, 50627, 50723, 50753])
            (.leaf [50777, 50833, 50867, 50873, 50923]))
          (.branch 10 51203
            (.leaf [50929, 50993, 51001, 51137, 51169])
            (.leaf [51203, 51217, 51257, 51347, 51427]))))
      (.branch 40 52363
        (.branch 20 51859
          (.branch 10 51683
            (.leaf [51449, 51473, 51577, 51593, 51673])
            (.leaf [51683, 51713, 51769, 51803, 51827]))
          (.branch 10 52289
            (.leaf [51859, 51929, 52067, 52153, 52201])
            (.leaf [52289, 52291, 52313, 52321, 52361])))
        (.branch 20 52963
          (.branch 10 52697
            (.leaf [52363, 52379, 52553, 52627, 52673])
            (.leaf [52697, 52721, 52747, 52769, 52937]))
          (.branch 10 53233
            (.leaf [52963, 53089, 53147, 53161, 53171])
            (.leaf [53233, 53267, 53401, 53419, 53609])))))
    (.branch 80 55921
      (.branch 40 54521
        (.branch 20 54217
          (.branch 10 53899
            (.leaf [53633, 53699, 53731, 53891, 53897])
            (.leaf [53899, 54049, 54091, 54121, 54193]))
          (.branch 10 54401
            (.leaf [54217, 54251, 54347, 54371, 54377])
            (.leaf [54401, 54403, 54409, 54419, 54443])))
        (.branch 20 55291
          (.branch 10 54851
            (.leaf [54521, 54539, 54563, 54577, 54721])
            (.leaf [54851, 55057, 55201, 55217, 55249]))
          (.branch 10 55619
            (.leaf [55291, 55339, 55529, 55547, 55603])
            (.leaf [55619, 55681, 55691, 55787, 55817]))))
      (.branch 40 57059
        (.branch 20 56681
          (.branch 10 56171
            (.leaf [55921, 55987, 56081, 56113, 56131])
            (.leaf [56171, 56299, 56369, 56401, 56489]))
          (.branch 10 56843
            (.leaf [56681, 56713, 56779, 56809, 56827])
            (.leaf [56843, 56857, 56921, 56963, 56993])))
        (.branch 20 57793
          (.branch 10 57179
            (.leaf [57059, 57073, 57097, 57131, 57139])
            (.leaf [57179, 57241, 57329, 57331, 57467]))
          (.branch 10 58153
            (.leaf [57793, 57923, 58049, 58057, 58099])
            (.leaf [58153, 58169, 58193, 58211, 58313])))))

private def witnessRows0 : List (ℕ × Bool × ℕ) :=
  [(49417, true, 23), (49433, false, 241), (49499, true, 7), (49529, true, 5),
   (49531, false, 37), (49627, false, 5), (49667, false, 5), (49787, false, 5),
   (49811, true, 7), (49921, true, 421), (49937, false, 97), (49993, false, 433),
   (50123, true, 7), (50131, true, 271), (50153, true, 223), (50329, true, 5),
   (50377, true, 67), (50387, false, 5), (50441, false, 241), (50459, true, 7),
   (50539, false, 37), (50587, false, 5), (50627, false, 5), (50723, true, 7)]
private theorem witnessRows0_checked : witnessRows0.all sophieWitnessCheck = true := by
  decide +kernel

private def witnessRows1 : List (ℕ × Bool × ℕ) :=
  [(50753, true, 114371), (50777, true, 103), (50833, true, 23), (50867, false, 5),
   (50873, true, 59), (50923, true, 2593), (50929, true, 5), (50993, false, 97),
   (51001, true, 23), (51137, true, 2473), (51169, true, 5), (51203, true, 7),
   (51217, false, 577), (51257, false, 241), (51347, false, 5), (51427, false, 5),
   (51449, true, 5), (51473, false, 97), (51577, true, 157), (51593, true, 103),
   (51673, false, 433), (51683, true, 7), (51713, true, 23), (51769, true, 5)]
private theorem witnessRows1_checked : witnessRows1.all sophieWitnessCheck = true := by
  decide +kernel

private def witnessRows2 : List (ℕ × Bool × ℕ) :=
  [(51803, true, 7), (51827, false, 5), (51859, false, 47), (51929, true, 5),
   (52067, false, 5), (52153, true, 23), (52201, true, 157), (52289, true, 5),
   (52291, false, 67), (52313, false, 241), (52321, true, 23), (52361, false, 241),
   (52363, true, 262657), (52379, true, 7), (52553, false, 241), (52627, false, 5),
   (52673, true, 23), (52697, false, 241), (52721, false, 97), (52747, false, 5),
   (52769, true, 5), (52937, true, 23), (52963, false, 47), (53089, true, 5)]
private theorem witnessRows2_checked : witnessRows2.all sophieWitnessCheck = true := by
  decide +kernel

private def witnessRows3 : List (ℕ × Bool × ℕ) :=
  [(53147, false, 5), (53161, false, 433), (53171, true, 7), (53233, false, 577),
   (53267, false, 5), (53401, false, 433), (53419, false, 37), (53609, true, 5),
   (53633, true, 103), (53699, true, 7), (53731, true, 2593), (53891, true, 7),
   (53897, false, 241), (53899, true, 73), (54049, true, 5), (54091, true, 271),
   (54121, true, 59), (54193, false, 577), (54217, false, 1297), (54251, true, 7),
   (54347, false, 5), (54371, true, 7), (54377, false, 241), (54401, false, 769)]
private theorem witnessRows3_checked : witnessRows3.all sophieWitnessCheck = true := by
  decide +kernel

private def witnessRows4 : List (ℕ × Bool × ℕ) :=
  [(54403, false, 67), (54409, true, 5), (54419, true, 7), (54443, true, 7),
   (54521, true, 23), (54539, true, 7), (54563, true, 7), (54577, false, 209924353),
   (54721, false, 282617857), (54851, true, 7), (55057, true, 23), (55201, false, 1153),
   (55217, false, 97), (55249, true, 5), (55291, false, 37), (55339, false, 59),
   (55529, true, 5), (55547, false, 5), (55603, false, 32261), (55619, true, 7),
   (55681, false, 17047297), (55691, true, 7), (55787, false, 5), (55817, false, 241)]
private theorem witnessRows4_checked : witnessRows4.all sophieWitnessCheck = true := by
  decide +kernel

private def witnessRows5 : List (ℕ × Bool × ℕ) :=
  [(55921, true, 67), (55987, false, 5), (56081, false, 97), (56113, true, 23),
   (56131, true, 73), (56171, true, 7), (56299, false, 37), (56369, true, 5),
   (56401, false, 577), (56489, true, 5), (56681, false, 241), (56713, true, 67),
   (56779, false, 67), (56809, true, 5), (56827, false, 5), (56843, true, 7),
   (56857, false, 433), (56921, false, 241), (56963, true, 7), (56993, true, 23),
   (57059, true, 7), (57073, true, 23), (57097, true, 269), (57131, true, 7)]
private theorem witnessRows5_checked : witnessRows5.all sophieWitnessCheck = true := by
  decide +kernel

private def witnessRows6 : List (ℕ × Bool × ℕ) :=
  [(57139, false, 71), (57179, true, 7), (57241, true, 67), (57329, true, 5),
   (57331, true, 271), (57467, false, 5), (57793, false, 3457), (57923, true, 7),
   (58049, true, 5), (58057, false, 433), (58099, false, 37), (58153, true, 59),
   (58169, true, 5), (58193, false, 97), (58211, true, 7), (58313, true, 23)]
private theorem witnessRows6_checked : witnessRows6.all sophieWitnessCheck = true := by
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

private def witnesses : List (ℕ × Bool × ℕ) :=
  witnessRows0 ++ witnessRows1 ++ witnessRows2 ++ witnessRows3 ++ witnessRows4 ++ witnessRows5 ++ witnessRows6

private theorem witnesses_checked : witnesses.all sophieWitnessCheck = true :=
  witnessThrough6_checked

private theorem direct_matches : direct.toList = divisorRowsPart06.indices :=
  beq_iff_eq.mp (by decide +kernel : (direct.toList == divisorRowsPart06.indices) = true)

private theorem sophie_matches : sophie.toList = witnesses.map Prod.fst :=
  beq_iff_eq.mp (by decide +kernel : (sophie.toList == witnesses.map Prod.fst) = true)

private theorem cover0 : sophieWindowCover 49411 1000 direct sophie = true := by
  decide +kernel

private theorem cover1 : sophieWindowCover 50411 1000 direct sophie = true := by
  decide +kernel

private theorem cover2 : sophieWindowCover 51411 1000 direct sophie = true := by
  decide +kernel

private theorem cover3 : sophieWindowCover 52411 1000 direct sophie = true := by
  decide +kernel

private theorem cover4 : sophieWindowCover 53411 1000 direct sophie = true := by
  decide +kernel

private theorem cover5 : sophieWindowCover 54411 1000 direct sophie = true := by
  decide +kernel

private theorem cover6 : sophieWindowCover 55411 1000 direct sophie = true := by
  decide +kernel

private theorem cover7 : sophieWindowCover 56411 1000 direct sophie = true := by
  decide +kernel

private theorem cover8 : sophieWindowCover 57411 956 direct sophie = true := by
  decide +kernel

private theorem coverThrough1 :
    sophieWindowCover 49411 2000 direct sophie = true :=
  sophie_window_cover_join (middle := 50411) (left := 1000) (right := 1000)
    rfl rfl cover0 cover1

private theorem coverThrough2 :
    sophieWindowCover 49411 3000 direct sophie = true :=
  sophie_window_cover_join (middle := 51411) (left := 2000) (right := 1000)
    rfl rfl coverThrough1 cover2

private theorem coverThrough3 :
    sophieWindowCover 49411 4000 direct sophie = true :=
  sophie_window_cover_join (middle := 52411) (left := 3000) (right := 1000)
    rfl rfl coverThrough2 cover3

private theorem coverThrough4 :
    sophieWindowCover 49411 5000 direct sophie = true :=
  sophie_window_cover_join (middle := 53411) (left := 4000) (right := 1000)
    rfl rfl coverThrough3 cover4

private theorem coverThrough5 :
    sophieWindowCover 49411 6000 direct sophie = true :=
  sophie_window_cover_join (middle := 54411) (left := 5000) (right := 1000)
    rfl rfl coverThrough4 cover5

private theorem coverThrough6 :
    sophieWindowCover 49411 7000 direct sophie = true :=
  sophie_window_cover_join (middle := 55411) (left := 6000) (right := 1000)
    rfl rfl coverThrough5 cover6

private theorem coverThrough7 :
    sophieWindowCover 49411 8000 direct sophie = true :=
  sophie_window_cover_join (middle := 56411) (left := 7000) (right := 1000)
    rfl rfl coverThrough6 cover7

private theorem coverThrough8 :
    sophieWindowCover 49411 8956 direct sophie = true :=
  sophie_window_cover_join (middle := 57411) (left := 8000) (right := 956)
    rfl rfl coverThrough7 cover8

theorem sophie_index_case_part06 {s : ℕ} (hMax : s ≤ 106835)
    (hLo : 49411 ≤ s) (hHi : s < 58367) (hPrime : s.Prime)
    (hMod : s % 8 = 1 ∨ s % 8 = 3) : SophieIndexCase s :=
  sophie_index_case_of_cover (rows := divisorRowsPart06) direct_matches sophie_matches
    witnesses_checked coverThrough8 hMax hLo hHi hPrime hMod

#print axioms sophie_index_case_part06

end OMA.Erdos1052Z11NineTwoBinarySophieCover
