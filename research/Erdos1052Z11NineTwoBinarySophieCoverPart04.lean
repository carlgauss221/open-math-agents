import Erdos1052Z11NearBinarySmallDivisorDataPart04
import Erdos1052Z11NineTwoBinarySophieCover

namespace OMA.Erdos1052Z11NineTwoBinarySophieCover

open OMA.Erdos1052Z11NearExactTenSeedCore (CoreTree)
open OMA.Erdos1052Z11NearBinarySmallDivisorData

set_option Elab.async false
set_option maxRecDepth 45000
set_option maxHeartbeats 30000000

private def direct : CoreTree :=
  .branch 512 36383
    (.branch 256 34283
      (.branch 128 33107
        (.branch 64 32609
          (.branch 32 32377
            (.branch 16 32257
              (.leaf [32159, 32173, 32183, 32189, 32203, 32213, 32233, 32237])
              (.leaf [32257, 32297, 32299, 32321, 32323, 32327, 32353, 32369]))
            (.branch 16 32491
              (.leaf [32377, 32381, 32401, 32411, 32413, 32429, 32441, 32479])
              (.leaf [32491, 32503, 32531, 32563, 32569, 32573, 32579, 32587])))
          (.branch 32 32869
            (.branch 16 32717
              (.leaf [32609, 32621, 32633, 32647, 32653, 32687, 32693, 32707])
              (.leaf [32717, 32771, 32779, 32789, 32803, 32831, 32833, 32839]))
            (.branch 16 32971
              (.leaf [32869, 32887, 32909, 32911, 32917, 32939, 32941, 32969])
              (.leaf [32971, 32983, 32993, 32999, 33029, 33037, 33053, 33073]))))
        (.branch 64 33589
          (.branch 32 33353
            (.branch 16 33223
              (.leaf [33107, 33113, 33119, 33151, 33179, 33181, 33199, 33211])
              (.leaf [33223, 33247, 33287, 33289, 33301, 33311, 33343, 33347]))
            (.branch 16 33487
              (.leaf [33353, 33377, 33403, 33409, 33427, 33461, 33469, 33479])
              (.leaf [33487, 33493, 33503, 33521, 33533, 33563, 33569, 33581])))
          (.branch 32 33911
            (.branch 16 33773
              (.leaf [33589, 33617, 33619, 33629, 33721, 33757, 33767, 33769])
              (.leaf [33773, 33797, 33809, 33829, 33857, 33863, 33871, 33893]))
            (.branch 16 34141
              (.leaf [33911, 33967, 33997, 34033, 34039, 34057, 34061, 34129])
              (.leaf [34141, 34147, 34183, 34211, 34213, 34217, 34259, 34261])))))
      (.branch 128 35257
        (.branch 64 34679
          (.branch 32 34471
            (.branch 16 34351
              (.leaf [34283, 34297, 34301, 34303, 34313, 34319, 34327, 34337])
              (.leaf [34351, 34367, 34369, 34403, 34421, 34439, 34457, 34469]))
            (.branch 16 34543
              (.leaf [34471, 34483, 34487, 34499, 34501, 34513, 34519, 34537])
              (.leaf [34543, 34549, 34603, 34607, 34613, 34649, 34667, 34673])))
          (.branch 32 34981
            (.branch 16 34847
              (.leaf [34679, 34687, 34693, 34721, 34729, 34781, 34841, 34843])
              (.leaf [34847, 34849, 34871, 34897, 34913, 34919, 34949, 34963]))
            (.branch 16 35107
              (.leaf [34981, 35051, 35053, 35059, 35081, 35083, 35089, 35099])
              (.leaf [35107, 35117, 35129, 35153, 35159, 35201, 35227, 35251]))))
        (.branch 64 35851
          (.branch 32 35507
            (.branch 16 35353
              (.leaf [35257, 35267, 35279, 35291, 35311, 35317, 35327, 35339])
              (.leaf [35353, 35401, 35407, 35419, 35437, 35447, 35449, 35491]))
            (.branch 16 35729
              (.leaf [35507, 35527, 35543, 35569, 35593, 35597, 35617, 35677])
              (.leaf [35729, 35731, 35747, 35759, 35801, 35831, 35837, 35839])))
          (.branch 32 36067
            (.branch 16 35977
              (.leaf [35851, 35863, 35869, 35897, 35899, 35923, 35951, 35969])
              (.leaf [35977, 35983, 35993, 35999, 36007, 36017, 36037, 36061]))
            (.branch 16 36241
              (.leaf [36067, 36073, 36083, 36131, 36151, 36187, 36209, 36229])
              (.leaf [36241, 36251, 36277, 36299, 36313, 36319, 36341, 36343]))))))
    (.branch 256 38609
      (.branch 128 37537
        (.branch 64 36943
          (.branch 32 36643
            (.branch 16 36523
              (.leaf [36383, 36389, 36433, 36457, 36467, 36469, 36473, 36497])
              (.leaf [36523, 36529, 36541, 36559, 36571, 36587, 36599, 36629]))
            (.branch 16 36779
              (.leaf [36643, 36671, 36683, 36697, 36709, 36739, 36749, 36767])
              (.leaf [36779, 36787, 36809, 36877, 36901, 36913, 36923, 36929])))
          (.branch 32 37201
            (.branch 16 37061
              (.leaf [36943, 36947, 36973, 37003, 37019, 37021, 37039, 37057])
              (.leaf [37061, 37117, 37123, 37139, 37171, 37181, 37189, 37199]))
            (.branch 16 37363
              (.leaf [37201, 37223, 37273, 37277, 37307, 37313, 37321, 37357])
              (.leaf [37363, 37447, 37483, 37501, 37507, 37511, 37517, 37529]))))
        (.branch 64 38113
          (.branch 32 37699
            (.branch 16 37591
              (.leaf [37537, 37547, 37549, 37561, 37571, 37573, 37579, 37589])
              (.leaf [37591, 37607, 37633, 37643, 37649, 37657, 37663, 37691]))
            (.branch 16 37889
              (.leaf [37699, 37717, 37747, 37781, 37783, 37813, 37871, 37879])
              (.leaf [37889, 37907, 37963, 37967, 37991, 38011, 38047, 38053])))
          (.branch 32 38303
            (.branch 16 38219
              (.leaf [38113, 38119, 38149, 38167, 38177, 38183, 38189, 38197])
              (.leaf [38219, 38231, 38237, 38239, 38273, 38281, 38287, 38299]))
            (.branch 16 38501
              (.leaf [38303, 38317, 38327, 38329, 38351, 38377, 38431, 38459])
              (.leaf [38501, 38543, 38557, 38561, 38567, 38569, 38593, 38603])))))
      (.branch 128 39769
        (.branch 64 39157
          (.branch 32 38861
            (.branch 16 38747
              (.leaf [38609, 38611, 38651, 38653, 38669, 38671, 38677, 38729])
              (.leaf [38747, 38749, 38767, 38783, 38791, 38803, 38833, 38851]))
            (.branch 16 39079
              (.leaf [38861, 38873, 38891, 38917, 38923, 38959, 39041, 39043])
              (.leaf [39079, 39089, 39103, 39107, 39113, 39119, 39133, 39139])))
          (.branch 32 39521
            (.branch 16 39313
              (.leaf [39157, 39161, 39181, 39199, 39209, 39217, 39251, 39293])
              (.leaf [39313, 39343, 39367, 39373, 39397, 39409, 39443, 39503]))
            (.branch 16 39623
              (.leaf [39521, 39541, 39551, 39563, 39569, 39581, 39607, 39619])
              (.leaf [39623, 39631, 39659, 39703, 39709, 39727, 39733, 39749]))))
        (.branch 64 40231
          (.branch 32 40031
            (.branch 16 39901
              (.leaf [39769, 39779, 39839, 39841, 39847, 39857, 39863, 39887])
              (.leaf [39901, 39929, 39953, 39971, 39983, 39989, 40009, 40013]))
            (.branch 16 40127
              (.leaf [40031, 40037, 40039, 40063, 40087, 40093, 40099, 40123])
              (.leaf [40127, 40151, 40153, 40163, 40169, 40177, 40189, 40193])))
          (.branch 32 40627
            (.branch 16 40483
              (.leaf [40231, 40237, 40277, 40343, 40351, 40429, 40459, 40471])
              (.leaf [40483, 40487, 40499, 40519, 40529, 40543, 40583, 40597]))
            (.branch 16 40823
              (.leaf [40627, 40639, 40693, 40697, 40699, 40709, 40759, 40801])
              (.leaf [40823, 40841, 40849, 40853, 40867, 40879, 40897, 40903]))))))

private def sophie : CoreTree :=
  .branch 157 36691
    (.branch 78 34019
      (.branch 39 33203
        (.branch 19 32603
          (.branch 9 32467
            (.leaf [32251, 32363, 32371, 32443])
            (.leaf [32467, 32497, 32507, 32537, 32561]))
          (.branch 10 32987
            (.leaf [32603, 32611, 32713, 32801, 32843])
            (.leaf [32987, 33049, 33083, 33091, 33161])))
        (.branch 20 33713
          (.branch 10 33547
            (.leaf [33203, 33329, 33331, 33457, 33529])
            (.leaf [33547, 33577, 33587, 33601, 33641]))
          (.branch 10 33889
            (.leaf [33713, 33739, 33811, 33827, 33851])
            (.leaf [33889, 33923, 33931, 33937, 33961]))))
      (.branch 39 35393
        (.branch 19 34763
          (.branch 9 34273
            (.leaf [34019, 34123, 34171, 34267])
            (.leaf [34273, 34361, 34651, 34739, 34747]))
          (.branch 10 35027
            (.leaf [34763, 34819, 34883, 34939, 34961])
            (.leaf [35027, 35171, 35281, 35323, 35363])))
        (.branch 20 36011
          (.branch 10 35753
            (.leaf [35393, 35521, 35531, 35537, 35603])
            (.leaf [35753, 35771, 35803, 35809, 35963]))
          (.branch 10 36217
            (.leaf [36011, 36097, 36107, 36137, 36161])
            (.leaf [36217, 36307, 36353, 36451, 36563])))))
    (.branch 79 38867
      (.branch 39 37409
        (.branch 19 36979
          (.branch 9 36793
            (.leaf [36691, 36713, 36721, 36761])
            (.leaf [36793, 36833, 36857, 36899, 36931]))
          (.branch 10 37337
            (.leaf [36979, 37049, 37097, 37217, 37243])
            (.leaf [37337, 37339, 37361, 37369, 37379])))
        (.branch 20 38201
          (.branch 10 37897
            (.leaf [37409, 37441, 37489, 37619, 37811])
            (.leaf [37897, 37987, 37993, 38083, 38153]))
          (.branch 10 38699
            (.leaf [38201, 38321, 38371, 38393, 38449])
            (.leaf [38699, 38707, 38713, 38723, 38737]))))
      (.branch 40 39883
        (.branch 20 39233
          (.branch 10 38993
            (.leaf [38867, 38921, 38953, 38971, 38977])
            (.leaf [38993, 39019, 39097, 39163, 39227]))
          (.branch 10 39451
            (.leaf [39233, 39241, 39323, 39371, 39419])
            (.leaf [39451, 39499, 39667, 39761, 39827])))
        (.branch 20 40507
          (.branch 10 40289
            (.leaf [39883, 39979, 40129, 40241, 40283])
            (.leaf [40289, 40361, 40387, 40427, 40433]))
          (.branch 10 40763
            (.leaf [40507, 40531, 40577, 40609, 40739])
            (.leaf [40763, 40771, 40787, 40819, 40883])))))

private def witnessRows0 : List (ℕ × Bool × ℕ) :=
  [(32251, false, 37), (32363, true, 7), (32371, false, 59), (32443, true, 73),
   (32467, false, 5), (32497, false, 577), (32507, false, 5), (32537, false, 241),
   (32561, false, 97), (32603, true, 7), (32611, false, 37), (32713, false, 433),
   (32801, false, 193), (32843, true, 7), (32987, false, 5), (33049, true, 5),
   (33083, true, 7), (33091, false, 47), (33161, false, 241), (33203, true, 7),
   (33329, true, 5), (33331, false, 37), (33457, false, 577), (33529, true, 5)]
private theorem witnessRows0_checked : witnessRows0.all sophieWitnessCheck = true := by
  decide +kernel

private def witnessRows1 : List (ℕ × Bool × ℕ) :=
  [(33547, false, 5), (33577, true, 23), (33587, false, 5), (33601, true, 2377),
   (33641, true, 103), (33713, false, 97), (33739, true, 73), (33811, false, 67),
   (33827, false, 5), (33851, true, 7), (33889, true, 5), (33923, true, 7),
   (33931, true, 271), (33937, true, 23), (33961, true, 421), (34019, true, 7),
   (34123, false, 37), (34171, true, 73), (34267, false, 5), (34273, true, 67),
   (34361, false, 241), (34651, true, 271), (34739, true, 7), (34747, false, 5)]
private theorem witnessRows1_checked : witnessRows1.all sophieWitnessCheck = true := by
  decide +kernel

private def witnessRows2 : List (ℕ × Bool × ℕ) :=
  [(34763, true, 7), (34819, true, 73), (34883, true, 7), (34939, true, 2593),
   (34961, false, 97), (35027, false, 5), (35171, true, 7), (35281, false, 42337),
   (35323, true, 73), (35363, true, 7), (35393, true, 587), (35521, true, 23),
   (35531, true, 7), (35537, false, 97), (35603, true, 7), (35753, false, 241),
   (35771, true, 7), (35803, true, 487), (35809, true, 5), (35963, true, 7),
   (36011, true, 7), (36097, false, 18433), (36107, false, 5), (36137, true, 23)]
private theorem witnessRows2_checked : witnessRows2.all sophieWitnessCheck = true := by
  decide +kernel

private def witnessRows3 : List (ℕ × Bool × ℕ) :=
  [(36161, false, 26881), (36217, true, 23), (36307, false, 5), (36353, true, 5801),
   (36451, false, 67), (36563, true, 7), (36691, true, 73), (36713, false, 241),
   (36721, true, 59), (36761, false, 241), (36793, true, 797), (36833, true, 23),
   (36857, false, 241), (36899, true, 7), (36931, false, 37), (36979, false, 67),
   (37049, true, 5), (37097, true, 23), (37217, false, 193), (37243, false, 59),
   (37337, false, 241), (37339, true, 73), (37361, true, 23), (37369, true, 5)]
private theorem witnessRows3_checked : witnessRows3.all sophieWitnessCheck = true := by
  decide +kernel

private def witnessRows4 : List (ℕ × Bool × ℕ) :=
  [(37379, true, 7), (37409, true, 5), (37441, true, 67), (37489, true, 5),
   (37619, true, 7), (37811, true, 7), (37897, true, 23), (37987, false, 5),
   (37993, false, 433), (38083, false, 37), (38153, true, 23), (38201, true, 59),
   (38321, false, 97), (38371, false, 37), (38393, false, 241), (38449, true, 5),
   (38699, true, 7), (38707, false, 5), (38713, false, 433), (38723, true, 7),
   (38737, false, 209924353), (38867, false, 5), (38921, false, 241), (38953, true, 23)]
private theorem witnessRows4_checked : witnessRows4.all sophieWitnessCheck = true := by
  decide +kernel

private def witnessRows5 : List (ℕ × Bool × ℕ) :=
  [(38971, true, 271), (38977, false, 3457), (38993, false, 97), (39019, false, 37),
   (39097, true, 157), (39163, false, 37), (39227, false, 5), (39233, true, 142019),
   (39241, false, 2161), (39323, true, 7), (39371, true, 7), (39419, true, 7),
   (39451, false, 37), (39499, false, 71), (39667, false, 5), (39761, false, 97),
   (39827, false, 5), (39883, false, 37), (39979, true, 262657), (40129, true, 5),
   (40241, false, 97), (40283, true, 7), (40289, true, 5), (40361, true, 23)]
private theorem witnessRows5_checked : witnessRows5.all sophieWitnessCheck = true := by
  decide +kernel

private def witnessRows6 : List (ℕ × Bool × ℕ) :=
  [(40387, false, 5), (40427, false, 5), (40433, true, 59), (40507, false, 5),
   (40531, false, 37), (40577, true, 103), (40609, true, 5), (40739, true, 7),
   (40763, true, 7), (40771, true, 2593), (40787, false, 5), (40819, false, 37),
   (40883, true, 7)]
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

private theorem direct_matches : direct.toList = divisorRowsPart04.indices :=
  beq_iff_eq.mp (by decide +kernel : (direct.toList == divisorRowsPart04.indices) = true)

private theorem sophie_matches : sophie.toList = witnesses.map Prod.fst :=
  beq_iff_eq.mp (by decide +kernel : (sophie.toList == witnesses.map Prod.fst) = true)

private theorem cover0 : sophieWindowCover 32159 1000 direct sophie = true := by
  decide +kernel

private theorem cover1 : sophieWindowCover 33159 1000 direct sophie = true := by
  decide +kernel

private theorem cover2 : sophieWindowCover 34159 1000 direct sophie = true := by
  decide +kernel

private theorem cover3 : sophieWindowCover 35159 1000 direct sophie = true := by
  decide +kernel

private theorem cover4 : sophieWindowCover 36159 1000 direct sophie = true := by
  decide +kernel

private theorem cover5 : sophieWindowCover 37159 1000 direct sophie = true := by
  decide +kernel

private theorem cover6 : sophieWindowCover 38159 1000 direct sophie = true := by
  decide +kernel

private theorem cover7 : sophieWindowCover 39159 1000 direct sophie = true := by
  decide +kernel

private theorem cover8 : sophieWindowCover 40159 768 direct sophie = true := by
  decide +kernel

private theorem coverThrough1 :
    sophieWindowCover 32159 2000 direct sophie = true :=
  sophie_window_cover_join (middle := 33159) (left := 1000) (right := 1000)
    rfl rfl cover0 cover1

private theorem coverThrough2 :
    sophieWindowCover 32159 3000 direct sophie = true :=
  sophie_window_cover_join (middle := 34159) (left := 2000) (right := 1000)
    rfl rfl coverThrough1 cover2

private theorem coverThrough3 :
    sophieWindowCover 32159 4000 direct sophie = true :=
  sophie_window_cover_join (middle := 35159) (left := 3000) (right := 1000)
    rfl rfl coverThrough2 cover3

private theorem coverThrough4 :
    sophieWindowCover 32159 5000 direct sophie = true :=
  sophie_window_cover_join (middle := 36159) (left := 4000) (right := 1000)
    rfl rfl coverThrough3 cover4

private theorem coverThrough5 :
    sophieWindowCover 32159 6000 direct sophie = true :=
  sophie_window_cover_join (middle := 37159) (left := 5000) (right := 1000)
    rfl rfl coverThrough4 cover5

private theorem coverThrough6 :
    sophieWindowCover 32159 7000 direct sophie = true :=
  sophie_window_cover_join (middle := 38159) (left := 6000) (right := 1000)
    rfl rfl coverThrough5 cover6

private theorem coverThrough7 :
    sophieWindowCover 32159 8000 direct sophie = true :=
  sophie_window_cover_join (middle := 39159) (left := 7000) (right := 1000)
    rfl rfl coverThrough6 cover7

private theorem coverThrough8 :
    sophieWindowCover 32159 8768 direct sophie = true :=
  sophie_window_cover_join (middle := 40159) (left := 8000) (right := 768)
    rfl rfl coverThrough7 cover8

theorem sophie_index_case_part04 {s : ℕ} (hMax : s ≤ 106835)
    (hLo : 32159 ≤ s) (hHi : s < 40927) (hPrime : s.Prime)
    (hMod : s % 8 = 1 ∨ s % 8 = 3) : SophieIndexCase s :=
  sophie_index_case_of_cover (rows := divisorRowsPart04) direct_matches sophie_matches
    witnesses_checked coverThrough8 hMax hLo hHi hPrime hMod

#print axioms sophie_index_case_part04

end OMA.Erdos1052Z11NineTwoBinarySophieCover
