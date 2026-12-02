import Erdos1052Z11NearBinarySmallDivisorDataPart05
import Erdos1052Z11NineTwoBinarySophieCover

namespace OMA.Erdos1052Z11NineTwoBinarySophieCover

open OMA.Erdos1052Z11NearExactTenSeedCore (CoreTree)
open OMA.Erdos1052Z11NearBinarySmallDivisorData

set_option Elab.async false
set_option maxRecDepth 45000
set_option maxHeartbeats 30000000

private def direct : CoreTree :=
  .branch 512 45127
    (.branch 256 42953
      (.branch 128 41941
        (.branch 64 41413
          (.branch 32 41161
            (.branch 16 41023
              (.leaf [40927, 40933, 40949, 40961, 40973, 40993, 41011, 41017])
              (.leaf [41023, 41047, 41051, 41077, 41081, 41141, 41143, 41149]))
            (.branch 16 41257
              (.leaf [41161, 41179, 41183, 41201, 41203, 41213, 41227, 41243])
              (.leaf [41257, 41263, 41299, 41333, 41381, 41389, 41399, 41411])))
          (.branch 32 41651
            (.branch 16 41549
              (.leaf [41413, 41443, 41453, 41467, 41513, 41521, 41539, 41543])
              (.leaf [41549, 41579, 41593, 41609, 41617, 41621, 41627, 41641]))
            (.branch 16 41809
              (.leaf [41651, 41659, 41669, 41681, 41719, 41737, 41759, 41801])
              (.leaf [41809, 41843, 41849, 41863, 41879, 41897, 41911, 41927]))))
        (.branch 64 42463
          (.branch 32 42193
            (.branch 16 42071
              (.leaf [41941, 41953, 41957, 41983, 41999, 42013, 42019, 42061])
              (.leaf [42071, 42073, 42083, 42131, 42157, 42169, 42179, 42187]))
            (.branch 16 42373
              (.leaf [42193, 42221, 42223, 42227, 42281, 42293, 42299, 42323])
              (.leaf [42373, 42391, 42403, 42407, 42409, 42433, 42437, 42443])))
          (.branch 32 42737
            (.branch 16 42611
              (.leaf [42463, 42473, 42491, 42533, 42557, 42569, 42571, 42577])
              (.leaf [42611, 42667, 42689, 42697, 42701, 42703, 42709, 42727]))
            (.branch 16 42853
              (.leaf [42737, 42743, 42751, 42787, 42797, 42821, 42829, 42841])
              (.leaf [42853, 42859, 42863, 42899, 42901, 42929, 42937, 42943])))))
      (.branch 128 43987
        (.branch 64 43517
          (.branch 32 43237
            (.branch 16 43067
              (.leaf [42953, 42967, 42979, 42989, 43013, 43019, 43049, 43051])
              (.leaf [43067, 43093, 43133, 43159, 43177, 43189, 43207, 43223]))
            (.branch 16 43399
              (.leaf [43237, 43261, 43271, 43313, 43319, 43321, 43391, 43397])
              (.leaf [43399, 43403, 43411, 43427, 43441, 43451, 43481, 43499])))
          (.branch 32 43759
            (.branch 16 43613
              (.leaf [43517, 43541, 43543, 43577, 43591, 43597, 43607, 43609])
              (.leaf [43613, 43627, 43633, 43649, 43669, 43691, 43721, 43753]))
            (.branch 16 43913
              (.leaf [43759, 43777, 43781, 43787, 43789, 43853, 43889, 43891])
              (.leaf [43913, 43933, 43943, 43951, 43961, 43963, 43969, 43973]))))
        (.branch 64 44491
          (.branch 32 44201
            (.branch 16 44059
              (.leaf [43987, 43991, 43997, 44017, 44021, 44027, 44029, 44053])
              (.leaf [44059, 44087, 44089, 44111, 44123, 44129, 44171, 44179]))
            (.branch 16 44281
              (.leaf [44201, 44203, 44207, 44221, 44249, 44263, 44267, 44269])
              (.leaf [44281, 44293, 44351, 44371, 44381, 44383, 44389, 44449])))
          (.branch 32 44773
            (.branch 16 44647
              (.leaf [44491, 44531, 44533, 44537, 44543, 44587, 44617, 44633])
              (.leaf [44647, 44651, 44687, 44699, 44701, 44729, 44753, 44771]))
            (.branch 16 44939
              (.leaf [44773, 44809, 44839, 44843, 44887, 44893, 44917, 44927])
              (.leaf [44939, 44953, 44959, 44971, 45007, 45013, 45053, 45083]))))))
    (.branch 256 47389
      (.branch 128 46301
        (.branch 64 45659
          (.branch 32 45337
            (.branch 16 45247
              (.leaf [45127, 45137, 45139, 45161, 45179, 45181, 45197, 45233])
              (.leaf [45247, 45259, 45263, 45281, 45289, 45293, 45319, 45329]))
            (.branch 16 45503
              (.leaf [45337, 45341, 45343, 45403, 45439, 45481, 45491, 45497])
              (.leaf [45503, 45523, 45533, 45569, 45587, 45613, 45631, 45641])))
          (.branch 32 45989
            (.branch 16 45827
              (.leaf [45659, 45677, 45691, 45697, 45757, 45763, 45767, 45779])
              (.leaf [45827, 45869, 45887, 45893, 45949, 45959, 45971, 45979]))
            (.branch 16 46171
              (.leaf [45989, 46021, 46027, 46073, 46091, 46103, 46147, 46153])
              (.leaf [46171, 46183, 46187, 46199, 46229, 46237, 46271, 46279]))))
        (.branch 64 46831
          (.branch 32 46567
            (.branch 16 46411
              (.leaf [46301, 46309, 46327, 46337, 46349, 46351, 46381, 46399])
              (.leaf [46411, 46441, 46447, 46451, 46457, 46489, 46507, 46511]))
            (.branch 16 46727
              (.leaf [46567, 46619, 46639, 46643, 46663, 46691, 46703, 46723])
              (.leaf [46727, 46747, 46751, 46769, 46771, 46807, 46817, 46819])))
          (.branch 32 47119
            (.branch 16 46933
              (.leaf [46831, 46853, 46861, 46867, 46877, 46889, 46901, 46919])
              (.leaf [46933, 46957, 46993, 47051, 47057, 47059, 47087, 47111]))
            (.branch 16 47297
              (.leaf [47119, 47129, 47143, 47149, 47189, 47251, 47279, 47287])
              (.leaf [47297, 47303, 47309, 47339, 47351, 47353, 47381, 47387])))))
      (.branch 128 48491
        (.branch 64 47911
          (.branch 32 47681
            (.branch 16 47527
              (.leaf [47389, 47417, 47431, 47459, 47497, 47501, 47507, 47521])
              (.leaf [47527, 47543, 47563, 47569, 47581, 47629, 47653, 47657]))
            (.branch 16 47791
              (.leaf [47681, 47699, 47711, 47713, 47717, 47737, 47777, 47779])
              (.leaf [47791, 47797, 47807, 47809, 47837, 47857, 47881, 47903])))
          (.branch 32 48179
            (.branch 16 47981
              (.leaf [47911, 47917, 47939, 47947, 47951, 47963, 47969, 47977])
              (.leaf [47981, 48017, 48023, 48079, 48091, 48119, 48131, 48157]))
            (.branch 16 48383
              (.leaf [48179, 48187, 48221, 48281, 48311, 48313, 48341, 48371])
              (.leaf [48383, 48407, 48409, 48449, 48463, 48473, 48479, 48481]))))
        (.branch 64 48953
          (.branch 32 48757
            (.branch 16 48611
              (.leaf [48491, 48497, 48523, 48527, 48539, 48571, 48589, 48593])
              (.leaf [48611, 48619, 48623, 48661, 48673, 48679, 48731, 48733]))
            (.branch 16 48821
              (.leaf [48757, 48761, 48779, 48781, 48787, 48799, 48809, 48817])
              (.leaf [48821, 48823, 48847, 48857, 48871, 48889, 48907, 48947])))
          (.branch 32 49177
            (.branch 16 49103
              (.leaf [48953, 48973, 49003, 49033, 49037, 49057, 49069, 49081])
              (.leaf [49103, 49117, 49121, 49123, 49139, 49157, 49169, 49171]))
            (.branch 16 49331
              (.leaf [49177, 49199, 49201, 49253, 49261, 49279, 49297, 49307])
              (.leaf [49331, 49333, 49339, 49363, 49369, 49391, 49393, 49409]))))))

private def sophie : CoreTree :=
  .branch 133 44819
    (.branch 66 42499
      (.branch 33 41851
        (.branch 16 41491
          (.leaf [40939, 41057, 41113, 41131, 41177, 41233, 41281, 41387])
          (.leaf [41491, 41507, 41603, 41611, 41729, 41761, 41771, 41777]))
        (.branch 17 42257
          (.leaf [41851, 41947, 41969, 42017, 42043, 42089, 42139, 42209])
          (.branch 9 42337
            (.leaf [42257, 42283, 42307, 42331])
            (.leaf [42337, 42379, 42451, 42457, 42467]))))
      (.branch 33 43793
        (.branch 16 43003
          (.leaf [42499, 42641, 42643, 42649, 42683, 42793, 42923, 42961])
          (.leaf [43003, 43201, 43283, 43291, 43331, 43457, 43579, 43651]))
        (.branch 17 44483
          (.leaf [43793, 43801, 43867, 44041, 44131, 44257, 44273, 44417])
          (.branch 9 44579
            (.leaf [44483, 44497, 44507, 44563])
            (.leaf [44579, 44641, 44657, 44683, 44777])))))
    (.branch 67 46811
      (.branch 33 45737
        (.branch 16 45361
          (.leaf [44819, 44851, 44867, 44963, 44987, 45121, 45131, 45307])
          (.leaf [45361, 45377, 45427, 45433, 45553, 45667, 45673, 45707]))
        (.branch 17 46219
          (.leaf [45737, 45817, 45833, 45841, 45953, 46049, 46051, 46099])
          (.branch 9 46523
            (.leaf [46219, 46273, 46307, 46499])
            (.leaf [46523, 46601, 46633, 46649, 46681]))))
      (.branch 34 48073
        (.branch 17 47419
          (.leaf [46811, 47017, 47041, 47123, 47137, 47147, 47161, 47363])
          (.branch 9 47609
            (.leaf [47419, 47441, 47491, 47513])
            (.leaf [47609, 47659, 47819, 47843, 48049])))
        (.branch 17 48563
          (.leaf [48073, 48121, 48163, 48193, 48259, 48299, 48337, 48353])
          (.branch 9 49009
            (.leaf [48563, 48649, 48859, 48883])
            (.leaf [49009, 49019, 49043, 49193, 49211])))))

private def witnessRows0 : List (ℕ × Bool × ℕ) :=
  [(40939, false, 67), (41057, true, 23), (41113, true, 2467), (41131, true, 271),
   (41177, true, 157), (41233, true, 23), (41281, true, 157), (41387, false, 5),
   (41491, true, 271), (41507, false, 5), (41603, true, 7), (41611, false, 37),
   (41729, true, 5), (41761, true, 23), (41771, true, 7), (41777, false, 97),
   (41851, false, 443), (41947, false, 5), (41969, true, 5), (42017, false, 193),
   (42043, false, 37), (42089, true, 5), (42139, false, 317), (42209, true, 5)]
private theorem witnessRows0_checked : witnessRows0.all sophieWitnessCheck = true := by
  decide +kernel

private def witnessRows1 : List (ℕ × Bool × ℕ) :=
  [(42257, false, 97), (42283, false, 14221), (42307, false, 5), (42331, false, 37),
   (42337, false, 72577), (42379, true, 73), (42451, true, 73), (42457, true, 67),
   (42467, false, 5), (42499, true, 2593), (42641, true, 23), (42643, false, 13049),
   (42649, true, 5), (42683, true, 7), (42793, false, 433), (42923, true, 7),
   (42961, false, 577), (43003, true, 262657), (43201, true, 421), (43283, true, 7),
   (43291, true, 271), (43331, true, 7), (43457, true, 2267), (43579, false, 47)]
private theorem witnessRows1_checked : witnessRows1.all sophieWitnessCheck = true := by
  decide +kernel

private def witnessRows2 : List (ℕ × Bool × ℕ) :=
  [(43651, true, 271), (43793, true, 23), (43801, false, 433), (43867, false, 5),
   (44041, true, 67), (44131, false, 37), (44257, false, 1153), (44273, false, 97),
   (44417, false, 769), (44483, true, 7), (44497, true, 23), (44507, false, 5),
   (44563, false, 37), (44579, true, 7), (44641, false, 8641), (44657, false, 97),
   (44683, false, 47), (44777, false, 241), (44819, true, 7), (44851, false, 37),
   (44867, false, 5), (44963, true, 7), (44987, false, 5), (45121, true, 223)]
private theorem witnessRows2_checked : witnessRows2.all sophieWitnessCheck = true := by
  decide +kernel

private def witnessRows3 : List (ℕ × Bool × ℕ) :=
  [(45131, true, 7), (45307, false, 5), (45361, true, 67), (45377, true, 23),
   (45427, false, 5), (45433, false, 817777), (45553, true, 23), (45667, false, 5),
   (45673, false, 433), (45707, false, 5), (45737, true, 163), (45817, true, 23),
   (45833, false, 241), (45841, true, 269), (45953, false, 769), (46049, true, 5),
   (46051, true, 73), (46099, true, 10639), (46219, false, 37), (46273, true, 157),
   (46307, false, 5), (46499, true, 7), (46523, true, 7), (46601, true, 23)]
private theorem witnessRows3_checked : witnessRows3.all sophieWitnessCheck = true := by
  decide +kernel

private def witnessRows4 : List (ℕ × Bool × ℕ) :=
  [(46633, false, 433), (46649, true, 5), (46681, true, 67), (46811, true, 7),
   (47017, true, 59), (47041, true, 23), (47123, true, 7), (47137, true, 23),
   (47147, false, 5), (47161, true, 59), (47363, true, 7), (47419, true, 73),
   (47441, false, 97), (47491, true, 73), (47513, true, 103), (47609, true, 5),
   (47659, false, 37), (47819, true, 7), (47843, true, 7), (48049, true, 5),
   (48073, false, 433), (48121, false, 433), (48163, false, 37), (48193, true, 23)]
private theorem witnessRows4_checked : witnessRows4.all sophieWitnessCheck = true := by
  decide +kernel

private def witnessRows5 : List (ℕ × Bool × ℕ) :=
  [(48259, false, 245909), (48299, true, 7), (48337, false, 577), (48353, true, 157),
   (48563, true, 7), (48649, true, 5), (48859, false, 67), (48883, false, 37),
   (49009, true, 5), (49019, true, 7), (49043, true, 7), (49193, false, 241),
   (49211, true, 7)]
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

private theorem direct_matches : direct.toList = divisorRowsPart05.indices :=
  beq_iff_eq.mp (by decide +kernel : (direct.toList == divisorRowsPart05.indices) = true)

private theorem sophie_matches : sophie.toList = witnesses.map Prod.fst :=
  beq_iff_eq.mp (by decide +kernel : (sophie.toList == witnesses.map Prod.fst) = true)

private theorem cover0 : sophieWindowCover 40927 1000 direct sophie = true := by
  decide +kernel

private theorem cover1 : sophieWindowCover 41927 1000 direct sophie = true := by
  decide +kernel

private theorem cover2 : sophieWindowCover 42927 1000 direct sophie = true := by
  decide +kernel

private theorem cover3 : sophieWindowCover 43927 1000 direct sophie = true := by
  decide +kernel

private theorem cover4 : sophieWindowCover 44927 1000 direct sophie = true := by
  decide +kernel

private theorem cover5 : sophieWindowCover 45927 1000 direct sophie = true := by
  decide +kernel

private theorem cover6 : sophieWindowCover 46927 1000 direct sophie = true := by
  decide +kernel

private theorem cover7 : sophieWindowCover 47927 1000 direct sophie = true := by
  decide +kernel

private theorem cover8 : sophieWindowCover 48927 484 direct sophie = true := by
  decide +kernel

private theorem coverThrough1 :
    sophieWindowCover 40927 2000 direct sophie = true :=
  sophie_window_cover_join (middle := 41927) (left := 1000) (right := 1000)
    rfl rfl cover0 cover1

private theorem coverThrough2 :
    sophieWindowCover 40927 3000 direct sophie = true :=
  sophie_window_cover_join (middle := 42927) (left := 2000) (right := 1000)
    rfl rfl coverThrough1 cover2

private theorem coverThrough3 :
    sophieWindowCover 40927 4000 direct sophie = true :=
  sophie_window_cover_join (middle := 43927) (left := 3000) (right := 1000)
    rfl rfl coverThrough2 cover3

private theorem coverThrough4 :
    sophieWindowCover 40927 5000 direct sophie = true :=
  sophie_window_cover_join (middle := 44927) (left := 4000) (right := 1000)
    rfl rfl coverThrough3 cover4

private theorem coverThrough5 :
    sophieWindowCover 40927 6000 direct sophie = true :=
  sophie_window_cover_join (middle := 45927) (left := 5000) (right := 1000)
    rfl rfl coverThrough4 cover5

private theorem coverThrough6 :
    sophieWindowCover 40927 7000 direct sophie = true :=
  sophie_window_cover_join (middle := 46927) (left := 6000) (right := 1000)
    rfl rfl coverThrough5 cover6

private theorem coverThrough7 :
    sophieWindowCover 40927 8000 direct sophie = true :=
  sophie_window_cover_join (middle := 47927) (left := 7000) (right := 1000)
    rfl rfl coverThrough6 cover7

private theorem coverThrough8 :
    sophieWindowCover 40927 8484 direct sophie = true :=
  sophie_window_cover_join (middle := 48927) (left := 8000) (right := 484)
    rfl rfl coverThrough7 cover8

theorem sophie_index_case_part05 {s : ℕ} (hMax : s ≤ 106835)
    (hLo : 40927 ≤ s) (hHi : s < 49411) (hPrime : s.Prime)
    (hMod : s % 8 = 1 ∨ s % 8 = 3) : SophieIndexCase s :=
  sophie_index_case_of_cover (rows := divisorRowsPart05) direct_matches sophie_matches
    witnesses_checked coverThrough8 hMax hLo hHi hPrime hMod

#print axioms sophie_index_case_part05

end OMA.Erdos1052Z11NineTwoBinarySophieCover
