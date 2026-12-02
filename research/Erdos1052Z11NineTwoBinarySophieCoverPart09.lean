import Erdos1052Z11NearBinarySmallDivisorDataPart09
import Erdos1052Z11NineTwoBinarySophieCover

namespace OMA.Erdos1052Z11NineTwoBinarySophieCover

open OMA.Erdos1052Z11NearExactTenSeedCore (CoreTree)
open OMA.Erdos1052Z11NearBinarySmallDivisorData

set_option Elab.async false
set_option maxRecDepth 45000
set_option maxHeartbeats 30000000

private def direct : CoreTree :=
  .branch 512 80599
    (.branch 256 78079
      (.branch 128 76837
        (.branch 64 76283
          (.branch 32 75997
            (.branch 16 75853
              (.leaf [75679, 75689, 75707, 75709, 75721, 75743, 75767, 75797])
              (.leaf [75853, 75883, 75937, 75941, 75967, 75979, 75983, 75991]))
            (.branch 16 76129
              (.leaf [75997, 76003, 76039, 76079, 76081, 76099, 76103, 76123])
              (.leaf [76129, 76157, 76163, 76207, 76213, 76231, 76259, 76261])))
          (.branch 32 76543
            (.branch 16 76471
              (.leaf [76283, 76289, 76343, 76369, 76379, 76387, 76403, 76423])
              (.leaf [76471, 76481, 76487, 76493, 76507, 76511, 76519, 76537]))
            (.branch 16 76697
              (.leaf [76543, 76561, 76579, 76597, 76649, 76651, 76667, 76679])
              (.leaf [76697, 76717, 76733, 76753, 76801, 76819, 76829, 76831]))))
        (.branch 64 77491
          (.branch 32 77201
            (.branch 16 77029
              (.leaf [76837, 76847, 76907, 76919, 76949, 76963, 76991, 77023])
              (.leaf [77029, 77041, 77069, 77081, 77093, 77141, 77171, 77191]))
            (.branch 16 77339
              (.leaf [77201, 77213, 77239, 77261, 77269, 77291, 77317, 77323])
              (.leaf [77339, 77359, 77369, 77417, 77419, 77431, 77471, 77479])))
          (.branch 32 77783
            (.branch 16 77591
              (.leaf [77491, 77513, 77521, 77551, 77557, 77563, 77569, 77587])
              (.leaf [77591, 77611, 77621, 77659, 77681, 77689, 77713, 77747]))
            (.branch 16 77929
              (.leaf [77783, 77797, 77801, 77813, 77849, 77863, 77893, 77899])
              (.leaf [77929, 77933, 77969, 78007, 78031, 78041, 78049, 78059])))))
      (.branch 128 79399
        (.branch 64 78839
          (.branch 32 78487
            (.branch 16 78283
              (.leaf [78079, 78101, 78173, 78179, 78193, 78241, 78259, 78277])
              (.leaf [78283, 78301, 78307, 78367, 78401, 78427, 78439, 78479]))
            (.branch 16 78649
              (.leaf [78487, 78497, 78553, 78577, 78583, 78593, 78607, 78623])
              (.leaf [78649, 78653, 78737, 78779, 78791, 78797, 78803, 78823])))
          (.branch 32 79153
            (.branch 16 78977
              (.leaf [78839, 78877, 78887, 78889, 78901, 78919, 78929, 78941])
              (.leaf [78977, 78979, 79031, 79039, 79063, 79103, 79133, 79139]))
            (.branch 16 79279
              (.leaf [79153, 79159, 79181, 79187, 79201, 79229, 79259, 79273])
              (.leaf [79279, 79301, 79319, 79333, 79349, 79357, 79379, 79397]))))
        (.branch 64 79973
          (.branch 32 79669
            (.branch 16 79549
              (.leaf [79399, 79411, 79423, 79427, 79451, 79481, 79493, 79531])
              (.leaf [79549, 79559, 79601, 79609, 79621, 79627, 79633, 79657]))
            (.branch 16 79843
              (.leaf [79669, 79687, 79691, 79693, 79697, 79769, 79823, 79829])
              (.leaf [79843, 79847, 79861, 79867, 79889, 79903, 79939, 79967])))
          (.branch 32 80273
            (.branch 16 80167
              (.leaf [79973, 79979, 79987, 80051, 80071, 80107, 80111, 80149])
              (.leaf [80167, 80173, 80177, 80209, 80221, 80239, 80251, 80263]))
            (.branch 16 80429
              (.leaf [80273, 80309, 80329, 80341, 80347, 80363, 80369, 80387])
              (.leaf [80429, 80447, 80471, 80473, 80491, 80513, 80527, 80557]))))))
    (.branch 256 82903
      (.branch 128 81707
        (.branch 64 81173
          (.branch 32 80833
            (.branch 16 80687
              (.leaf [80599, 80603, 80611, 80657, 80669, 80671, 80677, 80681])
              (.leaf [80687, 80701, 80749, 80777, 80783, 80789, 80803, 80819]))
            (.branch 16 81013
              (.leaf [80833, 80909, 80917, 80923, 80929, 80933, 80963, 80989])
              (.leaf [81013, 81019, 81041, 81043, 81047, 81071, 81119, 81157])))
          (.branch 32 81409
            (.branch 16 81299
              (.leaf [81173, 81181, 81199, 81203, 81223, 81281, 81283, 81293])
              (.leaf [81299, 81307, 81331, 81343, 81353, 81359, 81371, 81373]))
            (.branch 16 81553
              (.leaf [81409, 81439, 81457, 81509, 81527, 81533, 81547, 81551])
              (.leaf [81553, 81611, 81619, 81637, 81647, 81649, 81677, 81689]))))
        (.branch 64 82339
          (.branch 32 82009
            (.branch 16 81853
              (.leaf [81707, 81727, 81737, 81749, 81769, 81773, 81839, 81847])
              (.leaf [81853, 81899, 81901, 81929, 81937, 81967, 82003, 82007]))
            (.branch 16 82183
              (.leaf [82009, 82037, 82039, 82051, 82067, 82139, 82153, 82163])
              (.leaf [82183, 82207, 82217, 82237, 82241, 82261, 82279, 82307])))
          (.branch 32 82591
            (.branch 16 82493
              (.leaf [82339, 82361, 82393, 82421, 82457, 82463, 82471, 82487])
              (.leaf [82493, 82499, 82507, 82529, 82531, 82549, 82559, 82561]))
            (.branch 16 82757
              (.leaf [82591, 82613, 82619, 82651, 82699, 82721, 82723, 82729])
              (.leaf [82757, 82763, 82781, 82793, 82799, 82811, 82837, 82889])))))
      (.branch 128 84163
        (.branch 64 83477
          (.branch 32 83231
            (.branch 16 83059
              (.leaf [82903, 82913, 82939, 82997, 83003, 83009, 83023, 83047])
              (.leaf [83059, 83077, 83089, 83093, 83137, 83203, 83207, 83227]))
            (.branch 16 83383
              (.leaf [83231, 83233, 83243, 83257, 83267, 83299, 83341, 83357])
              (.leaf [83383, 83401, 83407, 83417, 83431, 83443, 83449, 83471])))
          (.branch 32 83843
            (.branch 16 83663
              (.leaf [83477, 83497, 83537, 83561, 83579, 83591, 83641, 83653])
              (.leaf [83663, 83689, 83701, 83719, 83761, 83773, 83777, 83813]))
            (.branch 16 84011
              (.leaf [83843, 83857, 83869, 83873, 83891, 83933, 83939, 83969])
              (.leaf [84011, 84047, 84059, 84089, 84121, 84131, 84137, 84143]))))
        (.branch 64 84761
          (.branch 32 84431
            (.branch 16 84299
              (.leaf [84163, 84179, 84191, 84199, 84221, 84229, 84239, 84247])
              (.leaf [84299, 84317, 84319, 84349, 84389, 84391, 84401, 84421]))
            (.branch 16 84523
              (.leaf [84431, 84437, 84443, 84463, 84481, 84503, 84509, 84521])
              (.leaf [84523, 84533, 84551, 84559, 84589, 84629, 84631, 84649])))
          (.branch 32 85061
            (.branch 16 84947
              (.leaf [84761, 84787, 84793, 84809, 84857, 84859, 84913, 84919])
              (.leaf [84947, 84961, 84967, 84979, 85009, 85021, 85027, 85049]))
            (.branch 16 85201
              (.leaf [85061, 85081, 85087, 85103, 85109, 85133, 85147, 85199])
              (.leaf [85201, 85213, 85229, 85247, 85297, 85303, 85331, 85333]))))))

private def sophie : CoreTree :=
  .branch 171 80627
    (.branch 85 78139
      (.branch 42 77003
        (.branch 21 76243
          (.branch 10 75913
            (.leaf [75683, 75731, 75787, 75793, 75833])
            (.leaf [75913, 75931, 76001, 76091, 76147]))
          (.branch 11 76771
            (.leaf [76243, 76249, 76441, 76603, 76673])
            (.leaf [76771, 76777, 76873, 76883, 76913, 76961])))
        (.branch 21 77617
          (.branch 10 77249
            (.leaf [77003, 77017, 77137, 77153, 77243])
            (.leaf [77249, 77267, 77347, 77377, 77489]))
          (.branch 11 77761
            (.leaf [77617, 77641, 77699, 77723, 77731])
            (.leaf [77761, 77867, 77977, 78017, 78121, 78137]))))
      (.branch 43 79241
        (.branch 21 78691
          (.branch 10 78467
            (.leaf [78139, 78163, 78203, 78233, 78347])
            (.leaf [78467, 78539, 78569, 78571, 78643]))
          (.branch 11 78787
            (.leaf [78691, 78697, 78707, 78713, 78721])
            (.leaf [78787, 78809, 78857, 79043, 79147, 79193])))
        (.branch 22 79811
          (.branch 11 79537
            (.leaf [79241, 79283, 79337, 79393, 79433])
            (.leaf [79537, 79561, 79579, 79699, 79777, 79801]))
          (.branch 11 80147
            (.leaf [79811, 79817, 79841, 79873, 79907])
            (.leaf [80147, 80153, 80233, 80449, 80489, 80537])))))
    (.branch 86 82787
      (.branch 43 81563
        (.branch 21 80897
          (.branch 10 80747
            (.leaf [80627, 80651, 80683, 80713, 80737])
            (.leaf [80747, 80761, 80779, 80809, 80849]))
          (.branch 11 81083
            (.leaf [80897, 80953, 81001, 81017, 81049])
            (.leaf [81083, 81097, 81131, 81163, 81233, 81401])))
        (.branch 22 82171
          (.branch 11 81883
            (.leaf [81563, 81569, 81667, 81761, 81817])
            (.leaf [81883, 81931, 81953, 81971, 82073, 82129]))
          (.branch 11 82483
            (.leaf [82171, 82193, 82219, 82267, 82387])
            (.leaf [82483, 82571, 82601, 82609, 82633, 82657]))))
      (.branch 43 84347
        (.branch 21 83609
          (.branch 10 83219
            (.leaf [82787, 82883, 82891, 82963, 83177])
            (.leaf [83219, 83273, 83339, 83459, 83563]))
          (.branch 11 83987
            (.leaf [83609, 83617, 83737, 83833, 83921])
            (.leaf [83987, 84017, 84067, 84211, 84307, 84313])))
        (.branch 22 84731
          (.branch 11 84499
            (.leaf [84347, 84377, 84449, 84457, 84467])
            (.leaf [84499, 84659, 84673, 84691, 84697, 84713]))
          (.branch 11 85091
            (.leaf [84731, 84737, 84811, 84827, 84977])
            (.leaf [85091, 85121, 85193, 85243, 85259, 85313])))))

private def witnessRows0 : List (ℕ × Bool × ℕ) :=
  [(75683, true, 7), (75731, true, 7), (75787, false, 5), (75793, false, 577),
   (75833, false, 241), (75913, true, 23), (75931, true, 73), (76001, true, 23),
   (76091, true, 7), (76147, false, 5), (76243, false, 37), (76249, true, 5),
   (76441, true, 23), (76603, false, 37), (76673, false, 769), (76771, false, 59),
   (76777, true, 67), (76873, true, 23), (76883, true, 7), (76913, false, 97),
   (76961, true, 23), (77003, true, 7), (77017, false, 433), (77137, true, 23)]
private theorem witnessRows0_checked : witnessRows0.all sophieWitnessCheck = true := by
  decide +kernel

private def witnessRows1 : List (ℕ × Bool × ℕ) :=
  [(77153, false, 193), (77243, true, 7), (77249, true, 5), (77267, false, 5),
   (77347, false, 5), (77377, false, 3457), (77489, true, 5), (77617, false, 42337),
   (77641, true, 59), (77699, true, 7), (77723, true, 7), (77731, true, 73),
   (77761, true, 23), (77867, false, 5), (77977, true, 223), (78017, true, 23),
   (78121, true, 1277), (78137, true, 163), (78139, false, 71), (78163, false, 59),
   (78203, true, 7), (78233, false, 241), (78347, false, 5), (78467, false, 5)]
private theorem witnessRows1_checked : witnessRows1.all sophieWitnessCheck = true := by
  decide +kernel

private def witnessRows2 : List (ℕ × Bool × ℕ) :=
  [(78539, true, 7), (78569, true, 5), (78571, true, 487), (78643, true, 13879),
   (78691, false, 37), (78697, false, 33975937), (78707, false, 5), (78713, true, 59),
   (78721, true, 23), (78787, false, 5), (78809, true, 5), (78857, false, 241),
   (79043, true, 7), (79147, false, 5), (79193, false, 241), (79241, true, 157),
   (79283, true, 7), (79337, true, 23), (79393, false, 1153), (79433, true, 23),
   (79537, false, 577), (79561, false, 2161), (79579, false, 449), (79699, false, 37)]
private theorem witnessRows2_checked : witnessRows2.all sophieWitnessCheck = true := by
  decide +kernel

private def witnessRows3 : List (ℕ × Bool × ℕ) :=
  [(79777, true, 23), (79801, false, 433), (79811, true, 7), (79817, false, 241),
   (79841, false, 193), (79873, true, 23), (79907, false, 5), (80147, false, 5),
   (80153, true, 103), (80233, false, 433), (80449, true, 5), (80489, true, 5),
   (80537, false, 241), (80627, false, 5), (80651, true, 7), (80683, true, 73),
   (80713, true, 4596079), (80737, true, 67), (80747, false, 5), (80761, false, 433),
   (80779, false, 37), (80809, true, 5), (80849, true, 5), (80897, true, 661)]
private theorem witnessRows3_checked : witnessRows3.all sophieWitnessCheck = true := by
  decide +kernel

private def witnessRows4 : List (ℕ × Bool × ℕ) :=
  [(80953, true, 379), (81001, true, 67), (81017, true, 23), (81049, true, 5),
   (81083, true, 7), (81097, true, 23), (81131, true, 7), (81163, false, 1699),
   (81233, false, 97), (81401, false, 241), (81563, true, 7), (81569, true, 5),
   (81667, false, 5), (81761, false, 193), (81817, true, 59), (81883, true, 262657),
   (81931, false, 37), (81953, false, 193), (81971, true, 7), (82073, true, 23),
   (82129, true, 5), (82171, true, 271), (82193, true, 59), (82219, false, 37)]
private theorem witnessRows4_checked : witnessRows4.all sophieWitnessCheck = true := by
  decide +kernel

private def witnessRows5 : List (ℕ × Bool × ℕ) :=
  [(82267, false, 5), (82387, false, 5), (82483, false, 59), (82571, true, 7),
   (82601, true, 23), (82609, true, 5), (82633, false, 433), (82657, true, 59),
   (82787, false, 5), (82883, true, 7), (82891, false, 1291), (82963, false, 23279),
   (83177, false, 241), (83219, true, 7), (83273, false, 241), (83339, true, 7),
   (83459, true, 7), (83563, true, 73), (83609, true, 5), (83617, false, 1153),
   (83737, true, 23), (83833, true, 23), (83921, true, 23), (83987, false, 5)]
private theorem witnessRows5_checked : witnessRows5.all sophieWitnessCheck = true := by
  decide +kernel

private def witnessRows6 : List (ℕ × Bool × ℕ) :=
  [(84017, false, 97), (84067, false, 5), (84211, true, 73), (84307, false, 5),
   (84313, true, 8542873), (84347, false, 5), (84377, false, 241), (84449, true, 5),
   (84457, false, 1297), (84467, false, 5), (84499, false, 67), (84659, true, 7),
   (84673, true, 24407), (84691, true, 271), (84697, true, 67), (84713, true, 23),
   (84731, true, 7), (84737, false, 212517889), (84811, false, 37), (84827, false, 5),
   (84977, true, 23), (85091, true, 7), (85121, false, 769), (85193, false, 241)]
private theorem witnessRows6_checked : witnessRows6.all sophieWitnessCheck = true := by
  decide +kernel

private def witnessRows7 : List (ℕ × Bool × ℕ) :=
  [(85243, false, 37), (85259, true, 7), (85313, true, 8461039)]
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

private theorem direct_matches : direct.toList = divisorRowsPart09.indices :=
  beq_iff_eq.mp (by decide +kernel : (direct.toList == divisorRowsPart09.indices) = true)

private theorem sophie_matches : sophie.toList = witnesses.map Prod.fst :=
  beq_iff_eq.mp (by decide +kernel : (sophie.toList == witnesses.map Prod.fst) = true)

private theorem cover0 : sophieWindowCover 75679 1000 direct sophie = true := by
  decide +kernel

private theorem cover1 : sophieWindowCover 76679 1000 direct sophie = true := by
  decide +kernel

private theorem cover2 : sophieWindowCover 77679 1000 direct sophie = true := by
  decide +kernel

private theorem cover3 : sophieWindowCover 78679 1000 direct sophie = true := by
  decide +kernel

private theorem cover4 : sophieWindowCover 79679 1000 direct sophie = true := by
  decide +kernel

private theorem cover5 : sophieWindowCover 80679 1000 direct sophie = true := by
  decide +kernel

private theorem cover6 : sophieWindowCover 81679 1000 direct sophie = true := by
  decide +kernel

private theorem cover7 : sophieWindowCover 82679 1000 direct sophie = true := by
  decide +kernel

private theorem cover8 : sophieWindowCover 83679 1000 direct sophie = true := by
  decide +kernel

private theorem cover9 : sophieWindowCover 84679 682 direct sophie = true := by
  decide +kernel

private theorem coverThrough1 :
    sophieWindowCover 75679 2000 direct sophie = true :=
  sophie_window_cover_join (middle := 76679) (left := 1000) (right := 1000)
    rfl rfl cover0 cover1

private theorem coverThrough2 :
    sophieWindowCover 75679 3000 direct sophie = true :=
  sophie_window_cover_join (middle := 77679) (left := 2000) (right := 1000)
    rfl rfl coverThrough1 cover2

private theorem coverThrough3 :
    sophieWindowCover 75679 4000 direct sophie = true :=
  sophie_window_cover_join (middle := 78679) (left := 3000) (right := 1000)
    rfl rfl coverThrough2 cover3

private theorem coverThrough4 :
    sophieWindowCover 75679 5000 direct sophie = true :=
  sophie_window_cover_join (middle := 79679) (left := 4000) (right := 1000)
    rfl rfl coverThrough3 cover4

private theorem coverThrough5 :
    sophieWindowCover 75679 6000 direct sophie = true :=
  sophie_window_cover_join (middle := 80679) (left := 5000) (right := 1000)
    rfl rfl coverThrough4 cover5

private theorem coverThrough6 :
    sophieWindowCover 75679 7000 direct sophie = true :=
  sophie_window_cover_join (middle := 81679) (left := 6000) (right := 1000)
    rfl rfl coverThrough5 cover6

private theorem coverThrough7 :
    sophieWindowCover 75679 8000 direct sophie = true :=
  sophie_window_cover_join (middle := 82679) (left := 7000) (right := 1000)
    rfl rfl coverThrough6 cover7

private theorem coverThrough8 :
    sophieWindowCover 75679 9000 direct sophie = true :=
  sophie_window_cover_join (middle := 83679) (left := 8000) (right := 1000)
    rfl rfl coverThrough7 cover8

private theorem coverThrough9 :
    sophieWindowCover 75679 9682 direct sophie = true :=
  sophie_window_cover_join (middle := 84679) (left := 9000) (right := 682)
    rfl rfl coverThrough8 cover9

theorem sophie_index_case_part09 {s : ℕ} (hMax : s ≤ 106835)
    (hLo : 75679 ≤ s) (hHi : s < 85361) (hPrime : s.Prime)
    (hMod : s % 8 = 1 ∨ s % 8 = 3) : SophieIndexCase s :=
  sophie_index_case_of_cover (rows := divisorRowsPart09) direct_matches sophie_matches
    witnesses_checked coverThrough9 hMax hLo hHi hPrime hMod

#print axioms sophie_index_case_part09

end OMA.Erdos1052Z11NineTwoBinarySophieCover
