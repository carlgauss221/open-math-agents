import Erdos1052Z11NearBinarySmallDivisorDataPart07
import Erdos1052Z11NineTwoBinarySophieCover

namespace OMA.Erdos1052Z11NineTwoBinarySophieCover

open OMA.Erdos1052Z11NearExactTenSeedCore (CoreTree)
open OMA.Erdos1052Z11NearBinarySmallDivisorData

set_option Elab.async false
set_option maxRecDepth 45000
set_option maxHeartbeats 30000000

private def direct : CoreTree :=
  .branch 512 62659
    (.branch 256 60527
      (.branch 128 59377
        (.branch 64 58907
          (.branch 32 58601
            (.branch 16 58453
              (.leaf [58367, 58369, 58379, 58391, 58403, 58417, 58427, 58439])
              (.leaf [58453, 58481, 58511, 58537, 58543, 58549, 58573, 58579]))
            (.branch 16 58727
              (.leaf [58601, 58613, 58657, 58661, 58687, 58693, 58699, 58711])
              (.leaf [58727, 58741, 58763, 58771, 58787, 58831, 58889, 58901])))
          (.branch 32 59119
            (.branch 16 59023
              (.leaf [58907, 58913, 58921, 58943, 58963, 58967, 58979, 58991])
              (.leaf [59023, 59051, 59063, 59069, 59077, 59083, 59093, 59107]))
            (.branch 16 59233
              (.leaf [59119, 59141, 59159, 59167, 59183, 59197, 59209, 59219])
              (.leaf [59233, 59239, 59243, 59263, 59341, 59351, 59357, 59369]))))
        (.branch 64 60017
          (.branch 32 59663
            (.branch 16 59539
              (.leaf [59377, 59399, 59419, 59441, 59447, 59497, 59509, 59513])
              (.leaf [59539, 59557, 59561, 59567, 59617, 59621, 59627, 59659]))
            (.branch 16 59809
              (.leaf [59663, 59693, 59699, 59707, 59729, 59743, 59747, 59791])
              (.leaf [59809, 59833, 59863, 59879, 59887, 59929, 59957, 59999])))
          (.branch 32 60217
            (.branch 16 60127
              (.leaf [60017, 60029, 60037, 60041, 60083, 60089, 60091, 60101])
              (.leaf [60127, 60133, 60139, 60149, 60161, 60167, 60169, 60209]))
            (.branch 16 60383
              (.leaf [60217, 60223, 60251, 60259, 60271, 60293, 60317, 60353])
              (.leaf [60383, 60397, 60413, 60427, 60443, 60457, 60493, 60497])))))
      (.branch 128 61547
        (.branch 64 61057
          (.branch 32 60737
            (.branch 16 60647
              (.leaf [60527, 60539, 60589, 60601, 60607, 60611, 60617, 60631])
              (.leaf [60647, 60649, 60659, 60661, 60689, 60703, 60719, 60733]))
            (.branch 16 60859
              (.leaf [60737, 60757, 60761, 60763, 60773, 60779, 60811, 60821])
              (.leaf [60859, 60869, 60899, 60943, 60961, 61027, 61031, 61051])))
          (.branch 32 61363
            (.branch 16 61253
              (.leaf [61057, 61091, 61099, 61129, 61151, 61169, 61211, 61223])
              (.leaf [61253, 61261, 61283, 61291, 61297, 61331, 61333, 61339]))
            (.branch 16 61469
              (.leaf [61363, 61379, 61381, 61403, 61409, 61417, 61441, 61463])
              (.leaf [61469, 61471, 61483, 61493, 61507, 61511, 61519, 61543]))))
        (.branch 64 62057
          (.branch 32 61813
            (.branch 16 61667
              (.leaf [61547, 61553, 61583, 61627, 61631, 61643, 61651, 61657])
              (.leaf [61667, 61673, 61681, 61687, 61717, 61723, 61751, 61757]))
            (.branch 16 61949
              (.leaf [61813, 61819, 61843, 61861, 61871, 61879, 61909, 61927])
              (.leaf [61949, 61987, 61991, 62003, 62011, 62039, 62047, 62053])))
          (.branch 32 62383
            (.branch 16 62207
              (.leaf [62057, 62081, 62119, 62137, 62141, 62143, 62189, 62201])
              (.leaf [62207, 62213, 62219, 62233, 62273, 62297, 62303, 62347]))
            (.branch 16 62563
              (.leaf [62383, 62417, 62423, 62483, 62497, 62501, 62507, 62539])
              (.leaf [62563, 62591, 62597, 62603, 62617, 62627, 62633, 62639]))))))
    (.branch 256 64793
      (.branch 128 63697
        (.branch 64 63281
          (.branch 32 62939
            (.branch 16 62801
              (.leaf [62659, 62687, 62701, 62723, 62731, 62753, 62761, 62773])
              (.leaf [62801, 62819, 62827, 62861, 62869, 62897, 62903, 62927]))
            (.branch 16 63097
              (.leaf [62939, 62983, 62989, 63029, 63031, 63059, 63067, 63073])
              (.leaf [63097, 63113, 63127, 63131, 63179, 63199, 63241, 63277])))
          (.branch 32 63463
            (.branch 16 63353
              (.leaf [63281, 63299, 63311, 63313, 63317, 63331, 63337, 63347])
              (.leaf [63353, 63361, 63367, 63377, 63389, 63391, 63409, 63419]))
            (.branch 16 63589
              (.leaf [63463, 63473, 63487, 63499, 63527, 63533, 63541, 63577])
              (.leaf [63589, 63599, 63617, 63647, 63667, 63671, 63689, 63691]))))
        (.branch 64 64171
          (.branch 32 63913
            (.branch 16 63773
              (.leaf [63697, 63703, 63709, 63719, 63727, 63737, 63743, 63761])
              (.leaf [63773, 63781, 63793, 63799, 63839, 63853, 63863, 63901]))
            (.branch 16 64067
              (.leaf [63913, 63949, 63977, 63997, 64013, 64019, 64033, 64063])
              (.leaf [64067, 64081, 64091, 64109, 64123, 64151, 64153, 64157])))
          (.branch 32 64499
            (.branch 16 64381
              (.leaf [64171, 64189, 64217, 64237, 64279, 64301, 64303, 64333])
              (.leaf [64381, 64403, 64433, 64439, 64451, 64453, 64483, 64489]))
            (.branch 16 64621
              (.leaf [64499, 64553, 64567, 64577, 64579, 64601, 64609, 64613])
              (.leaf [64621, 64661, 64663, 64709, 64717, 64763, 64781, 64783])))))
      (.branch 128 65719
        (.branch 64 65287
          (.branch 32 65071
            (.branch 16 64919
              (.leaf [64793, 64811, 64817, 64849, 64853, 64879, 64891, 64901])
              (.leaf [64919, 64927, 64951, 64997, 65003, 65011, 65029, 65053]))
            (.branch 16 65167
              (.leaf [65071, 65089, 65099, 65101, 65111, 65119, 65123, 65147])
              (.leaf [65167, 65171, 65179, 65203, 65213, 65257, 65267, 65269])))
          (.branch 32 65579
            (.branch 16 65413
              (.leaf [65287, 65293, 65309, 65323, 65353, 65357, 65371, 65393])
              (.leaf [65413, 65447, 65449, 65479, 65519, 65537, 65557, 65563]))
            (.branch 16 65657
              (.leaf [65579, 65581, 65587, 65599, 65617, 65629, 65647, 65651])
              (.leaf [65657, 65677, 65687, 65699, 65701, 65707, 65713, 65717]))))
        (.branch 64 66373
          (.branch 32 66029
            (.branch 16 65851
              (.leaf [65719, 65729, 65731, 65761, 65809, 65831, 65839, 65843])
              (.leaf [65851, 65867, 65881, 65899, 65921, 65929, 65981, 65983]))
            (.branch 16 66109
              (.leaf [66029, 66037, 66041, 66067, 66071, 66083, 66089, 66103])
              (.leaf [66109, 66137, 66173, 66179, 66293, 66301, 66359, 66361])))
          (.branch 32 66587
            (.branch 16 66467
              (.leaf [66373, 66377, 66383, 66403, 66413, 66431, 66457, 66463])
              (.leaf [66467, 66491, 66523, 66529, 66533, 66541, 66553, 66571]))
            (.branch 16 66797
              (.leaf [66587, 66593, 66617, 66653, 66713, 66733, 66739, 66763])
              (.leaf [66797, 66809, 66841, 66851, 66853, 66863, 66883, 66889]))))))

private def sophie : CoreTree :=
  .branch 120 62473
    (.branch 60 60331
      (.branch 30 59417
        (.branch 15 59009
          (.leaf [58393, 58411, 58441, 58451, 58603, 58897, 58937])
          (.leaf [59009, 59011, 59113, 59123, 59273, 59281, 59387, 59393]))
        (.branch 15 59753
          (.leaf [59417, 59443, 59467, 59473, 59611, 59651, 59723])
          (.leaf [59753, 59771, 59779, 59921, 59971, 60107, 60257, 60289])))
      (.branch 30 61603
        (.branch 15 60923
          (.leaf [60331, 60337, 60449, 60521, 60793, 60889, 60913])
          (.leaf [60923, 60937, 60953, 61001, 61043, 61121, 61153, 61561]))
        (.branch 15 62129
          (.leaf [61603, 61609, 61729, 61961, 61979, 62017, 62099])
          (.leaf [62129, 62131, 62171, 62299, 62323, 62401, 62459, 62467]))))
    (.branch 60 64747
      (.branch 30 63611
        (.branch 15 62971
          (.leaf [62473, 62683, 62851, 62873, 62921, 62929, 62969])
          (.leaf [62971, 62987, 63211, 63443, 63467, 63521, 63587, 63601]))
        (.branch 15 63907
          (.leaf [63611, 63649, 63659, 63803, 63809, 63841, 63857])
          (.leaf [63907, 63929, 64187, 64283, 64513, 64627, 64633, 64667])))
      (.branch 30 65963
        (.branch 15 65419
          (.leaf [64747, 64921, 64937, 64969, 65027, 65033, 65129])
          (.leaf [65419, 65497, 65521, 65539, 65609, 65633, 65777, 65827]))
        (.branch 15 66449
          (.leaf [65963, 65993, 66107, 66161, 66169, 66337, 66347])
          (.leaf [66449, 66499, 66569, 66601, 66643, 66683, 66697, 66721]))))

private def witnessRows0 : List (ℕ × Bool × ℕ) :=
  [(58393, true, 23), (58411, true, 271), (58441, true, 157), (58451, true, 7),
   (58603, false, 37), (58897, true, 28371073), (58937, true, 103), (59009, true, 5),
   (59011, true, 73), (59113, false, 33975937), (59123, true, 7), (59273, true, 23),
   (59281, true, 23), (59387, false, 5), (59393, false, 12289), (59417, false, 241),
   (59443, true, 73), (59467, false, 5), (59473, true, 311), (59611, false, 37),
   (59651, true, 7), (59723, true, 7), (59753, true, 103), (59771, true, 7)]
private theorem witnessRows0_checked : witnessRows0.all sophieWitnessCheck = true := by
  decide +kernel

private def witnessRows1 : List (ℕ × Bool × ℕ) :=
  [(59779, true, 39367), (59921, true, 59), (59971, false, 37), (60107, false, 5),
   (60257, false, 193), (60289, true, 5), (60331, false, 37), (60337, true, 23),
   (60449, true, 5), (60521, true, 157), (60793, false, 433), (60889, true, 5),
   (60913, true, 116329), (60923, true, 7), (60937, true, 59), (60953, true, 23),
   (61001, false, 241), (61043, true, 7), (61121, true, 23), (61153, false, 1153),
   (61561, true, 23), (61603, false, 59), (61609, true, 5), (61729, true, 5)]
private theorem witnessRows1_checked : witnessRows1.all sophieWitnessCheck = true := by
  decide +kernel

private def witnessRows2 : List (ℕ × Bool × ℕ) :=
  [(61961, false, 241), (61979, true, 7), (62017, false, 3457), (62099, true, 7),
   (62129, true, 5), (62131, false, 37), (62171, true, 7), (62299, false, 59),
   (62323, false, 67), (62401, false, 3457), (62459, true, 7), (62467, false, 5),
   (62473, true, 59), (62683, true, 73), (62851, false, 37), (62873, false, 241),
   (62921, false, 241), (62929, true, 5), (62969, true, 5), (62971, true, 73),
   (62987, false, 5), (63211, false, 37), (63443, true, 7), (63467, false, 5)]
private theorem witnessRows2_checked : witnessRows2.all sophieWitnessCheck = true := by
  decide +kernel

private def witnessRows3 : List (ℕ × Bool × ℕ) :=
  [(63521, false, 193), (63587, false, 5), (63601, false, 577), (63611, true, 7),
   (63649, true, 5), (63659, true, 7), (63803, true, 7), (63809, true, 5),
   (63841, true, 67), (63857, true, 23), (63907, false, 5), (63929, true, 5),
   (64187, false, 5), (64283, true, 7), (64513, false, 1161217), (64627, false, 5),
   (64633, true, 67), (64667, false, 5), (64747, false, 5), (64921, false, 433),
   (64937, false, 241), (64969, true, 5), (65027, false, 5), (65033, false, 241)]
private theorem witnessRows3_checked : witnessRows3.all sophieWitnessCheck = true := by
  decide +kernel

private def witnessRows4 : List (ℕ × Bool × ℕ) :=
  [(65129, true, 5), (65419, true, 73), (65497, false, 433), (65521, true, 23),
   (65539, false, 71), (65609, true, 5), (65633, false, 193), (65777, false, 97),
   (65827, false, 5), (65963, true, 7), (65993, false, 241), (66107, false, 5),
   (66161, false, 97), (66169, true, 5), (66337, false, 1153), (66347, false, 5),
   (66449, true, 5), (66499, true, 73), (66569, true, 5), (66601, false, 2161),
   (66643, true, 73), (66683, true, 7), (66697, false, 433), (66721, true, 421)]
private theorem witnessRows4_checked : witnessRows4.all sophieWitnessCheck = true := by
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

private def witnesses : List (ℕ × Bool × ℕ) :=
  witnessRows0 ++ witnessRows1 ++ witnessRows2 ++ witnessRows3 ++ witnessRows4

private theorem witnesses_checked : witnesses.all sophieWitnessCheck = true :=
  witnessThrough4_checked

private theorem direct_matches : direct.toList = divisorRowsPart07.indices :=
  beq_iff_eq.mp (by decide +kernel : (direct.toList == divisorRowsPart07.indices) = true)

private theorem sophie_matches : sophie.toList = witnesses.map Prod.fst :=
  beq_iff_eq.mp (by decide +kernel : (sophie.toList == witnesses.map Prod.fst) = true)

private theorem cover0 : sophieWindowCover 58367 1000 direct sophie = true := by
  decide +kernel

private theorem cover1 : sophieWindowCover 59367 1000 direct sophie = true := by
  decide +kernel

private theorem cover2 : sophieWindowCover 60367 1000 direct sophie = true := by
  decide +kernel

private theorem cover3 : sophieWindowCover 61367 1000 direct sophie = true := by
  decide +kernel

private theorem cover4 : sophieWindowCover 62367 1000 direct sophie = true := by
  decide +kernel

private theorem cover5 : sophieWindowCover 63367 1000 direct sophie = true := by
  decide +kernel

private theorem cover6 : sophieWindowCover 64367 1000 direct sophie = true := by
  decide +kernel

private theorem cover7 : sophieWindowCover 65367 1000 direct sophie = true := by
  decide +kernel

private theorem cover8 : sophieWindowCover 66367 552 direct sophie = true := by
  decide +kernel

private theorem coverThrough1 :
    sophieWindowCover 58367 2000 direct sophie = true :=
  sophie_window_cover_join (middle := 59367) (left := 1000) (right := 1000)
    rfl rfl cover0 cover1

private theorem coverThrough2 :
    sophieWindowCover 58367 3000 direct sophie = true :=
  sophie_window_cover_join (middle := 60367) (left := 2000) (right := 1000)
    rfl rfl coverThrough1 cover2

private theorem coverThrough3 :
    sophieWindowCover 58367 4000 direct sophie = true :=
  sophie_window_cover_join (middle := 61367) (left := 3000) (right := 1000)
    rfl rfl coverThrough2 cover3

private theorem coverThrough4 :
    sophieWindowCover 58367 5000 direct sophie = true :=
  sophie_window_cover_join (middle := 62367) (left := 4000) (right := 1000)
    rfl rfl coverThrough3 cover4

private theorem coverThrough5 :
    sophieWindowCover 58367 6000 direct sophie = true :=
  sophie_window_cover_join (middle := 63367) (left := 5000) (right := 1000)
    rfl rfl coverThrough4 cover5

private theorem coverThrough6 :
    sophieWindowCover 58367 7000 direct sophie = true :=
  sophie_window_cover_join (middle := 64367) (left := 6000) (right := 1000)
    rfl rfl coverThrough5 cover6

private theorem coverThrough7 :
    sophieWindowCover 58367 8000 direct sophie = true :=
  sophie_window_cover_join (middle := 65367) (left := 7000) (right := 1000)
    rfl rfl coverThrough6 cover7

private theorem coverThrough8 :
    sophieWindowCover 58367 8552 direct sophie = true :=
  sophie_window_cover_join (middle := 66367) (left := 8000) (right := 552)
    rfl rfl coverThrough7 cover8

theorem sophie_index_case_part07 {s : ℕ} (hMax : s ≤ 106835)
    (hLo : 58367 ≤ s) (hHi : s < 66919) (hPrime : s.Prime)
    (hMod : s % 8 = 1 ∨ s % 8 = 3) : SophieIndexCase s :=
  sophie_index_case_of_cover (rows := divisorRowsPart07) direct_matches sophie_matches
    witnesses_checked coverThrough8 hMax hLo hHi hPrime hMod

#print axioms sophie_index_case_part07

end OMA.Erdos1052Z11NineTwoBinarySophieCover
