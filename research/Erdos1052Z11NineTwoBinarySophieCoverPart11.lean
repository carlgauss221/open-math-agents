import Erdos1052Z11NearBinarySmallDivisorDataPart11
import Erdos1052Z11NineTwoBinarySophieCover

namespace OMA.Erdos1052Z11NineTwoBinarySophieCover

open OMA.Erdos1052Z11NearExactTenSeedCore (CoreTree)
open OMA.Erdos1052Z11NearBinarySmallDivisorData

set_option Elab.async false
set_option maxRecDepth 45000
set_option maxHeartbeats 30000000

private def direct : CoreTree :=
  .branch 512 99907
    (.branch 256 97651
      (.branch 128 96281
        (.branch 64 95707
          (.branch 32 95419
            (.branch 16 95261
              (.leaf [95101, 95107, 95111, 95131, 95219, 95231, 95239, 95257])
              (.leaf [95261, 95267, 95279, 95311, 95327, 95383, 95401, 95413]))
            (.branch 16 95527
              (.leaf [95419, 95441, 95461, 95467, 95471, 95479, 95483, 95507])
              (.leaf [95527, 95531, 95539, 95603, 95617, 95621, 95633, 95701])))
          (.branch 32 96017
            (.branch 16 95881
              (.leaf [95707, 95737, 95791, 95801, 95819, 95857, 95869, 95873])
              (.leaf [95881, 95923, 95929, 95947, 95957, 95959, 95989, 96001]))
            (.branch 16 96167
              (.leaf [96017, 96043, 96053, 96059, 96079, 96097, 96149, 96157])
              (.leaf [96167, 96179, 96199, 96211, 96221, 96259, 96263, 96269]))))
        (.branch 64 97081
          (.branch 32 96779
            (.branch 16 96557
              (.leaf [96281, 96289, 96331, 96443, 96457, 96469, 96479, 96517])
              (.leaf [96557, 96587, 96667, 96697, 96731, 96737, 96749, 96769]))
            (.branch 16 96911
              (.leaf [96779, 96799, 96823, 96827, 96847, 96851, 96857, 96893])
              (.leaf [96911, 96931, 96973, 96979, 97001, 97007, 97039, 97073])))
          (.branch 32 97429
            (.branch 16 97231
              (.leaf [97081, 97103, 97117, 97127, 97151, 97169, 97171, 97213])
              (.leaf [97231, 97283, 97301, 97327, 97381, 97387, 97397, 97423]))
            (.branch 16 97549
              (.leaf [97429, 97441, 97459, 97499, 97501, 97511, 97523, 97547])
              (.leaf [97549, 97553, 97577, 97583, 97607, 97609, 97613, 97649])))))
      (.branch 128 98899
        (.branch 64 98321
          (.branch 32 98011
            (.branch 16 97859
              (.leaf [97651, 97687, 97711, 97729, 97787, 97841, 97843, 97849])
              (.leaf [97859, 97883, 97919, 97931, 97943, 97961, 97967, 97973]))
            (.branch 16 98143
              (.leaf [98011, 98017, 98041, 98047, 98057, 98081, 98123, 98129])
              (.leaf [98143, 98179, 98227, 98251, 98257, 98269, 98297, 98299])))
          (.branch 32 98627
            (.branch 16 98459
              (.leaf [98321, 98327, 98369, 98389, 98407, 98411, 98419, 98429])
              (.leaf [98459, 98473, 98479, 98519, 98533, 98561, 98563, 98597]))
            (.branch 16 98807
              (.leaf [98627, 98639, 98641, 98689, 98711, 98729, 98773, 98801])
              (.leaf [98807, 98809, 98837, 98849, 98867, 98869, 98893, 98897]))))
        (.branch 64 99377
          (.branch 32 99133
            (.branch 16 98999
              (.leaf [98899, 98909, 98911, 98927, 98939, 98953, 98963, 98993])
              (.leaf [98999, 99041, 99053, 99083, 99103, 99109, 99119, 99131]))
            (.branch 16 99257
              (.leaf [99133, 99137, 99173, 99181, 99191, 99223, 99233, 99251])
              (.leaf [99257, 99259, 99277, 99289, 99317, 99347, 99367, 99371])))
          (.branch 32 99667
            (.branch 16 99527
              (.leaf [99377, 99391, 99397, 99409, 99431, 99439, 99469, 99497])
              (.leaf [99527, 99529, 99551, 99563, 99571, 99607, 99611, 99623]))
            (.branch 16 99793
              (.leaf [99667, 99679, 99707, 99719, 99721, 99733, 99761, 99787])
              (.leaf [99793, 99809, 99823, 99829, 99839, 99859, 99871, 99901]))))))
    (.branch 256 102229
      (.branch 128 101183
        (.branch 64 100549
          (.branch 32 100267
            (.branch 16 100109
              (.leaf [99907, 99923, 99929, 99971, 99991, 100019, 100057, 100069])
              (.leaf [100109, 100153, 100169, 100183, 100189, 100193, 100213, 100237]))
            (.branch 16 100417
              (.leaf [100267, 100271, 100279, 100291, 100333, 100363, 100379, 100411])
              (.leaf [100417, 100459, 100469, 100493, 100501, 100517, 100519, 100537])))
          (.branch 32 100937
            (.branch 16 100699
              (.leaf [100549, 100559, 100591, 100621, 100649, 100669, 100673, 100693])
              (.leaf [100699, 100733, 100787, 100799, 100823, 100913, 100927, 100931]))
            (.branch 16 101113
              (.leaf [100937, 100943, 100957, 101021, 101027, 101089, 101107, 101111])
              (.leaf [101113, 101117, 101119, 101141, 101149, 101159, 101161, 101173]))))
        (.branch 64 101719
          (.branch 32 101429
            (.branch 16 101281
              (.leaf [101183, 101197, 101203, 101207, 101209, 101221, 101267, 101279])
              (.leaf [101281, 101293, 101323, 101359, 101363, 101399, 101411, 101419]))
            (.branch 16 101531
              (.leaf [101429, 101467, 101477, 101483, 101489, 101501, 101503, 101513])
              (.leaf [101531, 101581, 101599, 101611, 101641, 101653, 101681, 101701])))
          (.branch 32 101999
            (.branch 16 101807
              (.leaf [101719, 101737, 101741, 101747, 101749, 101771, 101789, 101797])
              (.leaf [101807, 101839, 101879, 101891, 101917, 101929, 101963, 101987]))
            (.branch 16 102103
              (.leaf [101999, 102001, 102019, 102031, 102043, 102059, 102071, 102077])
              (.leaf [102103, 102107, 102139, 102149, 102181, 102191, 102197, 102217])))))
      (.branch 128 103577
        (.branch 64 102911
          (.branch 32 102481
            (.branch 16 102329
              (.leaf [102229, 102233, 102251, 102253, 102259, 102299, 102301, 102317])
              (.leaf [102329, 102337, 102359, 102367, 102397, 102433, 102437, 102461]))
            (.branch 16 102679
              (.leaf [102481, 102503, 102523, 102533, 102547, 102593, 102611, 102647])
              (.leaf [102679, 102761, 102793, 102829, 102859, 102871, 102877, 102881])))
          (.branch 32 103217
            (.branch 16 103067
              (.leaf [102911, 102913, 102929, 102953, 102967, 102983, 103007, 103043])
              (.leaf [103067, 103069, 103087, 103091, 103093, 103099, 103123, 103171]))
            (.branch 16 103387
              (.leaf [103217, 103231, 103237, 103289, 103291, 103333, 103349, 103357])
              (.leaf [103387, 103391, 103393, 103399, 103483, 103549, 103567, 103573]))))
        (.branch 64 104119
          (.branch 32 103867
            (.branch 16 103687
              (.leaf [103577, 103583, 103591, 103619, 103643, 103651, 103657, 103669])
              (.leaf [103687, 103703, 103723, 103769, 103801, 103811, 103813, 103841]))
            (.branch 16 104009
              (.leaf [103867, 103889, 103919, 103951, 103963, 103979, 103993, 104003])
              (.leaf [104009, 104021, 104033, 104047, 104053, 104059, 104087, 104089])))
          (.branch 32 104369
            (.branch 16 104239
              (.leaf [104119, 104123, 104147, 104149, 104173, 104179, 104183, 104233])
              (.leaf [104239, 104243, 104287, 104309, 104311, 104323, 104327, 104347]))
            (.branch 16 104579
              (.leaf [104369, 104383, 104399, 104479, 104527, 104537, 104543, 104561])
              (.leaf [104579, 104593, 104623, 104639, 104659, 104677, 104683, 104693]))))))

private def sophie : CoreTree :=
  .branch 167 100003
    (.branch 83 97187
      (.branch 41 96137
        (.branch 20 95569
          (.branch 10 95339
            (.leaf [95153, 95177, 95203, 95233, 95273])
            (.leaf [95339, 95369, 95393, 95443, 95561]))
          (.branch 10 95747
            (.leaf [95569, 95651, 95713, 95723, 95731])
            (.leaf [95747, 95803, 95891, 95971, 95987])))
        (.branch 21 96497
          (.branch 10 96353
            (.leaf [96137, 96233, 96323, 96329, 96337])
            (.leaf [96353, 96377, 96401, 96419, 96451]))
          (.branch 11 96763
            (.leaf [96497, 96553, 96601, 96643, 96739])
            (.leaf [96763, 96787, 96907, 96953, 97003, 97177]))))
      (.branch 42 98713
        (.branch 21 97777
          (.branch 10 97561
            (.leaf [97187, 97241, 97259, 97369, 97379])
            (.leaf [97561, 97571, 97579, 97673, 97771]))
          (.branch 11 98377
            (.leaf [97777, 97987, 98009, 98323, 98347])
            (.leaf [98377, 98387, 98443, 98467, 98491, 98507])))
        (.branch 21 99241
          (.branch 10 98929
            (.leaf [98713, 98731, 98737, 98779, 98873])
            (.leaf [98929, 98947, 99017, 99089, 99139]))
          (.branch 11 99689
            (.leaf [99241, 99401, 99523, 99577, 99643])
            (.leaf [99689, 99713, 99817, 99833, 99881, 99961])))))
    (.branch 84 102497
      (.branch 42 101081
        (.branch 21 100523
          (.branch 10 100313
            (.leaf [100003, 100043, 100049, 100129, 100297])
            (.leaf [100313, 100361, 100393, 100403, 100483]))
          (.branch 11 100801
            (.leaf [100523, 100547, 100609, 100747, 100769])
            (.leaf [100801, 100811, 100907, 100987, 101009, 101051])))
        (.branch 21 101833
          (.branch 10 101537
            (.leaf [101081, 101273, 101347, 101377, 101449])
            (.leaf [101537, 101561, 101603, 101627, 101723]))
          (.branch 11 102121
            (.leaf [101833, 101873, 101921, 101939, 101977])
            (.leaf [102121, 102161, 102203, 102241, 102409, 102451]))))
      (.branch 42 103553
        (.branch 21 102811
          (.branch 10 102643
            (.leaf [102497, 102499, 102539, 102563, 102587])
            (.leaf [102643, 102667, 102673, 102763, 102769]))
          (.branch 11 103177
            (.leaf [102811, 102841, 102931, 103001, 103049])
            (.leaf [103177, 103307, 103409, 103451, 103457, 103529])))
        (.branch 21 104161
          (.branch 10 103843
            (.leaf [103553, 103561, 103681, 103699, 103787])
            (.leaf [103843, 103913, 103969, 104107, 104113]))
          (.branch 11 104459
            (.leaf [104161, 104281, 104297, 104393, 104417])
            (.leaf [104459, 104473, 104491, 104513, 104651, 104681])))))

private def witnessRows0 : List (ℕ × Bool × ℕ) :=
  [(95153, false, 97), (95177, true, 23), (95203, true, 2593), (95233, true, 361001),
   (95273, true, 23), (95339, true, 7), (95369, true, 5), (95393, false, 193),
   (95443, true, 73), (95561, false, 241), (95569, true, 5), (95651, true, 7),
   (95713, true, 23), (95723, true, 7), (95731, true, 73), (95747, false, 5),
   (95803, true, 73), (95891, true, 7), (95971, false, 37), (95987, false, 5),
   (96137, false, 241), (96233, true, 23), (96323, true, 7), (96329, true, 5)]
private theorem witnessRows0_checked : witnessRows0.all sophieWitnessCheck = true := by
  decide +kernel

private def witnessRows1 : List (ℕ × Bool × ℕ) :=
  [(96337, true, 587), (96353, false, 193), (96377, false, 241), (96401, false, 97),
   (96419, true, 7), (96451, true, 73), (96497, true, 23), (96553, true, 2381),
   (96601, false, 433), (96643, false, 67), (96739, true, 73), (96763, false, 37),
   (96787, false, 5), (96907, false, 5), (96953, false, 241), (97003, true, 68473),
   (97177, false, 433), (97187, false, 5), (97241, false, 241), (97259, true, 7),
   (97369, true, 5), (97379, true, 7), (97561, true, 23), (97571, true, 7)]
private theorem witnessRows1_checked : witnessRows1.all sophieWitnessCheck = true := by
  decide +kernel

private def witnessRows2 : List (ℕ × Bool × ℕ) :=
  [(97579, true, 2593), (97673, false, 241), (97771, false, 37), (97777, false, 66529),
   (97987, false, 5), (98009, true, 5), (98323, true, 73), (98347, false, 5),
   (98377, true, 157), (98387, false, 5), (98443, false, 191), (98467, false, 5),
   (98491, false, 37), (98507, false, 5), (98713, false, 1297), (98731, true, 271),
   (98737, false, 577), (98779, false, 37), (98873, true, 23), (98929, true, 5),
   (98947, false, 5), (99017, false, 241), (99089, true, 5), (99139, false, 37)]
private theorem witnessRows2_checked : witnessRows2.all sophieWitnessCheck = true := by
  decide +kernel

private def witnessRows3 : List (ℕ × Bool × ℕ) :=
  [(99241, false, 433), (99401, true, 23), (99523, true, 2593), (99577, true, 23),
   (99643, false, 37), (99689, true, 5), (99713, false, 769), (99817, false, 433),
   (99833, true, 157), (99881, true, 223), (99961, false, 433), (100003, false, 37),
   (100043, true, 7), (100049, true, 5), (100129, true, 5), (100297, true, 2467),
   (100313, false, 241), (100361, false, 241), (100393, true, 311), (100403, true, 7),
   (100483, true, 73), (100523, true, 7), (100547, false, 5), (100609, true, 5)]
private theorem witnessRows3_checked : witnessRows3.all sophieWitnessCheck = true := by
  decide +kernel

private def witnessRows4 : List (ℕ × Bool × ℕ) :=
  [(100747, false, 5), (100769, true, 5), (100801, true, 67), (100811, true, 7),
   (100907, false, 5), (100987, false, 5), (101009, true, 5), (101051, true, 7),
   (101081, true, 23), (101273, false, 241), (101347, false, 5), (101377, true, 23291),
   (101449, true, 5), (101537, true, 59), (101561, false, 241), (101603, true, 7),
   (101627, false, 5), (101723, true, 7), (101833, false, 433), (101873, true, 23),
   (101921, false, 193), (101939, true, 7), (101977, false, 433), (102121, true, 67)]
private theorem witnessRows4_checked : witnessRows4.all sophieWitnessCheck = true := by
  decide +kernel

private def witnessRows5 : List (ℕ × Bool × ℕ) :=
  [(102161, false, 97), (102203, true, 7), (102241, true, 1291), (102409, true, 5),
   (102451, false, 37), (102497, false, 193), (102499, false, 71), (102539, true, 7),
   (102563, true, 7), (102587, false, 5), (102643, false, 47), (102667, false, 5),
   (102673, false, 107137), (102763, true, 1783), (102769, true, 5), (102811, false, 37),
   (102841, true, 23), (102931, true, 73), (103001, true, 103), (103049, true, 5),
   (103177, true, 67), (103307, false, 5), (103409, true, 5), (103451, true, 7)]
private theorem witnessRows5_checked : witnessRows5.all sophieWitnessCheck = true := by
  decide +kernel

private def witnessRows6 : List (ℕ × Bool × ℕ) :=
  [(103457, true, 23), (103529, true, 5), (103553, false, 769), (103561, false, 433),
   (103681, true, 157), (103699, true, 262657), (103787, false, 5), (103843, true, 487),
   (103913, true, 199), (103969, true, 5), (104107, false, 5), (104113, true, 311),
   (104161, true, 23), (104281, false, 433), (104297, false, 241), (104393, false, 241),
   (104417, true, 23), (104459, true, 7), (104473, true, 927557), (104491, false, 1973),
   (104513, true, 23), (104651, true, 7), (104681, true, 23)]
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

private theorem direct_matches : direct.toList = divisorRowsPart11.indices :=
  beq_iff_eq.mp (by decide +kernel : (direct.toList == divisorRowsPart11.indices) = true)

private theorem sophie_matches : sophie.toList = witnesses.map Prod.fst :=
  beq_iff_eq.mp (by decide +kernel : (sophie.toList == witnesses.map Prod.fst) = true)

private theorem cover0 : sophieWindowCover 95101 1000 direct sophie = true := by
  decide +kernel

private theorem cover1 : sophieWindowCover 96101 1000 direct sophie = true := by
  decide +kernel

private theorem cover2 : sophieWindowCover 97101 1000 direct sophie = true := by
  decide +kernel

private theorem cover3 : sophieWindowCover 98101 1000 direct sophie = true := by
  decide +kernel

private theorem cover4 : sophieWindowCover 99101 1000 direct sophie = true := by
  decide +kernel

private theorem cover5 : sophieWindowCover 100101 1000 direct sophie = true := by
  decide +kernel

private theorem cover6 : sophieWindowCover 101101 1000 direct sophie = true := by
  decide +kernel

private theorem cover7 : sophieWindowCover 102101 1000 direct sophie = true := by
  decide +kernel

private theorem cover8 : sophieWindowCover 103101 1000 direct sophie = true := by
  decide +kernel

private theorem cover9 : sophieWindowCover 104101 600 direct sophie = true := by
  decide +kernel

private theorem coverThrough1 :
    sophieWindowCover 95101 2000 direct sophie = true :=
  sophie_window_cover_join (middle := 96101) (left := 1000) (right := 1000)
    rfl rfl cover0 cover1

private theorem coverThrough2 :
    sophieWindowCover 95101 3000 direct sophie = true :=
  sophie_window_cover_join (middle := 97101) (left := 2000) (right := 1000)
    rfl rfl coverThrough1 cover2

private theorem coverThrough3 :
    sophieWindowCover 95101 4000 direct sophie = true :=
  sophie_window_cover_join (middle := 98101) (left := 3000) (right := 1000)
    rfl rfl coverThrough2 cover3

private theorem coverThrough4 :
    sophieWindowCover 95101 5000 direct sophie = true :=
  sophie_window_cover_join (middle := 99101) (left := 4000) (right := 1000)
    rfl rfl coverThrough3 cover4

private theorem coverThrough5 :
    sophieWindowCover 95101 6000 direct sophie = true :=
  sophie_window_cover_join (middle := 100101) (left := 5000) (right := 1000)
    rfl rfl coverThrough4 cover5

private theorem coverThrough6 :
    sophieWindowCover 95101 7000 direct sophie = true :=
  sophie_window_cover_join (middle := 101101) (left := 6000) (right := 1000)
    rfl rfl coverThrough5 cover6

private theorem coverThrough7 :
    sophieWindowCover 95101 8000 direct sophie = true :=
  sophie_window_cover_join (middle := 102101) (left := 7000) (right := 1000)
    rfl rfl coverThrough6 cover7

private theorem coverThrough8 :
    sophieWindowCover 95101 9000 direct sophie = true :=
  sophie_window_cover_join (middle := 103101) (left := 8000) (right := 1000)
    rfl rfl coverThrough7 cover8

private theorem coverThrough9 :
    sophieWindowCover 95101 9600 direct sophie = true :=
  sophie_window_cover_join (middle := 104101) (left := 9000) (right := 600)
    rfl rfl coverThrough8 cover9

theorem sophie_index_case_part11 {s : ℕ} (hMax : s ≤ 106835)
    (hLo : 95101 ≤ s) (hHi : s < 104701) (hPrime : s.Prime)
    (hMod : s % 8 = 1 ∨ s % 8 = 3) : SophieIndexCase s :=
  sophie_index_case_of_cover (rows := divisorRowsPart11) direct_matches sophie_matches
    witnesses_checked coverThrough9 hMax hLo hHi hPrime hMod

#print axioms sophie_index_case_part11

end OMA.Erdos1052Z11NineTwoBinarySophieCover
