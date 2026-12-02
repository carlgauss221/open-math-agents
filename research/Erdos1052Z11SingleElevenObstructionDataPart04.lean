import Erdos1052Z11SingleElevenObstructionCheck
import Erdos1052Z11NearElevenSmallDivisorBlocks

namespace OMA.Erdos1052Z11SingleElevenObstructionData

open OMA.Erdos1052Z11NearElevenSmallDivisorBlocks (DivisorBlock)

set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 12000000

private def rows_98953 : List (ℕ × ℕ) :=
  [(98953, 2933677), (99131, 1509566869), (99133, 134753), (99409, 861279577),
   (99527, 131641), (99571, 63814655617), (99871, 870076153), (99961, 366227),
   (100151, 449569), (100153, 67933), (100267, 1614699769), (100333, 22397),
   (100537, 254647), (100591, 348463), (100613, 37816804633), (100621, 19716886193),
   (100673, 33203), (100853, 5805523), (101009, 18044651797), (101287, 1807365229),
   (101333, 395147), (101627, 4798420433), (101797, 97117188317), (102259, 58073)]

private def block_98953_102409 : DivisorBlock 98953 102409 24 singleElevenObstructionRowCheck :=
  DivisorBlock.ofChecks rows_98953 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows_102409 : List (ℕ × ℕ) :=
  [(102409, 1078873), (102437, 31929203153), (102539, 18920496281), (102551, 1759775161),
   (102871, 12384433949), (103043, 123631), (103421, 5969046437), (103553, 11563901),
   (103573, 964471777), (103643, 246469), (103993, 72707), (104147, 527897),
   (104479, 18297616229), (104707, 87382598609), (104759, 2237927), (105023, 1357589),
   (105211, 21099855629), (105319, 62969387549), (105367, 2238703), (105491, 59659),
   (105619, 3613151), (105977, 10902489853), (106103, 1976927), (106303, 15351277)]

private def block_102409_106367 : DivisorBlock 102409 106367 24 singleElevenObstructionRowCheck :=
  DivisorBlock.ofChecks rows_102409 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows_106367 : List (ℕ × ℕ) :=
  [(106367, 55787), (106397, 1358051309), (106537, 26561), (106747, 3446753),
   (106963, 76493), (107053, 102191), (107057, 988271), (107099, 34284960277),
   (107243, 123017), (107351, 183797), (107563, 25747), (107599, 26082427997),
   (107687, 741119), (107699, 6411106073), (107741, 21724464277), (107839, 173431),
   (107843, 346349), (108011, 18831707), (108061, 15749477), (108107, 4994543401),
   (108161, 9681613), (108359, 28751110189), (108571, 21937), (108877, 123787)]

private def block_106367_108887 : DivisorBlock 106367 108887 24 singleElevenObstructionRowCheck :=
  DivisorBlock.ofChecks rows_106367 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows_108887 : List (ℕ × ℕ) :=
  [(108887, 1429032989), (108929, 3268741433), (109133, 18466613197), (109253, 3662597573),
   (109391, 71971), (109469, 1064257), (109579, 269387), (109831, 39251),
   (109847, 6514366489), (109897, 130003), (110083, 981311), (110431, 41012748229),
   (110441, 33029), (110459, 112324873429), (110533, 196853), (110587, 151607),
   (110651, 1083494593), (110821, 10124163277), (110947, 1990832969), (111143, 838393),
   (111637, 358901), (111833, 14073512053), (111953, 5404195217), (112087, 13268859061)]

private def block_108887_112303 : DivisorBlock 108887 112303 24 singleElevenObstructionRowCheck :=
  DivisorBlock.ofChecks rows_108887 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows_112303 : List (ℕ × ℕ) :=
  [(112303, 3732951721), (112501, 85661), (112571, 131591), (112643, 20021),
   (112799, 46523), (112807, 12920239), (112913, 4755443909), (112939, 10656031),
   (113123, 3632605777), (113159, 12868894117), (113177, 234067), (113213, 38903),
   (113357, 130127), (113497, 1604847581), (113761, 4401640613), (113843, 23537),
   (113983, 1016272429), (113989, 5276329), (114001, 78954812581), (114041, 1142690821),
   (114487, 32119), (114659, 347591), (114691, 11555347633), (114797, 3895729)]

private def block_112303_115303 : DivisorBlock 112303 115303 24 singleElevenObstructionRowCheck :=
  DivisorBlock.ofChecks rows_112303 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows_115303 : List (ℕ × ℕ) :=
  [(115303, 18289871), (115663, 41113), (115769, 19354151), (115793, 259033),
   (115837, 46965416629), (116047, 245533), (116089, 111721), (116099, 889411),
   (116447, 41969), (116531, 1427737813), (116533, 538987), (116579, 30803),
   (116663, 1762077953), (116689, 31698333473), (116707, 65664493309), (116867, 1875014149),
   (117281, 49549), (117673, 1054457), (117937, 32659585789), (118057, 53727740701),
   (118061, 313307), (118253, 337861), (118369, 82217), (118411, 4118057)]

private def block_115303_118423 : DivisorBlock 115303 118423 24 singleElevenObstructionRowCheck :=
  DivisorBlock.ofChecks rows_115303 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows_118423 : List (ℕ × ℕ) :=
  [(118423, 38299), (118681, 8535062797), (118687, 6756613537), (118873, 6668149),
   (118967, 20044511897), (118973, 2020161541), (119179, 14905002457), (119311, 81563),
   (119549, 32299), (119659, 2119400209), (119723, 56794196741), (119783, 65705766821),
   (119851, 9850313989), (119963, 18193108729), (120121, 31237), (120247, 33457),
   (120473, 40483), (120577, 272621), (120619, 202591), (120623, 11803684289),
   (120863, 30643), (120917, 4559054569), (120943, 3284328109), (121013, 9295250557)]

private def block_118423_121019 : DivisorBlock 118423 121019 24 singleElevenObstructionRowCheck :=
  DivisorBlock.ofChecks rows_118423 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows_121019 : List (ℕ × ℕ) :=
  [(121019, 16302227453), (121039, 5246911), (121067, 1415999633)]

private def block_121019_121238 : DivisorBlock 121019 121238 3 singleElevenObstructionRowCheck :=
  DivisorBlock.ofChecks rows_121019 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def block_98953_106367 : DivisorBlock 98953 106367 48 singleElevenObstructionRowCheck :=
  DivisorBlock.append (lo := 98953) (mid := 102409) (hi := 106367)
    (m := 24) (n := 24) (check := singleElevenObstructionRowCheck) block_98953_102409 block_102409_106367 (by decide) (by decide)

private def block_106367_112303 : DivisorBlock 106367 112303 48 singleElevenObstructionRowCheck :=
  DivisorBlock.append (lo := 106367) (mid := 108887) (hi := 112303)
    (m := 24) (n := 24) (check := singleElevenObstructionRowCheck) block_106367_108887 block_108887_112303 (by decide) (by decide)

private def block_98953_112303 : DivisorBlock 98953 112303 96 singleElevenObstructionRowCheck :=
  DivisorBlock.append (lo := 98953) (mid := 106367) (hi := 112303)
    (m := 48) (n := 48) (check := singleElevenObstructionRowCheck) block_98953_106367 block_106367_112303 (by decide) (by decide)

private def block_112303_118423 : DivisorBlock 112303 118423 48 singleElevenObstructionRowCheck :=
  DivisorBlock.append (lo := 112303) (mid := 115303) (hi := 118423)
    (m := 24) (n := 24) (check := singleElevenObstructionRowCheck) block_112303_115303 block_115303_118423 (by decide) (by decide)

private def block_118423_121238 : DivisorBlock 118423 121238 27 singleElevenObstructionRowCheck :=
  DivisorBlock.append (lo := 118423) (mid := 121019) (hi := 121238)
    (m := 24) (n := 3) (check := singleElevenObstructionRowCheck) block_118423_121019 block_121019_121238 (by decide) (by decide)

private def block_112303_121238 : DivisorBlock 112303 121238 75 singleElevenObstructionRowCheck :=
  DivisorBlock.append (lo := 112303) (mid := 118423) (hi := 121238)
    (m := 48) (n := 27) (check := singleElevenObstructionRowCheck) block_112303_118423 block_118423_121238 (by decide) (by decide)

def singleElevenObstructionsPart04 : DivisorBlock 98953 121238 171 singleElevenObstructionRowCheck :=
  DivisorBlock.append (lo := 98953) (mid := 112303) (hi := 121238)
    (m := 96) (n := 75) (check := singleElevenObstructionRowCheck) block_98953_112303 block_112303_121238 (by decide) (by decide)

#print axioms singleElevenObstructionsPart04

end OMA.Erdos1052Z11SingleElevenObstructionData
