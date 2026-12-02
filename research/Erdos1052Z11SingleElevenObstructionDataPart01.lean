import Erdos1052Z11SingleElevenObstructionCheck
import Erdos1052Z11NearElevenSmallDivisorBlocks

namespace OMA.Erdos1052Z11SingleElevenObstructionData

open OMA.Erdos1052Z11NearElevenSmallDivisorBlocks (DivisorBlock)

set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 12000000

private def rows_21587 : List (ℕ × ℕ) :=
  [(21587, 15352760749), (21601, 1366652069), (21727, 557167189), (21911, 80329),
   (21961, 696763), (21997, 4482724637), (22063, 22313988689), (22189, 20939),
   (22193, 3486076441), (22229, 92557), (22247, 20759), (22271, 13257837217),
   (22303, 981073), (22483, 36791), (22567, 55717), (22619, 17731215053),
   (22679, 46489), (22709, 195933253), (22717, 248461), (22787, 431130041),
   (23017, 1039079449), (23071, 1139291), (23311, 12148973), (24091, 41399)]

private def block_21587_24223 : DivisorBlock 21587 24223 24 singleElevenObstructionRowCheck :=
  DivisorBlock.ofChecks rows_21587 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows_24223 : List (ℕ × ℕ) :=
  [(24223, 1376153), (24439, 56989), (24697, 228793009), (24907, 413201),
   (24977, 14488151), (25013, 130367), (25057, 272720389), (25127, 8111498141),
   (25621, 23064741589), (25747, 26717), (25913, 37049), (26083, 1475609),
   (26189, 27799), (26417, 4814868089), (26821, 2534041), (26987, 317906861),
   (27091, 17179717), (27197, 850069433), (27239, 5403345953), (27281, 278811821),
   (27337, 348323), (27799, 29753), (27983, 3249721757), (28069, 1587787)]

private def block_24223_28283 : DivisorBlock 24223 28283 24 singleElevenObstructionRowCheck :=
  DivisorBlock.ofChecks rows_24223 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows_28283 : List (ℕ × ℕ) :=
  [(28283, 959359361), (28289, 30203), (28403, 5500681), (28571, 253321),
   (28961, 1429746649), (29009, 58601), (29033, 165551), (29287, 173483),
   (29333, 2053075337), (29389, 125717), (29399, 384773), (29501, 815289637),
   (29663, 319049), (29717, 19534291649), (29927, 25928393677), (30047, 44273),
   (30089, 522706109), (30113, 2052917), (30323, 601259), (30559, 318301),
   (31193, 261881), (31237, 587755393), (31247, 787299413), (31327, 435319993)]

private def block_28283_31391 : DivisorBlock 28283 31391 24 singleElevenObstructionRowCheck :=
  DivisorBlock.ofChecks rows_28283 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows_31391 : List (ℕ × ℕ) :=
  [(31391, 8910900389), (31481, 2287661309), (31511, 237313), (31573, 1095330517),
   (31891, 388177253), (32083, 1002144589), (32089, 76079), (32203, 23865514489),
   (32257, 329867), (32309, 6941007089), (32327, 39631), (32363, 10300999),
   (32531, 289135529), (32537, 741967), (32831, 56807), (32911, 3839923837),
   (32993, 4953964937), (33151, 577357817), (33181, 2236133953), (33547, 4309957),
   (33581, 486252881), (33613, 1048309), (33851, 32824366873), (33863, 8715019)]

private def block_31391_33911 : DivisorBlock 31391 33911 24 singleElevenObstructionRowCheck :=
  DivisorBlock.ofChecks rows_31391 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows_33911 : List (ℕ × ℕ) :=
  [(33911, 975797), (34171, 169019), (34259, 11845665913), (34301, 46489),
   (34351, 412212001), (34519, 7563803281), (34693, 23924154029), (34729, 528299),
   (34847, 4746022013), (34877, 7821376513), (35111, 172583), (35291, 4839101921),
   (35447, 205151), (35449, 38917), (35461, 411631289), (35491, 391110821),
   (35591, 12310072717), (35951, 30240974573), (35983, 9719137), (36037, 147331),
   (36073, 257987), (36137, 875382689), (36343, 39953), (36467, 2373929)]

private def block_33911_36563 : DivisorBlock 33911 36563 24 singleElevenObstructionRowCheck :=
  DivisorBlock.ofChecks rows_33911 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows_36563 : List (ℕ × ℕ) :=
  [(36563, 238031), (36683, 53117), (36787, 3291553613), (37039, 24907),
   (37243, 1321283), (37321, 111977), (37361, 38979179633), (37363, 864613),
   (37633, 506239117), (37643, 484691269), (37699, 14941319), (38149, 77239),
   (38167, 81197), (38299, 909091), (38377, 43543), (38501, 7532181637),
   (38543, 1279249), (38557, 1966381), (38567, 7862114353), (38651, 8907354857),
   (38711, 125471), (38713, 15271968797), (38783, 15076968817), (38851, 775776769)]

private def block_36563_38891 : DivisorBlock 36563 38891 24 singleElevenObstructionRowCheck :=
  DivisorBlock.ofChecks rows_36563 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows_38891 : List (ℕ × ℕ) :=
  [(38891, 45139), (39157, 15773535997), (39503, 3505496221), (39509, 40483),
   (39631, 85243), (39659, 541049), (39901, 1137816917), (39983, 519619069),
   (40013, 3804275989), (40163, 9113787961), (40487, 5403395021), (40559, 192191),
   (40813, 2617419317), (40841, 8981425993), (40897, 103421), (41203, 87917),
   (41227, 13613320309), (41281, 104987), (41491, 189559), (41651, 32609),
   (41761, 2014550641), (41813, 849472909), (41947, 5216025557), (41969, 31751)]

private def block_38891_42193 : DivisorBlock 38891 42193 24 singleElevenObstructionRowCheck :=
  DivisorBlock.ofChecks rows_38891 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows_42193 : List (ℕ × ℕ) :=
  [(42193, 31366444973), (42349, 8809947169), (42379, 32818297601), (42433, 34703),
   (42443, 35591), (42499, 28348872953), (42727, 5259251), (42967, 660119),
   (43003, 41969), (43049, 95723), (43063, 8158026973), (43117, 4950004069),
   (43201, 21593415037), (43261, 28199942417), (43399, 27337), (43451, 1820075489),
   (43627, 721590581), (43651, 1626617), (43711, 37021), (43759, 28811275673),
   (43991, 100153), (44017, 31223), (44027, 353527), (44053, 1236583)]

private def block_42193_44129 : DivisorBlock 42193 44129 24 singleElevenObstructionRowCheck :=
  DivisorBlock.ofChecks rows_42193 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows_44129 : List (ℕ × ℕ) :=
  [(44129, 4087581013), (44159, 14859503501), (44171, 1203773), (44179, 12018455161),
   (44267, 5897183), (44383, 286973), (44633, 36007), (44687, 9325640657),
   (44729, 32406697249), (44867, 78713), (45119, 6245371981), (45247, 1377137693),
   (45361, 22303), (45433, 188171), (45817, 96601), (45821, 1271197),
   (45943, 27823), (46103, 52489), (46187, 12249079), (46327, 652284161),
   (46703, 1179530969), (46757, 1691141), (46853, 2381521), (46861, 77339)]

private def block_44129_46901 : DivisorBlock 44129 46901 24 singleElevenObstructionRowCheck :=
  DivisorBlock.ofChecks rows_44129 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows_46901 : List (ℕ × ℕ) :=
  [(46901, 1434793), (47041, 1627807), (47293, 4464443), (47317, 7669896433),
   (47351, 23873), (47419, 1244357), (47431, 32573), (47441, 2557909)]

private def block_46901_47533 : DivisorBlock 46901 47533 8 singleElevenObstructionRowCheck :=
  DivisorBlock.ofChecks rows_46901 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def block_21587_28283 : DivisorBlock 21587 28283 48 singleElevenObstructionRowCheck :=
  DivisorBlock.append (lo := 21587) (mid := 24223) (hi := 28283)
    (m := 24) (n := 24) (check := singleElevenObstructionRowCheck) block_21587_24223 block_24223_28283 (by decide) (by decide)

private def block_31391_36563 : DivisorBlock 31391 36563 48 singleElevenObstructionRowCheck :=
  DivisorBlock.append (lo := 31391) (mid := 33911) (hi := 36563)
    (m := 24) (n := 24) (check := singleElevenObstructionRowCheck) block_31391_33911 block_33911_36563 (by decide) (by decide)

private def block_28283_36563 : DivisorBlock 28283 36563 72 singleElevenObstructionRowCheck :=
  DivisorBlock.append (lo := 28283) (mid := 31391) (hi := 36563)
    (m := 24) (n := 48) (check := singleElevenObstructionRowCheck) block_28283_31391 block_31391_36563 (by decide) (by decide)

private def block_21587_36563 : DivisorBlock 21587 36563 120 singleElevenObstructionRowCheck :=
  DivisorBlock.append (lo := 21587) (mid := 28283) (hi := 36563)
    (m := 48) (n := 72) (check := singleElevenObstructionRowCheck) block_21587_28283 block_28283_36563 (by decide) (by decide)

private def block_36563_42193 : DivisorBlock 36563 42193 48 singleElevenObstructionRowCheck :=
  DivisorBlock.append (lo := 36563) (mid := 38891) (hi := 42193)
    (m := 24) (n := 24) (check := singleElevenObstructionRowCheck) block_36563_38891 block_38891_42193 (by decide) (by decide)

private def block_44129_47533 : DivisorBlock 44129 47533 32 singleElevenObstructionRowCheck :=
  DivisorBlock.append (lo := 44129) (mid := 46901) (hi := 47533)
    (m := 24) (n := 8) (check := singleElevenObstructionRowCheck) block_44129_46901 block_46901_47533 (by decide) (by decide)

private def block_42193_47533 : DivisorBlock 42193 47533 56 singleElevenObstructionRowCheck :=
  DivisorBlock.append (lo := 42193) (mid := 44129) (hi := 47533)
    (m := 24) (n := 32) (check := singleElevenObstructionRowCheck) block_42193_44129 block_44129_47533 (by decide) (by decide)

private def block_36563_47533 : DivisorBlock 36563 47533 104 singleElevenObstructionRowCheck :=
  DivisorBlock.append (lo := 36563) (mid := 42193) (hi := 47533)
    (m := 48) (n := 56) (check := singleElevenObstructionRowCheck) block_36563_42193 block_42193_47533 (by decide) (by decide)

def singleElevenObstructionsPart01 : DivisorBlock 21587 47533 224 singleElevenObstructionRowCheck :=
  DivisorBlock.append (lo := 21587) (mid := 36563) (hi := 47533)
    (m := 120) (n := 104) (check := singleElevenObstructionRowCheck) block_21587_36563 block_36563_47533 (by decide) (by decide)

#print axioms singleElevenObstructionsPart01

end OMA.Erdos1052Z11SingleElevenObstructionData
