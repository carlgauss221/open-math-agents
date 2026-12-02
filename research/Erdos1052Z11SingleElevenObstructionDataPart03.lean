import Erdos1052Z11SingleElevenObstructionCheck
import Erdos1052Z11NearElevenSmallDivisorBlocks

namespace OMA.Erdos1052Z11SingleElevenObstructionData

open OMA.Erdos1052Z11NearElevenSmallDivisorBlocks (DivisorBlock)

set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 12000000

private def rows_71807 : List (ℕ × ℕ) :=
  [(71807, 112031), (72251, 8670120001), (72307, 1175173), (72367, 43900427413),
   (72379, 25367), (72383, 779709677), (72503, 137803), (72547, 1361021),
   (72551, 1286764537), (72613, 1611241), (72817, 620400841), (72859, 51203),
   (72911, 35069), (73009, 534407), (73061, 32316049277), (73079, 1212023),
   (73259, 1109141261), (73327, 359509), (73331, 1416097), (73529, 46992972133),
   (73679, 6530906561), (73819, 20219), (73859, 241453), (74197, 240883)]

private def block_71807_74209 : DivisorBlock 71807 74209 24 singleElevenObstructionRowCheck :=
  DivisorBlock.ofChecks rows_71807 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows_74209 : List (ℕ × ℕ) :=
  [(74209, 401993), (74287, 20443), (74323, 103583), (74507, 1658525821),
   (74827, 4241792977), (74873, 9831407), (74887, 46246916173), (74897, 509359),
   (75011, 147727), (75149, 404941), (75167, 734473), (75289, 18656219),
   (75307, 3108672961), (75401, 38749), (75503, 26737), (75541, 243533),
   (75583, 74779), (75683, 27109), (75853, 24763), (76103, 7593811),
   (76471, 545911), (76561, 58221271817), (76631, 76579810493), (76819, 4048697)]

private def block_74209_76847 : DivisorBlock 74209 76847 24 singleElevenObstructionRowCheck :=
  DivisorBlock.ofChecks rows_74209 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows_76847 : List (ℕ × ℕ) :=
  [(76847, 30222695549), (76883, 27211969021), (77191, 23873), (77279, 85847),
   (77447, 26852114053), (77569, 172243), (77611, 252713), (77617, 595123),
   (77647, 15745879837), (77723, 2591143), (77839, 1063189), (77849, 140381),
   (78163, 29389), (78173, 1540946177), (78479, 3589943377), (78583, 332399),
   (79031, 31039), (79139, 77477), (79397, 1737841537), (79451, 7027599853),
   (79843, 44963), (79907, 40013), (80233, 5924404721), (80657, 9951460661)]

private def block_76847_81083 : DivisorBlock 76847 81083 24 singleElevenObstructionRowCheck :=
  DivisorBlock.ofChecks rows_76847 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows_81083 : List (ℕ × ℕ) :=
  [(81083, 936670817), (81131, 58831), (81203, 1871891557), (81463, 497603),
   (81533, 1237963), (81551, 54037), (81749, 58601), (81817, 25747),
   (81839, 35339), (81899, 52567), (82183, 2186543), (82361, 3890074753),
   (82387, 11147159), (82457, 1724741), (82531, 45197), (82601, 15077813),
   (82651, 15530122901), (82757, 813335797), (82939, 12905573), (83009, 1235173921),
   (83023, 716123), (83101, 1172721313), (83563, 19715185717), (83833, 592763)]

private def block_81083_83891 : DivisorBlock 81083 83891 24 singleElevenObstructionRowCheck :=
  DivisorBlock.ofChecks rows_81083 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows_83891 : List (ℕ × ℕ) :=
  [(83891, 5852719), (84127, 305407), (84211, 56377), (84521, 20759),
   (84673, 77477), (84811, 6428761), (84947, 35833702693), (84979, 23331834241),
   (85009, 106013), (85133, 23758236577), (85147, 522073), (85213, 195739),
   (85247, 33211), (85331, 38321), (85429, 94771), (85523, 2164073993),
   (85571, 233621), (85669, 7201927), (86029, 508951), (86083, 64187),
   (86143, 23873), (86423, 587827), (86509, 27305700761), (86561, 22597614661)]

private def block_83891_86627 : DivisorBlock 83891 86627 24 singleElevenObstructionRowCheck :=
  DivisorBlock.ofChecks rows_83891 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows_86627 : List (ℕ × ℕ) :=
  [(86627, 441257), (86677, 1386485293), (86719, 22942725517), (86927, 49996933321),
   (87313, 120877), (87511, 56957059417), (87721, 41947), (87797, 2256847),
   (87833, 396197), (87959, 29389), (88007, 137447), (88397, 159769),
   (88463, 2025103), (88609, 36246397541), (88643, 122597), (88813, 396647),
   (89057, 46811565253), (89119, 65037263821), (89153, 4278987389), (89273, 41849),
   (89329, 871679), (89519, 15818007301), (89809, 1993963), (89839, 7568037361)]

private def block_86627_89849 : DivisorBlock 86627 89849 24 singleElevenObstructionRowCheck :=
  DivisorBlock.ofChecks rows_86627 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows_89849 : List (ℕ × ℕ) :=
  [(89849, 94138391261), (89867, 996085829), (89891, 489197), (89939, 562271),
   (89959, 548851), (90023, 10679687), (90031, 2170467349), (90199, 36660842357),
   (90227, 1693019429), (90397, 117413), (90439, 42373), (90499, 11989823),
   (90547, 5822669), (91097, 25015964977), (91141, 1009477717), (91199, 537547),
   (91291, 142841), (91331, 1219816837), (91951, 3669101), (92033, 488353),
   (92203, 2086000673), (92233, 66025915381), (92243, 884056913), (92383, 1281331)]

private def block_89849_92507 : DivisorBlock 89849 92507 24 singleElevenObstructionRowCheck :=
  DivisorBlock.ofChecks rows_89849 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows_92507 : List (ℕ × ℕ) :=
  [(92507, 1389455141), (92557, 564227), (92593, 1681403), (92639, 148931),
   (92717, 91381), (92761, 39047), (92791, 56381667421), (92821, 671383),
   (92861, 10952769229), (92899, 801532573), (92941, 13704708097), (93113, 3750591641),
   (93383, 365471), (93407, 61939676213), (93481, 304439), (93491, 46883866681),
   (93493, 34487), (93607, 56377), (93683, 118589), (93719, 1062773461),
   (93787, 940120889), (93997, 1336253), (94007, 79943), (94049, 9557987)]

private def block_92507_94111 : DivisorBlock 92507 94111 24 singleElevenObstructionRowCheck :=
  DivisorBlock.ofChecks rows_92507 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows_94111 : List (ℕ × ℕ) :=
  [(94111, 3285419), (94121, 15350243), (94273, 3510937), (94327, 70667),
   (94349, 394409), (94399, 93763), (94447, 10379581), (94847, 2080363),
   (95287, 13937438917), (95311, 32363), (95383, 61687), (95701, 51899),
   (95783, 2725984181), (95987, 4852607), (96149, 1747988821), (96289, 1638838781),
   (96527, 92831560333), (97117, 25508362753), (97387, 122053), (97523, 50033),
   (97553, 1863073), (97577, 18418244213), (97777, 22277), (97829, 21059)]

private def block_94111_97859 : DivisorBlock 94111 97859 24 singleElevenObstructionRowCheck :=
  DivisorBlock.ofChecks rows_94111 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows_97859 : List (ℕ × ℕ) :=
  [(97859, 2644541617), (97861, 696719), (98011, 1439977613), (98323, 1268177),
   (98597, 2123909), (98729, 33204537281), (98837, 1252819), (98893, 3425651)]

private def block_97859_98953 : DivisorBlock 97859 98953 8 singleElevenObstructionRowCheck :=
  DivisorBlock.ofChecks rows_97859 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def block_71807_76847 : DivisorBlock 71807 76847 48 singleElevenObstructionRowCheck :=
  DivisorBlock.append (lo := 71807) (mid := 74209) (hi := 76847)
    (m := 24) (n := 24) (check := singleElevenObstructionRowCheck) block_71807_74209 block_74209_76847 (by decide) (by decide)

private def block_81083_86627 : DivisorBlock 81083 86627 48 singleElevenObstructionRowCheck :=
  DivisorBlock.append (lo := 81083) (mid := 83891) (hi := 86627)
    (m := 24) (n := 24) (check := singleElevenObstructionRowCheck) block_81083_83891 block_83891_86627 (by decide) (by decide)

private def block_76847_86627 : DivisorBlock 76847 86627 72 singleElevenObstructionRowCheck :=
  DivisorBlock.append (lo := 76847) (mid := 81083) (hi := 86627)
    (m := 24) (n := 48) (check := singleElevenObstructionRowCheck) block_76847_81083 block_81083_86627 (by decide) (by decide)

private def block_71807_86627 : DivisorBlock 71807 86627 120 singleElevenObstructionRowCheck :=
  DivisorBlock.append (lo := 71807) (mid := 76847) (hi := 86627)
    (m := 48) (n := 72) (check := singleElevenObstructionRowCheck) block_71807_76847 block_76847_86627 (by decide) (by decide)

private def block_86627_92507 : DivisorBlock 86627 92507 48 singleElevenObstructionRowCheck :=
  DivisorBlock.append (lo := 86627) (mid := 89849) (hi := 92507)
    (m := 24) (n := 24) (check := singleElevenObstructionRowCheck) block_86627_89849 block_89849_92507 (by decide) (by decide)

private def block_94111_98953 : DivisorBlock 94111 98953 32 singleElevenObstructionRowCheck :=
  DivisorBlock.append (lo := 94111) (mid := 97859) (hi := 98953)
    (m := 24) (n := 8) (check := singleElevenObstructionRowCheck) block_94111_97859 block_97859_98953 (by decide) (by decide)

private def block_92507_98953 : DivisorBlock 92507 98953 56 singleElevenObstructionRowCheck :=
  DivisorBlock.append (lo := 92507) (mid := 94111) (hi := 98953)
    (m := 24) (n := 32) (check := singleElevenObstructionRowCheck) block_92507_94111 block_94111_98953 (by decide) (by decide)

private def block_86627_98953 : DivisorBlock 86627 98953 104 singleElevenObstructionRowCheck :=
  DivisorBlock.append (lo := 86627) (mid := 92507) (hi := 98953)
    (m := 48) (n := 56) (check := singleElevenObstructionRowCheck) block_86627_92507 block_92507_98953 (by decide) (by decide)

def singleElevenObstructionsPart03 : DivisorBlock 71807 98953 224 singleElevenObstructionRowCheck :=
  DivisorBlock.append (lo := 71807) (mid := 86627) (hi := 98953)
    (m := 120) (n := 104) (check := singleElevenObstructionRowCheck) block_71807_86627 block_86627_98953 (by decide) (by decide)

#print axioms singleElevenObstructionsPart03

end OMA.Erdos1052Z11SingleElevenObstructionData
