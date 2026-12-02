import Erdos1052Z11SingleElevenObstructionCheck
import Erdos1052Z11NearElevenSmallDivisorBlocks

namespace OMA.Erdos1052Z11SingleElevenObstructionData

open OMA.Erdos1052Z11NearElevenSmallDivisorBlocks (DivisorBlock)

set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 12000000

private def rows_191 : List (ℕ × ℕ) :=
  [(277, 17460973), (281, 336109), (283, 3210353), (347, 55143853),
   (463, 174515813), (613, 4871057), (659, 12352297), (811, 2219797),
   (1117, 9248761), (1151, 12983281), (1171, 737847101), (1201, 224654257),
   (1289, 134710813), (1439, 755072081), (1487, 39461), (1493, 32327),
   (1523, 62936453), (1621, 810151), (1801, 1779161), (2011, 198461569),
   (2053, 479441), (2143, 20495653), (2377, 1128561569), (2423, 33776621)]

private def block_191_2459 : DivisorBlock 191 2459 24 singleElevenObstructionRowCheck :=
  DivisorBlock.ofChecks rows_191 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows_2459 : List (ℕ × ℕ) :=
  [(2459, 404249), (2503, 25439), (2671, 271879), (2687, 268528033),
   (2719, 104931649), (2803, 10212751), (2963, 2129306617), (2971, 16874069),
   (3061, 17862001), (3251, 1218968953), (3329, 60497), (3359, 28547),
   (3527, 115853), (3529, 38299), (3767, 236723), (3881, 51819113),
   (4013, 2105284009), (4021, 527941217), (4231, 11334749), (4243, 792703),
   (4271, 712409), (4337, 2383487), (4363, 38749), (4409, 63154517)]

private def block_2459_4483 : DivisorBlock 2459 4483 24 singleElevenObstructionRowCheck :=
  DivisorBlock.ofChecks rows_2459 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows_4483 : List (ℕ × ℕ) :=
  [(4483, 2062009), (4507, 351401777), (4523, 806921293), (4673, 854383),
   (4703, 1300718117), (4799, 553363093), (4817, 328037701), (4861, 52951),
   (4951, 776891117), (5303, 12404677), (5309, 8677261), (5351, 4638653477),
   (5399, 59141), (5431, 584099), (5519, 983791), (5623, 733486613),
   (5641, 2568331), (5737, 64333), (5743, 1191856277), (6043, 90847),
   (6143, 363395309), (6203, 8714789), (6257, 455659769), (6287, 304151)]

private def block_4483_6317 : DivisorBlock 4483 6317 24 singleElevenObstructionRowCheck :=
  DivisorBlock.ofChecks rows_4483 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows_6317 : List (ℕ × ℕ) :=
  [(6317, 59657749), (6323, 82907177), (6329, 188806729), (6353, 7661833),
   (6427, 203911), (6733, 51899), (6791, 21817), (6857, 110863),
   (6869, 803939), (6899, 72439501), (6947, 75337), (6967, 1055863),
   (7193, 939290713), (7207, 32297), (7247, 29129), (7297, 8879503),
   (7577, 78467413), (7591, 260735669), (7793, 19855993), (7867, 124896493),
   (7883, 1140493), (8009, 394202981), (8123, 15122143), (8191, 351033497)]

private def block_6317_8221 : DivisorBlock 6317 8221 24 singleElevenObstructionRowCheck :=
  DivisorBlock.ofChecks rows_6317 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows_8221 : List (ℕ × ℕ) :=
  [(8221, 152389), (8263, 5565064397), (8423, 6109639897), (8513, 159769),
   (8521, 58391), (8581, 1401277301), (8647, 215279), (8803, 331732253),
   (8837, 556059389), (9109, 10430191), (9241, 3053629), (9377, 145193),
   (9431, 26501), (9433, 112856413), (9643, 165941), (9661, 330793),
   (9739, 602727233), (9859, 250931269), (10007, 2265824969), (10133, 614881),
   (10487, 292545353), (10499, 197885153), (10723, 1926241), (10753, 6505392953)]

private def block_8221_10861 : DivisorBlock 8221 10861 24 singleElevenObstructionRowCheck :=
  DivisorBlock.ofChecks rows_8221 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows_10861 : List (ℕ × ℕ) :=
  [(10861, 451513493), (10889, 40627), (10973, 991783633), (10987, 12395483),
   (11117, 5841587), (11173, 201007), (11321, 21379), (11383, 301922693),
   (11423, 9416137), (11447, 218857), (11503, 112269281), (11593, 548557),
   (11731, 165161), (11743, 43397), (11927, 291114217), (11969, 3000931),
   (12163, 23417), (12203, 226634117), (12211, 896927), (12253, 2455550213),
   (12263, 579613), (12527, 4520279), (12589, 25013), (12653, 81563)]

private def block_10861_12799 : DivisorBlock 10861 12799 24 singleElevenObstructionRowCheck :=
  DivisorBlock.ofChecks rows_10861 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows_12799 : List (ℕ × ℕ) :=
  [(12799, 957979553), (12823, 2574345481), (12841, 97453), (12967, 1644079),
   (13043, 9449267), (13121, 37633), (13187, 8401681), (13451, 884743),
   (13499, 134720021), (13597, 21059), (13681, 126517), (13763, 2085039449),
   (13873, 10057869509), (14197, 132697), (14437, 2221045829), (14489, 29389),
   (14519, 447185201), (14533, 272232157), (14543, 242197), (14723, 492337121),
   (14753, 9067141), (14983, 90313), (15121, 442397), (15193, 2451117077)]

private def block_12799_15199 : DivisorBlock 12799 15199 24 singleElevenObstructionRowCheck :=
  DivisorBlock.ofChecks rows_12799 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows_15199 : List (ℕ × ℕ) :=
  [(15199, 623437), (15373, 561421961), (15427, 59357), (15527, 476249),
   (15679, 1840453), (15761, 8938331), (15823, 325637341), (15901, 34913),
   (15991, 38917), (16249, 153133), (16823, 10941881077), (16927, 33457),
   (16993, 32341), (17077, 27539), (17107, 50551), (17117, 340559833),
   (17231, 155010077), (17341, 36691), (17383, 52289), (17401, 939229),
   (17489, 8449957), (17791, 339238789), (17837, 30319), (17903, 1464959)]

private def block_15199_17971 : DivisorBlock 15199 17971 24 singleElevenObstructionRowCheck :=
  DivisorBlock.ofChecks rows_15199 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows_17971 : List (ℕ × ℕ) :=
  [(17971, 196379), (18059, 19938661), (18169, 377043089), (18217, 2889287),
   (18269, 11891072873), (18311, 163637), (18353, 753023), (18413, 293999),
   (18451, 152753), (19211, 7527945617), (19231, 5431219), (19249, 52267),
   (19391, 168527), (19429, 171363781), (19687, 2314951), (19753, 294499),
   (19819, 42373), (19889, 8044464053), (19963, 25577), (20177, 340910593),
   (20353, 304806529), (20411, 1300017413), (20441, 1457443301), (20479, 5731571)]

private def block_17971_20693 : DivisorBlock 17971 20693 24 singleElevenObstructionRowCheck :=
  DivisorBlock.ofChecks rows_17971 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows_20693 : List (ℕ × ℕ) :=
  [(20693, 1624897133), (20731, 158663), (20857, 53819), (21269, 197117),
   (21347, 180595621), (21379, 2140636513), (21517, 4137460897), (21521, 116903)]

private def block_20693_21587 : DivisorBlock 20693 21587 8 singleElevenObstructionRowCheck :=
  DivisorBlock.ofChecks rows_20693 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def block_191_4483 : DivisorBlock 191 4483 48 singleElevenObstructionRowCheck :=
  DivisorBlock.append (lo := 191) (mid := 2459) (hi := 4483)
    (m := 24) (n := 24) (check := singleElevenObstructionRowCheck) block_191_2459 block_2459_4483 (by decide) (by decide)

private def block_6317_10861 : DivisorBlock 6317 10861 48 singleElevenObstructionRowCheck :=
  DivisorBlock.append (lo := 6317) (mid := 8221) (hi := 10861)
    (m := 24) (n := 24) (check := singleElevenObstructionRowCheck) block_6317_8221 block_8221_10861 (by decide) (by decide)

private def block_4483_10861 : DivisorBlock 4483 10861 72 singleElevenObstructionRowCheck :=
  DivisorBlock.append (lo := 4483) (mid := 6317) (hi := 10861)
    (m := 24) (n := 48) (check := singleElevenObstructionRowCheck) block_4483_6317 block_6317_10861 (by decide) (by decide)

private def block_191_10861 : DivisorBlock 191 10861 120 singleElevenObstructionRowCheck :=
  DivisorBlock.append (lo := 191) (mid := 4483) (hi := 10861)
    (m := 48) (n := 72) (check := singleElevenObstructionRowCheck) block_191_4483 block_4483_10861 (by decide) (by decide)

private def block_10861_15199 : DivisorBlock 10861 15199 48 singleElevenObstructionRowCheck :=
  DivisorBlock.append (lo := 10861) (mid := 12799) (hi := 15199)
    (m := 24) (n := 24) (check := singleElevenObstructionRowCheck) block_10861_12799 block_12799_15199 (by decide) (by decide)

private def block_17971_21587 : DivisorBlock 17971 21587 32 singleElevenObstructionRowCheck :=
  DivisorBlock.append (lo := 17971) (mid := 20693) (hi := 21587)
    (m := 24) (n := 8) (check := singleElevenObstructionRowCheck) block_17971_20693 block_20693_21587 (by decide) (by decide)

private def block_15199_21587 : DivisorBlock 15199 21587 56 singleElevenObstructionRowCheck :=
  DivisorBlock.append (lo := 15199) (mid := 17971) (hi := 21587)
    (m := 24) (n := 32) (check := singleElevenObstructionRowCheck) block_15199_17971 block_17971_21587 (by decide) (by decide)

private def block_10861_21587 : DivisorBlock 10861 21587 104 singleElevenObstructionRowCheck :=
  DivisorBlock.append (lo := 10861) (mid := 15199) (hi := 21587)
    (m := 48) (n := 56) (check := singleElevenObstructionRowCheck) block_10861_15199 block_15199_21587 (by decide) (by decide)

def singleElevenObstructionsPart00 : DivisorBlock 191 21587 224 singleElevenObstructionRowCheck :=
  DivisorBlock.append (lo := 191) (mid := 10861) (hi := 21587)
    (m := 120) (n := 104) (check := singleElevenObstructionRowCheck) block_191_10861 block_10861_21587 (by decide) (by decide)

#print axioms singleElevenObstructionsPart00

end OMA.Erdos1052Z11SingleElevenObstructionData
