import Erdos1052Z11SingleElevenObstructionCheck
import Erdos1052Z11NearElevenSmallDivisorBlocks

namespace OMA.Erdos1052Z11SingleElevenObstructionData

open OMA.Erdos1052Z11NearElevenSmallDivisorBlocks (DivisorBlock)

set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 12000000

private def rows_47533 : List (ℕ × ℕ) :=
  [(47533, 43274803729), (47623, 22573), (47639, 1864590461), (47711, 704214361),
   (47737, 2119713749), (47917, 110863), (47933, 3379276501), (47981, 1223527),
   (48017, 4848839), (48073, 39107), (48239, 1404912637), (48247, 21937),
   (48397, 566244901), (48479, 3705281), (48593, 25891516633), (48619, 26971487489),
   (48787, 3128027293), (49121, 414384757), (49139, 12547348817), (49223, 75583),
   (49297, 2186563), (49339, 121843), (49463, 76507), (49669, 4825442689)]

private def block_47533_49801 : DivisorBlock 47533 49801 24 singleElevenObstructionRowCheck :=
  DivisorBlock.ofChecks rows_47533 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows_49801 : List (ℕ × ℕ) :=
  [(49801, 8328847), (49843, 1382819), (49877, 2627297), (49921, 31391),
   (50023, 200983), (50047, 487429), (50341, 36478699513), (50539, 229037),
   (50581, 55787), (50707, 100649), (50753, 22812458441), (50767, 210401),
   (51001, 21221), (51151, 46861), (51257, 4095823), (51283, 54869),
   (51421, 8129660101), (51719, 1756790993), (51827, 1306007), (51829, 14033220041),
   (51859, 734497), (51893, 233141), (51941, 157933), (52009, 1452907)]

private def block_49801_52153 : DivisorBlock 49801 52153 24 singleElevenObstructionRowCheck :=
  DivisorBlock.ofChecks rows_49801 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows_52153 : List (ℕ × ℕ) :=
  [(52153, 61723), (52163, 96799), (52291, 32327), (52571, 86399),
   (52697, 2718557), (52733, 2512943), (53003, 40483), (53101, 85103),
   (53129, 178397), (53239, 511094401), (53267, 65413), (53279, 425899),
   (53551, 15222835669), (53657, 1639972549), (53813, 12745891), (53959, 2107669),
   (53987, 27799), (54013, 70583), (54049, 213821), (54139, 33359),
   (54217, 3451453), (54319, 784366361), (54377, 6651177133), (54443, 48751)]

private def block_52153_54541 : DivisorBlock 52153 54541 24 singleElevenObstructionRowCheck :=
  DivisorBlock.ofChecks rows_52153 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows_54541 : List (ℕ × ℕ) :=
  [(54541, 1708169), (54727, 2000659), (54881, 4598213), (54917, 37181),
   (55103, 1320267881), (55213, 2066683), (55243, 2135213), (55313, 786013),
   (55469, 1021123), (55639, 28921), (55889, 5856049421), (55901, 65447),
   (56009, 38717453449), (56041, 1201967369), (56101, 4940254061), (56149, 366703),
   (56401, 11803489), (56611, 2538281), (56687, 2213513977), (56713, 711187),
   (56731, 610879), (56773, 1011221), (56909, 32327), (56951, 75869)]

private def block_54541_57283 : DivisorBlock 54541 57283 24 singleElevenObstructionRowCheck :=
  DivisorBlock.ofChecks rows_54541 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows_57283 : List (ℕ × ℕ) :=
  [(57283, 133631), (57751, 1286837), (57793, 1339179397), (57809, 3361753),
   (57977, 288551), (58027, 92143), (58057, 7190377), (58129, 54503),
   (58207, 1165643), (58337, 882055441), (58403, 635983), (58439, 633946273),
   (58603, 49739), (58631, 51899), (58699, 95441), (58741, 41969),
   (59021, 132329), (59083, 99079), (59209, 5015475973), (59263, 4673717233),
   (59453, 54999494677), (59663, 3970711), (59669, 291337), (60091, 111973)]

private def block_57283_60223 : DivisorBlock 57283 60223 24 singleElevenObstructionRowCheck :=
  DivisorBlock.ofChecks rows_57283 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows_60223 : List (ℕ × ℕ) :=
  [(60223, 33457), (60293, 100411), (60383, 46601425613), (60497, 28759),
   (60937, 1003241), (61091, 2348093677), (61141, 275129), (61211, 11167824529),
   (61463, 10446497333), (61469, 5670638189), (61583, 35023), (61603, 96323),
   (61643, 635169473), (61657, 82531), (61813, 2179279129), (62099, 46309),
   (62129, 27109), (62191, 33457), (62423, 645023), (62633, 33773),
   (62659, 13263931), (62687, 768107), (62701, 2072895061), (62981, 6927910001)]

private def block_60223_62983 : DivisorBlock 60223 62983 24 singleElevenObstructionRowCheck :=
  DivisorBlock.ofChecks rows_60223 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows_62983 : List (ℕ × ℕ) :=
  [(62983, 652251949), (62989, 10670840513), (63199, 202087), (63533, 48479),
   (63709, 8688013), (63727, 348563), (63773, 1958959), (63907, 735441757),
   (64007, 5008483), (64019, 941079301), (64081, 259829), (64091, 575280817),
   (64187, 4427069), (64217, 10588421), (64283, 21788851417), (64567, 1232971433),
   (64591, 31307), (64871, 35593), (64901, 2115049), (64921, 1565141),
   (64969, 49799518129), (65123, 1559826097), (65293, 2080157), (65353, 31333)]

private def block_62983_65423 : DivisorBlock 62983 65423 24 singleElevenObstructionRowCheck :=
  DivisorBlock.ofChecks rows_62983 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows_65423 : List (ℕ × ℕ) :=
  [(65423, 7498260877), (65599, 449419), (65629, 322549), (65843, 2119763),
   (65881, 25391), (66037, 79999), (66107, 32609), (66343, 49789360013),
   (66359, 86371), (66523, 1365583), (66529, 1433129), (66593, 111229),
   (66853, 655426813), (66923, 34381), (66931, 23027), (66943, 51969189761),
   (67043, 2035425481), (67411, 2448973), (67489, 305111), (67589, 685381),
   (67651, 2686556513), (68053, 612477001), (68239, 23873), (68443, 1511221441)]

private def block_65423_68447 : DivisorBlock 65423 68447 24 singleElevenObstructionRowCheck :=
  DivisorBlock.ofChecks rows_65423 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows_68447 : List (ℕ × ℕ) :=
  [(68447, 3863696257), (68473, 1235933), (68597, 4015942769), (68699, 32081883409),
   (68711, 5109349961), (68737, 1158080977), (68749, 480853), (68777, 35603),
   (69119, 46757), (69259, 34589), (69379, 732642241), (69493, 4862564197),
   (69653, 3205152449), (69763, 125627), (69827, 1750423237), (69833, 33889),
   (69929, 71194155469), (70001, 606311), (70207, 29423), (70381, 324299),
   (70627, 99623), (70657, 918258373), (70753, 1070917409), (70841, 2287183)]

private def block_68447_70849 : DivisorBlock 68447 70849 24 singleElevenObstructionRowCheck :=
  DivisorBlock.ofChecks rows_68447 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows_70849 : List (ℕ × ℕ) :=
  [(70849, 185153), (71039, 2357642333), (71147, 158419), (71261, 65167),
   (71327, 30915118957), (71593, 23459), (71663, 6215475317), (71719, 19747970089)]

private def block_70849_71807 : DivisorBlock 70849 71807 8 singleElevenObstructionRowCheck :=
  DivisorBlock.ofChecks rows_70849 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def block_47533_52153 : DivisorBlock 47533 52153 48 singleElevenObstructionRowCheck :=
  DivisorBlock.append (lo := 47533) (mid := 49801) (hi := 52153)
    (m := 24) (n := 24) (check := singleElevenObstructionRowCheck) block_47533_49801 block_49801_52153 (by decide) (by decide)

private def block_54541_60223 : DivisorBlock 54541 60223 48 singleElevenObstructionRowCheck :=
  DivisorBlock.append (lo := 54541) (mid := 57283) (hi := 60223)
    (m := 24) (n := 24) (check := singleElevenObstructionRowCheck) block_54541_57283 block_57283_60223 (by decide) (by decide)

private def block_52153_60223 : DivisorBlock 52153 60223 72 singleElevenObstructionRowCheck :=
  DivisorBlock.append (lo := 52153) (mid := 54541) (hi := 60223)
    (m := 24) (n := 48) (check := singleElevenObstructionRowCheck) block_52153_54541 block_54541_60223 (by decide) (by decide)

private def block_47533_60223 : DivisorBlock 47533 60223 120 singleElevenObstructionRowCheck :=
  DivisorBlock.append (lo := 47533) (mid := 52153) (hi := 60223)
    (m := 48) (n := 72) (check := singleElevenObstructionRowCheck) block_47533_52153 block_52153_60223 (by decide) (by decide)

private def block_60223_65423 : DivisorBlock 60223 65423 48 singleElevenObstructionRowCheck :=
  DivisorBlock.append (lo := 60223) (mid := 62983) (hi := 65423)
    (m := 24) (n := 24) (check := singleElevenObstructionRowCheck) block_60223_62983 block_62983_65423 (by decide) (by decide)

private def block_68447_71807 : DivisorBlock 68447 71807 32 singleElevenObstructionRowCheck :=
  DivisorBlock.append (lo := 68447) (mid := 70849) (hi := 71807)
    (m := 24) (n := 8) (check := singleElevenObstructionRowCheck) block_68447_70849 block_70849_71807 (by decide) (by decide)

private def block_65423_71807 : DivisorBlock 65423 71807 56 singleElevenObstructionRowCheck :=
  DivisorBlock.append (lo := 65423) (mid := 68447) (hi := 71807)
    (m := 24) (n := 32) (check := singleElevenObstructionRowCheck) block_65423_68447 block_68447_71807 (by decide) (by decide)

private def block_60223_71807 : DivisorBlock 60223 71807 104 singleElevenObstructionRowCheck :=
  DivisorBlock.append (lo := 60223) (mid := 65423) (hi := 71807)
    (m := 48) (n := 56) (check := singleElevenObstructionRowCheck) block_60223_65423 block_65423_71807 (by decide) (by decide)

def singleElevenObstructionsPart02 : DivisorBlock 47533 71807 224 singleElevenObstructionRowCheck :=
  DivisorBlock.append (lo := 47533) (mid := 60223) (hi := 71807)
    (m := 120) (n := 104) (check := singleElevenObstructionRowCheck) block_47533_60223 block_60223_71807 (by decide) (by decide)

#print axioms singleElevenObstructionsPart02

end OMA.Erdos1052Z11SingleElevenObstructionData
