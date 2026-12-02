import Erdos1052Z11NineThreeBinarySophiePairCheck

namespace OMA.Erdos1052Z11NineThreeBinarySophiePairData

open OMA.Erdos1052Z11NineThreeBinarySophiePairCheck (PairBlock)

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 13000000

private def rows0 : List (ℕ × ℕ × ℕ) :=
  [(55921, 577, 67), (55987, 5, 73), (56081, 97, 103), (56113, 577, 23),
   (56131, 881, 73), (56299, 37, 73), (56369, 97, 5), (56489, 241, 5),
   (56713, 433, 67), (56779, 67, 73), (56809, 1297, 5), (56827, 5, 4159),
   (56843, 463, 7), (56921, 241, 2557), (56963, 59, 7), (56993, 193, 23),
   (57073, 577, 23), (57139, 71, 73), (57179, 449, 7), (57241, 1297, 67),
   (57329, 97, 5), (57331, 509, 271)]

private def block0 : PairBlock 55921 57467 22 :=
  PairBlock.ofCheck rows0 (by decide +kernel) (by decide +kernel)

private def rows1 : List (ℕ × ℕ × ℕ) :=
  [(57467, 5, 7), (58099, 37, 73), (58153, 433, 59), (58169, 241, 5),
   (58211, 59, 7), (58313, 241, 23), (58441, 433, 157), (58451, 37, 7),
   (58603, 37, 73), (58937, 241, 103), (59009, 769, 5), (59011, 6911, 73),
   (59123, 12269, 7), (59273, 241, 23), (59281, 577, 23), (59387, 5, 7),
   (59443, 643, 73), (59467, 5, 73), (59611, 37, 73), (59651, 881, 7),
   (59753, 241, 103), (59771, 47, 7)]

private def block1 : PairBlock 57467 59921 22 :=
  PairBlock.ofCheck rows1 (by decide +kernel) (by decide +kernel)

private def rows2 : List (ℕ × ℕ × ℕ) :=
  [(59921, 97, 59), (59971, 37, 73), (60107, 5, 7), (60257, 193, 1277),
   (60331, 37, 73), (60449, 193, 5), (60521, 241, 157), (60889, 433, 5),
   (60937, 433, 59), (60953, 241, 23), (61043, 37, 7), (61603, 59, 73),
   (61609, 433, 5), (61729, 1153, 5), (61961, 241, 463), (61979, 37, 7),
   (62099, 163, 7), (62129, 97, 5), (62131, 37, 73), (62171, 719, 7),
   (62323, 67, 73), (62459, 71, 7)]

private def block2 : PairBlock 59921 62467 22 :=
  PairBlock.ofCheck rows2 (by decide +kernel) (by decide +kernel)

private def rows3 : List (ℕ × ℕ × ℕ) :=
  [(62467, 5, 73), (62473, 433, 59), (62851, 37, 73), (62969, 241, 5),
   (62987, 5, 7), (63211, 37, 73), (63443, 709, 7), (63467, 5, 7),
   (63521, 193, 199), (63587, 5, 7), (63601, 577, 883), (63611, 881, 7),
   (63659, 6271, 7), (63841, 1153, 67), (63857, 97, 23), (63907, 5, 73),
   (63929, 241, 5), (64187, 5, 7), (64283, 37, 7), (64627, 5, 73),
   (64633, 433, 67), (64667, 5, 7)]

private def block3 : PairBlock 62467 64747 22 :=
  PairBlock.ofCheck rows3 (by decide +kernel) (by decide +kernel)

private def rows4 : List (ℕ × ℕ × ℕ) :=
  [(64747, 5, 1783), (64921, 433, 8369), (64969, 433, 5), (65027, 5, 7),
   (65033, 241, 1049), (65129, 241, 5), (65419, 5009, 73), (65609, 241, 5),
   (65827, 5, 2593), (66107, 5, 7), (66161, 97, 443), (66347, 5, 7),
   (66449, 97, 5), (66569, 241, 5), (66683, 1373, 7), (66721, 1153, 421),
   (66947, 5, 7), (67049, 241, 5), (67121, 97, 163), (67187, 5, 7),
   (67273, 433, 67), (67339, 67, 2593)]

private def block4 : PairBlock 64747 67369 22 :=
  PairBlock.ofCheck rows4 (by decide +kernel) (by decide +kernel)

private def rows5 : List (ℕ × ℕ × ℕ) :=
  [(67369, 433, 5), (67433, 241, 59), (67481, 241, 199), (67489, 1153, 5),
   (67523, 37, 7), (67577, 241, 59), (67579, 1699, 73), (67723, 59, 73),
   (67961, 241, 443), (67987, 5, 2593), (68147, 5, 7), (68171, 37, 7),
   (68209, 577, 5), (68227, 5, 73), (68507, 5, 7), (68531, 37, 7),
   (68539, 37, 73), (68633, 241, 157), (68659, 67, 73), (68683, 37, 73),
   (68777, 241, 23), (68963, 37, 7)]

private def block5 : PairBlock 67369 69259 22 :=
  PairBlock.ofCheck rows5 (by decide +kernel) (by decide +kernel)

private def rows6 : List (ℕ × ℕ × ℕ) :=
  [(69259, 37, 73), (69481, 2161, 23), (69593, 241, 773), (69739, 71, 73),
   (69763, 37, 73), (69809, 97, 5), (69929, 241, 5), (70019, 71, 7),
   (70051, 37, 73), (70067, 5, 7), (70123, 37, 73), (70163, 367, 7),
   (70313, 241, 467), (70537, 433, 23), (70627, 5, 73), (70843, 37, 73),
   (70921, 2161, 157), (70937, 241, 5119), (71147, 5, 7), (71153, 97, 23),
   (71411, 37, 7), (71593, 433, 23)]

private def block6 : PairBlock 69259 71777 22 :=
  PairBlock.ofCheck rows6 (by decide +kernel) (by decide +kernel)

private def rows7 : List (ℕ × ℕ × ℕ) :=
  [(71777, 193, 23), (71849, 241, 5), (71963, 449, 7), (71971, 881, 73),
   (71987, 5, 7), (72089, 241, 5)]

private def block7 : PairBlock 71777 72161 6 :=
  PairBlock.ofCheck rows7 (by decide +kernel) (by decide +kernel)

def pairedRowsPart04 : PairBlock 55921 72161 160 :=
  (((block0).append (block1) (by decide) (by decide)).append ((block2).append (block3) (by decide) (by decide)) (by decide) (by decide)).append (((block4).append (block5) (by decide) (by decide)).append ((block6).append (block7) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)

#print axioms pairedRowsPart04

end OMA.Erdos1052Z11NineThreeBinarySophiePairData
