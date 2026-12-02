import Erdos1052Z11NineThreeBinarySophiePairCheck

namespace OMA.Erdos1052Z11NineThreeBinarySophiePairData

open OMA.Erdos1052Z11NineThreeBinarySophiePairCheck (PairBlock)

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 13000000

private def rows0 : List (ℕ × ℕ × ℕ) :=
  [(42307, 5, 73), (42331, 37, 73), (42457, 433, 67), (42467, 5, 7),
   (42641, 97, 23), (42649, 433, 5), (42683, 37, 7), (42923, 18517, 7),
   (43291, 449, 271), (43331, 37, 7), (43579, 47, 487), (43651, 443, 271),
   (43793, 97, 23), (43801, 433, 1213), (44041, 433, 67), (44131, 37, 73),
   (44417, 769, 2357), (44483, 37, 7), (44497, 10369, 23), (44507, 5, 7),
   (44563, 37, 73), (44579, 14249, 7)]

private def block0 : PairBlock 42307 44657 22 :=
  PairBlock.ofCheck rows0 (by decide +kernel) (by decide +kernel)

private def rows1 : List (ℕ × ℕ × ℕ) :=
  [(44657, 97, 103), (44683, 47, 73), (44819, 71, 7), (44851, 37, 73),
   (44867, 5, 7), (44963, 6451, 7), (44987, 5, 7), (45121, 3457, 223),
   (45131, 37, 7), (45307, 5, 2593), (45427, 5, 73), (45553, 577, 23),
   (45667, 5, 6967), (45673, 433, 9043), (45707, 5, 7), (45737, 241, 163),
   (45817, 433, 23), (45833, 241, 311), (45841, 577, 269), (45953, 769, 971),
   (46049, 193, 5), (46219, 37, 73)]

private def block1 : PairBlock 44657 46273 22 :=
  PairBlock.ofCheck rows1 (by decide +kernel) (by decide +kernel)

private def rows2 : List (ℕ × ℕ × ℕ) :=
  [(46273, 3457, 157), (46307, 5, 7), (46499, 37, 7), (46523, 47, 7),
   (46601, 241, 23), (46633, 433, 4931), (46649, 241, 5), (46681, 433, 67),
   (46811, 1153, 7), (47041, 3457, 23), (47137, 1153, 23), (47147, 5, 7),
   (47161, 2161, 59), (47363, 37, 7), (47419, 19661, 73), (47441, 97, 6389),
   (47513, 241, 103), (47609, 241, 5), (47659, 37, 73), (47843, 163, 7),
   (48049, 577, 5), (48163, 37, 73)]

private def block2 : PairBlock 46273 48193 22 :=
  PairBlock.ofCheck rows2 (by decide +kernel) (by decide +kernel)

private def rows3 : List (ℕ × ℕ × ℕ) :=
  [(48193, 3457, 23), (48299, 37, 7), (48353, 193, 157), (48649, 433, 5),
   (48859, 67, 73), (48883, 37, 73), (49009, 577, 5), (49019, 37, 7),
   (49043, 191, 7), (49417, 433, 23), (49499, 2423, 7), (49529, 241, 5),
   (49531, 37, 73), (49627, 5, 2593), (49667, 5, 7), (49787, 5, 7),
   (49811, 37, 7), (49921, 18433, 421), (49993, 433, 983), (50153, 241, 223),
   (50329, 1297, 5), (50377, 433, 67)]

private def block3 : PairBlock 48193 50387 22 :=
  PairBlock.ofCheck rows3 (by decide +kernel) (by decide +kernel)

private def rows4 : List (ℕ × ℕ × ℕ) :=
  [(50387, 5, 7), (50441, 241, 839), (50459, 37, 7), (50539, 37, 73),
   (50587, 5, 73), (50627, 5, 7), (50723, 443, 7), (50777, 241, 103),
   (50867, 5, 7), (50873, 241, 59), (50929, 577, 5), (51001, 433, 23),
   (51169, 1153, 5), (51217, 577, 9839), (51347, 5, 7), (51449, 241, 5),
   (51473, 97, 157), (51577, 433, 157), (51593, 241, 103), (51673, 433, 467),
   (51683, 37, 7), (51803, 449, 7)]

private def block4 : PairBlock 50387 51827 22 :=
  PairBlock.ofCheck rows4 (by decide +kernel) (by decide +kernel)

private def rows5 : List (ℕ × ℕ × ℕ) :=
  [(51827, 5, 7), (51859, 47, 6967), (51929, 241, 5), (52067, 5, 7),
   (52153, 433, 23), (52201, 2161, 157), (52289, 7297, 5), (52291, 67, 271),
   (52313, 241, 311), (52321, 1153, 23), (52379, 71, 7), (52627, 5, 73),
   (52697, 241, 2633), (52721, 97, 157), (52747, 5, 73), (52769, 193, 5),
   (52937, 241, 23), (52963, 47, 73), (53089, 1153, 5), (53147, 5, 7),
   (53267, 5, 7), (53419, 37, 73)]

private def block5 : PairBlock 51827 53609 22 :=
  PairBlock.ofCheck rows5 (by decide +kernel) (by decide +kernel)

private def rows6 : List (ℕ × ℕ × ℕ) :=
  [(53609, 241, 5), (53633, 769, 103), (53699, 37, 7), (53897, 241, 2753),
   (53899, 883, 73), (54049, 1153, 5), (54121, 433, 59), (54251, 47, 7),
   (54347, 5, 7), (54371, 881, 7), (54401, 769, 2161), (54403, 67, 73),
   (54409, 433, 5), (54419, 37, 7), (54521, 241, 23), (54563, 37, 7),
   (54851, 37, 7), (55057, 577, 23), (55217, 97, 157), (55249, 577, 5),
   (55291, 37, 73), (55339, 59, 73)]

private def block6 : PairBlock 53609 55529 22 :=
  PairBlock.ofCheck rows6 (by decide +kernel) (by decide +kernel)

private def rows7 : List (ℕ × ℕ × ℕ) :=
  [(55529, 241, 5), (55547, 5, 7), (55619, 163, 7), (55691, 881, 7),
   (55787, 5, 7), (55817, 241, 661)]

private def block7 : PairBlock 55529 55921 6 :=
  PairBlock.ofCheck rows7 (by decide +kernel) (by decide +kernel)

def pairedRowsPart03 : PairBlock 42307 55921 160 :=
  (((block0).append (block1) (by decide) (by decide)).append ((block2).append (block3) (by decide) (by decide)) (by decide) (by decide)).append (((block4).append (block5) (by decide) (by decide)).append ((block6).append (block7) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)

#print axioms pairedRowsPart03

end OMA.Erdos1052Z11NineThreeBinarySophiePairData
