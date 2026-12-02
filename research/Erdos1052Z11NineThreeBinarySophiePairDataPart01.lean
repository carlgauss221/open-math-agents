import Erdos1052Z11NineThreeBinarySophiePairCheck

namespace OMA.Erdos1052Z11NineThreeBinarySophiePairData

open OMA.Erdos1052Z11NineThreeBinarySophiePairCheck (PairBlock)

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 13000000

private def rows0 : List (ℕ × ℕ × ℕ) :=
  [(16747, 5, 73), (16787, 5, 7), (16921, 2161, 839), (16979, 37, 7),
   (16987, 5, 73), (17041, 577, 23), (17107, 5, 73), (17377, 1153, 67),
   (17483, 37, 7), (17489, 97, 5), (17609, 241, 5), (17659, 71, 487),
   (17681, 97, 929), (17707, 5, 73), (17747, 5, 7), (17761, 1153, 8353),
   (17827, 5, 73), (17939, 71, 7), (18097, 577, 23), (18169, 433, 5),
   (18211, 37, 73), (18371, 47, 7)]

private def block0 : PairBlock 16747 18451 22 :=
  PairBlock.ofCheck rows0 (by decide +kernel) (by decide +kernel)

private def rows1 : List (ℕ × ℕ × ℕ) :=
  [(18451, 59, 271), (18457, 433, 443), (18521, 241, 163), (18539, 59, 7),
   (18899, 443, 7), (19073, 769, 223), (19139, 37, 7), (19259, 797, 7),
   (19403, 191, 7), (19507, 5, 73), (19571, 37, 7), (19577, 241, 269),
   (19753, 433, 67), (19763, 971, 7), (19793, 97, 311), (19819, 67, 2593),
   (19961, 241, 157), (20051, 881, 7), (20113, 577, 23), (20393, 241, 599),
   (20521, 1297, 421), (20611, 67, 271)]

private def block1 : PairBlock 18451 20707 22 :=
  PairBlock.ofCheck rows1 (by decide +kernel) (by decide +kernel)

private def rows2 : List (ℕ × ℕ × ℕ) :=
  [(20707, 5, 73), (20747, 5, 7), (20753, 97, 199), (20849, 97, 5),
   (20857, 433, 2357), (20873, 241, 797), (20963, 709, 7), (21019, 37, 73),
   (21067, 5, 73), (21169, 10369, 5), (21179, 3463, 7), (21227, 5, 7),
   (21323, 59, 7), (21347, 5, 7), (21481, 433, 1523), (21499, 47, 73),
   (21617, 97, 23), (21683, 47, 7), (21739, 37, 73), (21881, 241, 23),
   (21937, 577, 157), (21977, 241, 1277)]

private def block2 : PairBlock 20707 22003 22 :=
  PairBlock.ofCheck rows2 (by decide +kernel) (by decide +kernel)

private def rows3 : List (ℕ × ℕ × ℕ) :=
  [(22003, 487, 73), (22051, 47, 271), (22171, 37, 73), (22273, 18433, 311),
   (22283, 1607, 7), (22441, 433, 7309), (22531, 37, 73), (22691, 881, 7),
   (22739, 37, 7), (22811, 37, 7), (22907, 5, 7), (22961, 97, 19079),
   (23017, 433, 23), (23081, 241, 157), (23099, 37, 7), (23209, 433, 5),
   (23227, 5, 73), (23369, 241, 5), (23531, 37, 7), (23539, 37, 73),
   (23603, 37, 7), (23633, 97, 23)]

private def block3 : PairBlock 22003 23747 22 :=
  PairBlock.ofCheck rows3 (by decide +kernel) (by decide +kernel)

private def rows4 : List (ℕ × ℕ × ℕ) :=
  [(23747, 5, 7), (23753, 241, 1511), (23971, 37, 73), (24019, 59, 73),
   (24097, 1153, 2377), (24137, 241, 661), (24169, 433, 5), (24179, 37, 7),
   (24203, 443, 7), (24281, 241, 59), (24329, 241, 5), (24659, 71, 7),
   (24809, 241, 5), (24889, 433, 5), (24907, 5, 73), (24923, 449, 7),
   (24971, 37, 7), (24977, 97, 59), (25121, 193, 59), (25169, 97, 5),
   (25171, 5527, 73), (25219, 71, 2593)]

private def block4 : PairBlock 23747 25307 22 :=
  PairBlock.ofCheck rows4 (by decide +kernel) (by decide +kernel)

private def rows5 : List (ℕ × ℕ × ℕ) :=
  [(25307, 5, 7), (25657, 433, 23), (25747, 5, 73), (25763, 37, 7),
   (25841, 97, 23), (25867, 5, 2593), (25969, 577, 5), (26107, 5, 73),
   (26203, 37, 73), (26209, 12097, 5), (26249, 241, 5), (26267, 5, 7),
   (26297, 241, 103), (26387, 5, 7), (26489, 241, 5), (26627, 5, 7),
   (26683, 67, 73), (26699, 37, 7), (26801, 97, 23), (26833, 577, 59),
   (26947, 5, 2593), (27059, 37, 7)]

private def block5 : PairBlock 25307 27067 22 :=
  PairBlock.ofCheck rows5 (by decide +kernel) (by decide +kernel)

private def rows6 : List (ℕ × ℕ × ℕ) :=
  [(27067, 5, 73), (27337, 433, 23), (27361, 8641, 223), (27409, 577, 5),
   (27449, 241, 5), (27529, 433, 5), (27673, 433, 59), (27689, 241, 5),
   (27809, 193, 5), (27827, 5, 7), (27947, 5, 7), (28019, 71, 7),
   (28201, 433, 67), (28283, 37, 7), (28547, 5, 7), (28579, 37, 73),
   (28627, 5, 73), (28649, 241, 5), (28771, 7001, 73), (28817, 97, 929),
   (28921, 433, 23), (28961, 193, 2381)]

private def block6 : PairBlock 27067 29027 22 :=
  PairBlock.ofCheck rows6 (by decide +kernel) (by decide +kernel)

private def rows7 : List (ℕ × ℕ × ℕ) :=
  [(29027, 5, 7), (29129, 241, 5), (29147, 5, 7), (29153, 193, 59),
   (29209, 433, 5), (29387, 5, 7)]

private def block7 : PairBlock 29027 29401 6 :=
  PairBlock.ofCheck rows7 (by decide +kernel) (by decide +kernel)

def pairedRowsPart01 : PairBlock 16747 29401 160 :=
  (((block0).append (block1) (by decide) (by decide)).append ((block2).append (block3) (by decide) (by decide)) (by decide) (by decide)).append (((block4).append (block5) (by decide) (by decide)).append ((block6).append (block7) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)

#print axioms pairedRowsPart01

end OMA.Erdos1052Z11NineThreeBinarySophiePairData
