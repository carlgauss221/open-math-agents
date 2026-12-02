import Erdos1052Z11NineThreeBinarySophiePairCheck

namespace OMA.Erdos1052Z11NineThreeBinarySophiePairData

open OMA.Erdos1052Z11NineThreeBinarySophiePairCheck (PairBlock)

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 13000000

private def rows0 : List (ℕ × ℕ × ℕ) :=
  [(2521, 2161, 23), (2659, 37, 73), (2699, 14347, 7), (2843, 1951, 7),
   (2971, 449, 1783), (3011, 37, 7), (3019, 37, 73), (3041, 193, 23),
   (3083, 37, 7), (3217, 577, 23), (3251, 463, 7), (3257, 241, 2381),
   (3361, 1153, 797), (3571, 1373, 73), (3617, 193, 163), (3673, 1297, 311),
   (3761, 97, 929), (3929, 241, 5), (3947, 5, 7), (4019, 37, 7),
   (4099, 37, 73), (4153, 433, 157)]

private def block0 : PairBlock 2503 4211 22 :=
  PairBlock.ofCheck rows0 (by decide +kernel) (by decide +kernel)

private def rows1 : List (ℕ × ℕ × ℕ) :=
  [(4211, 881, 7), (4241, 97, 59), (4243, 37, 73), (4451, 37, 7),
   (4547, 5, 7), (4561, 577, 59), (4651, 881, 73), (4657, 577, 14389),
   (4793, 241, 59), (5081, 241, 103), (5099, 37, 7), (5147, 5, 7),
   (5227, 5, 73), (5323, 37, 73), (5641, 433, 269), (5801, 241, 2557),
   (5827, 5, 73), (5987, 5, 7), (6011, 59, 7), (6217, 433, 23),
   (6323, 37, 7), (6569, 241, 5)]

private def block1 : PairBlock 4211 6619 22 :=
  PairBlock.ofCheck rows1 (by decide +kernel) (by decide +kernel)

private def rows2 : List (ℕ × ℕ × ℕ) :=
  [(6619, 37, 73), (6689, 193, 5), (6691, 37, 73), (6737, 97, 23),
   (6779, 47, 7), (6907, 5, 73), (6961, 577, 157), (7019, 71, 7),
   (7211, 367, 7), (7243, 191, 73), (7529, 241, 5), (7691, 37, 7),
   (7699, 37, 73), (7817, 241, 443), (7873, 3457, 67), (8089, 433, 5),
   (8123, 37, 7), (8171, 881, 7), (8291, 443, 7), (8363, 16487, 7),
   (8377, 433, 379), (8707, 5, 73)]

private def block2 : PairBlock 6619 8761 22 :=
  PairBlock.ofCheck rows2 (by decide +kernel) (by decide +kernel)

private def rows3 : List (ℕ × ℕ × ℕ) :=
  [(8761, 433, 23), (8803, 47, 2593), (8923, 37, 73), (9041, 97, 157),
   (9049, 433, 5), (9227, 5, 7), (9337, 433, 6271), (9403, 59, 73),
   (9419, 37, 7), (9491, 37, 7), (9539, 47, 7), (9619, 8111, 73),
   (9769, 433, 5), (9817, 433, 23), (9851, 37, 7), (9859, 37, 73),
   (9907, 5, 73), (9923, 37, 7), (10193, 97, 223), (10331, 59, 7),
   (10499, 37, 7), (10529, 193, 5)]

private def block3 : PairBlock 8761 10651 22 :=
  PairBlock.ofCheck rows3 (by decide +kernel) (by decide +kernel)

private def rows4 : List (ℕ × ℕ × ℕ) :=
  [(10651, 37, 73), (10667, 5, 7), (10691, 2729, 7), (10723, 37, 73),
   (10889, 241, 5), (10979, 1699, 7), (11027, 5, 7), (11057, 97, 23),
   (11171, 317, 7), (11321, 241, 23), (11443, 37, 73), (11939, 37, 7),
   (12043, 59, 2593), (12073, 433, 269), (12161, 769, 157), (12203, 163, 7),
   (12409, 433, 5), (12539, 587, 7), (12553, 433, 23), (12569, 241, 5),
   (12713, 241, 6451), (12721, 577, 23)]

private def block4 : PairBlock 10651 13009 22 :=
  PairBlock.ofCheck rows4 (by decide +kernel) (by decide +kernel)

private def rows5 : List (ℕ × ℕ × ℕ) :=
  [(13009, 577, 5), (13049, 241, 5), (13163, 37, 7), (13187, 5, 7),
   (13241, 241, 103), (13259, 4937, 7), (13291, 379, 73), (13337, 241, 23),
   (13619, 2083, 7), (13633, 3457, 3499), (13721, 241, 157), (13723, 449, 73),
   (13841, 97, 59), (13873, 577, 23), (13907, 5, 7), (13913, 241, 463),
   (14057, 241, 103), (14081, 7681, 991), (14107, 5, 73), (14249, 241, 5),
   (14321, 97, 1277), (14387, 5, 7)]

private def block5 : PairBlock 13009 14449 22 :=
  PairBlock.ofCheck rows5 (by decide +kernel) (by decide +kernel)

private def rows6 : List (ℕ × ℕ × ℕ) :=
  [(14449, 577, 5), (14489, 241, 5), (14633, 241, 163), (14713, 433, 1213),
   (14737, 577, 67), (14747, 5, 7), (14753, 193, 23), (14771, 881, 7),
   (14969, 241, 5), (15017, 241, 23), (15161, 241, 6781), (15227, 5, 7),
   (15289, 433, 5), (15331, 37, 73), (15443, 163, 7), (15451, 4159, 73),
   (15761, 97, 463), (15937, 3457, 379), (15971, 37, 7), (16067, 5, 7),
   (16091, 163, 7), (16267, 5, 73)]

private def block6 : PairBlock 14449 16363 22 :=
  PairBlock.ofCheck rows6 (by decide +kernel) (by decide +kernel)

private def rows7 : List (ℕ × ℕ × ℕ) :=
  [(16363, 59, 487), (16369, 577, 5), (16451, 59, 7), (16547, 5, 7),
   (16619, 37, 7), (16649, 241, 5)]

private def block7 : PairBlock 16363 16747 6 :=
  PairBlock.ofCheck rows7 (by decide +kernel) (by decide +kernel)

def pairedRowsPart00 : PairBlock 2503 16747 160 :=
  (((block0).append (block1) (by decide) (by decide)).append ((block2).append (block3) (by decide) (by decide)) (by decide) (by decide)).append (((block4).append (block5) (by decide) (by decide)).append ((block6).append (block7) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)

#print axioms pairedRowsPart00

end OMA.Erdos1052Z11NineThreeBinarySophiePairData
