import Erdos1052Z11NineThreeBinarySophiePairCheck

namespace OMA.Erdos1052Z11NineThreeBinarySophiePairData

open OMA.Erdos1052Z11NineThreeBinarySophiePairCheck (PairBlock)

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 13000000

private def rows0 : List (ℕ × ℕ × ℕ) :=
  [(72161, 193, 19457), (72307, 5, 2593), (72353, 193, 223), (72497, 97, 643),
   (72707, 5, 7), (72889, 433, 5), (72907, 5, 73), (72931, 37, 73),
   (73043, 1951, 7), (73091, 367, 7), (73361, 97, 23), (73379, 71, 7),
   (73483, 587, 73), (73529, 241, 5), (73643, 37, 7), (73681, 577, 1637),
   (73771, 379, 73), (73867, 5, 73), (73883, 1153, 7), (73961, 241, 4621),
   (74099, 8999, 7), (74131, 59, 73)]

private def block0 : PairBlock 72161 74441 22 :=
  PairBlock.ofCheck rows0 (by decide +kernel) (by decide +kernel)

private def rows1 : List (ℕ × ℕ × ℕ) :=
  [(74441, 241, 103), (74507, 5, 7), (74731, 37, 73), (74747, 5, 7),
   (74873, 241, 157), (74897, 97, 163), (75011, 37, 7), (75041, 193, 599),
   (75161, 241, 15493), (75209, 241, 5), (75289, 433, 5), (75347, 5, 7),
   (75611, 59, 7), (75641, 241, 23), (75731, 37, 7), (75787, 5, 73),
   (75833, 241, 6691), (75913, 433, 23), (75931, 881, 73), (76001, 193, 23),
   (76091, 37, 7), (76147, 5, 73)]

private def block1 : PairBlock 74441 76243 22 :=
  PairBlock.ofCheck rows1 (by decide +kernel) (by decide +kernel)

private def rows2 : List (ℕ × ℕ × ℕ) :=
  [(76243, 37, 73), (76249, 1297, 5), (76441, 433, 23), (76603, 37, 73),
   (76771, 59, 271), (76777, 433, 67), (76873, 433, 23), (76883, 37, 7),
   (76913, 97, 467), (76961, 193, 23), (77003, 59, 7), (77137, 577, 23),
   (77153, 193, 8353), (77243, 37, 7), (77267, 5, 7), (77489, 97, 5),
   (77641, 433, 59), (77699, 59, 7), (77723, 2423, 7), (77731, 1291, 73),
   (77867, 5, 7), (77977, 1297, 223)]

private def block2 : PairBlock 76243 78121 22 :=
  PairBlock.ofCheck rows2 (by decide +kernel) (by decide +kernel)

private def rows3 : List (ℕ × ℕ × ℕ) :=
  [(78121, 2161, 1277), (78137, 241, 163), (78139, 71, 2593), (78163, 59, 73),
   (78233, 241, 2693), (78347, 5, 7), (78467, 5, 7), (78539, 37, 7),
   (78569, 241, 5), (78571, 881, 487), (78691, 37, 73), (78707, 5, 7),
   (78713, 241, 59), (78787, 5, 2593), (78809, 241, 5), (78857, 241, 773),
   (79043, 37, 7), (79241, 241, 157), (79283, 3677, 7), (79337, 241, 23),
   (79433, 241, 23), (79699, 37, 73)]

private def block3 : PairBlock 78121 79907 22 :=
  PairBlock.ofCheck rows3 (by decide +kernel) (by decide +kernel)

private def rows4 : List (ℕ × ℕ × ℕ) :=
  [(79907, 5, 7), (80147, 5, 7), (80153, 241, 103), (80449, 3457, 5),
   (80489, 241, 5), (80627, 5, 7), (80651, 8849, 7), (80683, 1367, 73),
   (80737, 1153, 67), (80747, 5, 7), (80761, 433, 8123), (80779, 37, 73),
   (80809, 433, 5), (80849, 97, 5), (80953, 433, 379), (81017, 241, 23),
   (81049, 433, 5), (81083, 17977, 7), (81097, 433, 23), (81131, 37, 7),
   (81233, 97, 223), (81401, 241, 991)]

private def block4 : PairBlock 79907 81563 22 :=
  PairBlock.ofCheck rows4 (by decide +kernel) (by decide +kernel)

private def rows5 : List (ℕ × ℕ × ℕ) :=
  [(81563, 37, 7), (81569, 193, 5), (81817, 433, 59), (81931, 37, 73),
   (82073, 241, 23), (82129, 577, 5), (82171, 7109, 271), (82193, 97, 59),
   (82219, 37, 73), (82267, 5, 73), (82483, 59, 73), (82571, 37, 7),
   (82601, 241, 23), (82609, 577, 5), (82657, 12097, 59), (82787, 5, 7),
   (82891, 1291, 2593), (83219, 37, 7), (83273, 241, 2473), (83339, 367, 7),
   (83459, 71, 7), (83609, 241, 5)]

private def block5 : PairBlock 81563 83617 22 :=
  PairBlock.ofCheck rows5 (by decide +kernel) (by decide +kernel)

private def rows6 : List (ℕ × ℕ × ℕ) :=
  [(83617, 1153, 2693), (83833, 433, 23), (83921, 97, 23), (83987, 5, 7),
   (84067, 5, 73), (84211, 487, 73), (84307, 5, 73), (84347, 5, 7),
   (84377, 241, 16087), (84449, 193, 5), (84467, 5, 7), (84499, 67, 73),
   (84659, 37, 7), (84697, 433, 67), (84713, 241, 23), (84731, 37, 7),
   (84811, 37, 73), (84827, 5, 7), (84977, 97, 23), (85091, 37, 7),
   (85243, 37, 73), (85531, 37, 73)]

private def block6 : PairBlock 83617 85571 22 :=
  PairBlock.ofCheck rows6 (by decide +kernel) (by decide +kernel)

private def rows7 : List (ℕ × ℕ × ℕ) :=
  [(85571, 2297, 7), (85643, 9091, 7), (85667, 5, 7), (85691, 467, 7),
   (85793, 193, 157), (85817, 241, 2039)]

private def block7 : PairBlock 85571 86083 6 :=
  PairBlock.ofCheck rows7 (by decide +kernel) (by decide +kernel)

def pairedRowsPart05 : PairBlock 72161 86083 160 :=
  (((block0).append (block1) (by decide) (by decide)).append ((block2).append (block3) (by decide) (by decide)) (by decide) (by decide)).append (((block4).append (block5) (by decide) (by decide)).append ((block6).append (block7) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)

#print axioms pairedRowsPart05

end OMA.Erdos1052Z11NineThreeBinarySophiePairData
