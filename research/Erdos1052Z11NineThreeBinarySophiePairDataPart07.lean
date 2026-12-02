import Erdos1052Z11NineThreeBinarySophiePairCheck

namespace OMA.Erdos1052Z11NineThreeBinarySophiePairData

open OMA.Erdos1052Z11NineThreeBinarySophiePairCheck (PairBlock)

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 13000000

private def rows0 : List (ℕ × ℕ × ℕ) :=
  [(98443, 191, 2593), (98467, 5, 73), (98491, 37, 73), (98507, 5, 7),
   (98713, 1297, 1907), (98779, 37, 73), (98873, 241, 23), (98929, 10369, 5),
   (99089, 97, 5), (99139, 37, 73), (99401, 241, 23), (99523, 4603, 2593),
   (99577, 1297, 23), (99643, 37, 73), (99689, 241, 5), (99833, 241, 157),
   (99881, 241, 223), (100003, 37, 73), (100049, 97, 5), (100129, 1153, 5),
   (100361, 241, 2381), (100393, 433, 311)]

private def block0 : PairBlock 98443 100403 22 :=
  PairBlock.ofCheck rows0 (by decide +kernel) (by decide +kernel)

private def rows1 : List (ℕ × ℕ × ℕ) :=
  [(100403, 1049, 7), (100547, 5, 7), (100609, 18433, 5), (100747, 5, 1567),
   (100769, 193, 5), (100811, 59, 7), (100907, 5, 7), (100987, 5, 73),
   (101009, 97, 5), (101081, 241, 23), (101273, 241, 2909), (101347, 5, 73),
   (101537, 193, 59), (101627, 5, 7), (101723, 37, 7), (101833, 433, 8431),
   (101873, 97, 23), (101921, 193, 2161), (101939, 37, 7), (101977, 433, 1213),
   (102121, 433, 67), (102203, 59, 7)]

private def block1 : PairBlock 100403 102241 22 :=
  PairBlock.ofCheck rows1 (by decide +kernel) (by decide +kernel)

private def rows2 : List (ℕ × ℕ × ℕ) :=
  [(102241, 8641, 1291), (102409, 433, 5), (102451, 37, 73), (102499, 71, 73),
   (102539, 1367, 7), (102587, 5, 7), (102643, 47, 73), (102667, 5, 73),
   (102763, 2467, 1783), (102769, 577, 5), (102811, 37, 73), (102841, 433, 23),
   (103001, 241, 103), (103049, 241, 5), (103307, 5, 7), (103409, 97, 5),
   (103451, 37, 7), (103457, 193, 23), (103529, 241, 5), (103561, 433, 773),
   (103787, 5, 7), (103843, 823, 487)]

private def block2 : PairBlock 102241 103913 22 :=
  PairBlock.ofCheck rows2 (by decide +kernel) (by decide +kernel)

private def rows3 : List (ℕ × ℕ × ℕ) :=
  [(103913, 241, 199), (104107, 5, 73), (104113, 10369, 311), (104161, 1153, 23),
   (104281, 433, 11383), (104393, 241, 311), (104417, 193, 23), (104459, 37, 7),
   (104651, 4889, 7), (104681, 241, 23), (104707, 5, 2593), (104761, 1297, 67),
   (104801, 193, 269), (104849, 97, 5), (104891, 37, 7), (105107, 5, 7),
   (105211, 2399, 271), (105449, 241, 5), (105467, 5, 7), (105529, 433, 5),
   (105563, 449, 7), (105667, 5, 73)]

private def block3 : PairBlock 103913 105683 22 :=
  PairBlock.ofCheck rows3 (by decide +kernel) (by decide +kernel)

private def rows4 : List (ℕ × ℕ × ℕ) :=
  [(105683, 37, 7), (105691, 37, 73), (105883, 67, 73), (105929, 241, 5),
   (105953, 193, 383), (106121, 241, 983), (106187, 5, 7), (106291, 719, 271),
   (106441, 433, 23), (106619, 37, 7), (106627, 5, 73), (106649, 241, 5),
   (106787, 5, 7), (106801, 577, 23)]

private def block4 : PairBlock 105683 106836 14 :=
  PairBlock.ofCheck rows4 (by decide +kernel) (by decide +kernel)

def pairedRowsPart07 : PairBlock 98443 106836 102 :=
  ((block0).append (block1) (by decide) (by decide)).append ((block2).append ((block3).append (block4) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)

#print axioms pairedRowsPart07

end OMA.Erdos1052Z11NineThreeBinarySophiePairData
