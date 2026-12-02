import Erdos1052Z11NineThreeBinarySophiePairCheck

namespace OMA.Erdos1052Z11NineThreeBinarySophiePairData

open OMA.Erdos1052Z11NineThreeBinarySophiePairCheck (PairBlock)

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 13000000

private def rows0 : List (ℕ × ℕ × ℕ) :=
  [(86083, 47, 73), (86179, 37, 73), (86209, 3457, 5), (86323, 37, 73),
   (86369, 193, 5), (86531, 37, 7), (86539, 37, 73), (86561, 193, 23),
   (86579, 1433, 7), (86689, 12097, 5), (86843, 1303, 7), (86969, 241, 5),
   (86993, 97, 23), (87049, 1297, 5), (87107, 5, 7), (87179, 37, 7),
   (87187, 5, 73), (87211, 59, 2593), (87251, 37, 7), (87257, 241, 23),
   (87313, 577, 839), (87323, 37, 7)]

private def block0 : PairBlock 86083 87443 22 :=
  PairBlock.ofCheck rows0 (by decide +kernel) (by decide +kernel)

private def rows1 : List (ℕ × ℕ × ℕ) :=
  [(87443, 59, 7), (87539, 37, 7), (87587, 5, 7), (87649, 1153, 5),
   (87691, 37, 73), (87721, 433, 421), (87793, 577, 23), (87803, 191, 7),
   (87881, 241, 23), (87977, 241, 157), (88169, 241, 5), (88177, 577, 5237),
   (88289, 193, 5), (88337, 97, 223), (88339, 37, 73), (88427, 5, 7),
   (88499, 71, 7), (88513, 3457, 379), (88547, 5, 7), (88657, 577, 67),
   (88729, 433, 5), (88771, 37, 73)]

private def block1 : PairBlock 87443 88843 22 :=
  PairBlock.ofCheck rows1 (by decide +kernel) (by decide +kernel)

private def rows2 : List (ℕ × ℕ × ℕ) :=
  [(88843, 37, 73), (88883, 8123, 7), (88969, 433, 5), (89017, 433, 23),
   (89107, 5, 73), (89123, 37, 7), (89273, 241, 983), (89371, 2693, 2593),
   (89387, 5, 7), (89393, 97, 599), (89513, 241, 311), (89563, 37, 73),
   (89603, 971, 7), (89611, 3347, 73), (89627, 5, 7), (89753, 241, 2099),
   (89833, 433, 1307), (89849, 241, 5), (89897, 241, 23), (89963, 163, 7),
   (89977, 433, 67), (90067, 5, 73)]

private def block2 : PairBlock 88843 90289 22 :=
  PairBlock.ofCheck rows2 (by decide +kernel) (by decide +kernel)

private def rows3 : List (ℕ × ℕ × ℕ) :=
  [(90289, 10369, 5), (90401, 193, 59), (90403, 379, 73), (90473, 241, 157),
   (90529, 1153, 5), (90697, 433, 23), (90907, 5, 73), (90931, 37, 73),
   (90977, 193, 907), (91019, 71, 7), (91033, 433, 67), (91097, 241, 59),
   (91099, 67, 2593), (91139, 37, 7), (91291, 37, 73), (91331, 881, 7),
   (91499, 37, 7), (91753, 433, 23), (91771, 881, 73), (91969, 3457, 5),
   (92009, 241, 5), (92219, 37, 7)]

private def block3 : PairBlock 90289 92227 22 :=
  PairBlock.ofCheck rows3 (by decide +kernel) (by decide +kernel)

private def rows4 : List (ℕ × ℕ × ℕ) :=
  [(92227, 5, 73), (92297, 241, 1439), (92353, 3457, 67), (92363, 37, 7),
   (92401, 577, 59), (92419, 67, 73), (92489, 241, 5), (92627, 5, 7),
   (92723, 37, 7), (92753, 97, 773), (92867, 5, 7), (92987, 5, 7),
   (93001, 433, 2377), (93113, 241, 15227), (93179, 709, 7), (93241, 2161, 23),
   (93281, 193, 157), (93553, 577, 4801), (93683, 643, 7), (93811, 37, 73),
   (93937, 577, 67), (93971, 881, 7)]

private def block4 : PairBlock 92227 94049 22 :=
  PairBlock.ofCheck rows4 (by decide +kernel) (by decide +kernel)

private def rows5 : List (ℕ × ℕ × ℕ) :=
  [(94049, 193, 5), (94099, 37, 73), (94153, 433, 839), (94169, 241, 5),
   (94427, 5, 7), (94441, 433, 421), (94561, 1153, 23), (94649, 241, 5),
   (94747, 5, 73), (94777, 433, 12941), (94889, 241, 5), (94907, 5, 7),
   (95009, 193, 5), (95027, 5, 7), (95089, 577, 5), (95153, 97, 157),
   (95177, 241, 23), (95273, 241, 23), (95369, 241, 5), (95569, 577, 5),
   (95651, 47, 7), (95713, 1153, 23)]

private def block5 : PairBlock 94049 95731 22 :=
  PairBlock.ofCheck rows5 (by decide +kernel) (by decide +kernel)

private def rows6 : List (ℕ × ℕ × ℕ) :=
  [(95731, 881, 73), (95747, 5, 7), (95891, 37, 7), (95971, 37, 73),
   (95987, 5, 7), (96233, 241, 23), (96323, 37, 7), (96329, 241, 5),
   (96337, 10369, 587), (96401, 97, 157), (96451, 379, 73), (96497, 97, 23),
   (96739, 5119, 73), (96763, 37, 73), (96907, 5, 73), (96953, 241, 311),
   (97187, 5, 7), (97241, 241, 991), (97259, 37, 7), (97369, 433, 5),
   (97561, 2161, 23), (97771, 37, 73)]

private def block6 : PairBlock 95731 97987 22 :=
  PairBlock.ofCheck rows6 (by decide +kernel) (by decide +kernel)

private def rows7 : List (ℕ × ℕ × ℕ) :=
  [(97987, 5, 73), (98009, 241, 5), (98323, 5897, 73), (98347, 5, 73),
   (98377, 433, 157), (98387, 5, 7)]

private def block7 : PairBlock 97987 98443 6 :=
  PairBlock.ofCheck rows7 (by decide +kernel) (by decide +kernel)

def pairedRowsPart06 : PairBlock 86083 98443 160 :=
  (((block0).append (block1) (by decide) (by decide)).append ((block2).append (block3) (by decide) (by decide)) (by decide) (by decide)).append (((block4).append (block5) (by decide) (by decide)).append ((block6).append (block7) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)

#print axioms pairedRowsPart06

end OMA.Erdos1052Z11NineThreeBinarySophiePairData
