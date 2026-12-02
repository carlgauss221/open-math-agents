import Erdos1052Z11NineThreeBinarySophiePairCheck

namespace OMA.Erdos1052Z11NineThreeBinarySophiePairData

open OMA.Erdos1052Z11NineThreeBinarySophiePairCheck (PairBlock)

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 13000000

private def rows0 : List (ℕ × ℕ × ℕ) :=
  [(29401, 433, 1049), (29761, 3457, 59), (29867, 5, 7), (29921, 193, 991),
   (30137, 241, 4423), (30449, 97, 5), (30497, 193, 23), (30593, 769, 23),
   (30643, 67, 73), (30713, 241, 10343), (30803, 37, 7), (30881, 193, 157),
   (30971, 463, 7), (31019, 37, 7), (31121, 97, 23), (31153, 577, 59),
   (31193, 241, 103), (31259, 1153, 7), (31267, 5, 487), (31307, 5, 7),
   (31513, 433, 8677), (31601, 97, 103)]

private def block0 : PairBlock 29401 31643 22 :=
  PairBlock.ofCheck rows0 (by decide +kernel) (by decide +kernel)

private def rows1 : List (ℕ × ℕ × ℕ) :=
  [(31643, 163, 7), (31667, 5, 7), (31723, 487, 73), (31729, 577, 5),
   (32003, 1907, 7), (32057, 241, 661), (32089, 433, 5), (32251, 37, 73),
   (32363, 10253, 7), (32371, 59, 73), (32467, 5, 73), (32507, 5, 7),
   (32537, 241, 773), (32603, 37, 7), (32611, 37, 73), (32801, 193, 2161),
   (32987, 5, 7), (33083, 191, 7), (33091, 47, 73), (33329, 97, 5),
   (33331, 37, 73), (33457, 577, 929)]

private def block1 : PairBlock 31643 33529 22 :=
  PairBlock.ofCheck rows1 (by decide +kernel) (by decide +kernel)

private def rows2 : List (ℕ × ℕ × ℕ) :=
  [(33529, 433, 5), (33547, 5, 73), (33577, 433, 23), (33587, 5, 7),
   (33601, 3457, 2377), (33641, 241, 103), (33713, 97, 311), (33739, 4337, 73),
   (33811, 67, 73), (33827, 5, 7), (33851, 59, 7), (33889, 1153, 5),
   (33923, 317, 7), (33937, 577, 23), (33961, 433, 421), (34019, 5479, 7),
   (34123, 37, 73), (34267, 5, 73), (34273, 12097, 67), (34739, 71, 7),
   (34747, 5, 73), (34763, 37, 7)]

private def block2 : PairBlock 33529 34883 22 :=
  PairBlock.ofCheck rows2 (by decide +kernel) (by decide +kernel)

private def rows3 : List (ℕ × ℕ × ℕ) :=
  [(34883, 163, 7), (34961, 97, 2161), (35027, 5, 7), (35171, 3677, 7),
   (35323, 5119, 73), (35363, 191, 7), (35521, 3457, 23), (35531, 163, 7),
   (35537, 97, 15731), (35771, 37, 7), (35809, 1153, 5), (36011, 1367, 7),
   (36107, 5, 7), (36137, 241, 23), (36563, 37, 7), (36713, 241, 3083),
   (36721, 10369, 59), (36761, 241, 467), (36833, 193, 23), (36931, 37, 73),
   (36979, 67, 73), (37049, 241, 5)]

private def block3 : PairBlock 34883 37097 22 :=
  PairBlock.ofCheck rows3 (by decide +kernel) (by decide +kernel)

private def rows4 : List (ℕ × ℕ × ℕ) :=
  [(37097, 241, 23), (37217, 193, 3547), (37337, 241, 661), (37361, 97, 23),
   (37369, 1297, 5), (37379, 7573, 7), (37409, 193, 5), (37489, 577, 5),
   (37897, 433, 23), (37987, 5, 73), (38083, 37, 73), (38153, 241, 23),
   (38201, 241, 59), (38321, 97, 5839), (38371, 37, 73), (38393, 241, 311),
   (38449, 10369, 5), (38699, 4651, 7), (38707, 5, 73), (38713, 433, 773),
   (38723, 37, 7), (38867, 5, 7)]

private def block4 : PairBlock 37097 38971 22 :=
  PairBlock.ofCheck rows4 (by decide +kernel) (by decide +kernel)

private def rows5 : List (ℕ × ℕ × ℕ) :=
  [(38971, 881, 271), (38993, 97, 157), (39019, 37, 73), (39097, 1297, 157),
   (39163, 37, 73), (39227, 5, 7), (39323, 1153, 7), (39371, 37, 7),
   (39419, 59, 7), (39451, 37, 73), (39499, 71, 73), (39667, 5, 73),
   (39761, 97, 103), (39827, 5, 7), (39883, 37, 73), (40129, 3457, 5),
   (40241, 97, 157), (40289, 193, 5), (40361, 241, 23), (40387, 5, 73),
   (40427, 5, 7), (40433, 97, 59)]

private def block5 : PairBlock 38971 40507 22 :=
  PairBlock.ofCheck rows5 (by decide +kernel) (by decide +kernel)

private def rows6 : List (ℕ × ℕ × ℕ) :=
  [(40507, 5, 73), (40531, 37, 73), (40577, 769, 103), (40739, 37, 7),
   (40763, 3347, 7), (40771, 7001, 2593), (40787, 5, 7), (40819, 37, 73),
   (40883, 37, 7), (40939, 67, 73), (41057, 193, 23), (41177, 241, 157),
   (41233, 577, 23), (41281, 3457, 157), (41387, 5, 7), (41491, 971, 271),
   (41507, 5, 7), (41603, 37, 7), (41611, 37, 73), (41761, 8641, 23),
   (41771, 7001, 7), (41777, 97, 383)]

private def block6 : PairBlock 40507 41851 22 :=
  PairBlock.ofCheck rows6 (by decide +kernel) (by decide +kernel)

private def rows7 : List (ℕ × ℕ × ℕ) :=
  [(41851, 443, 2593), (41947, 5, 73), (41969, 97, 5), (42043, 37, 73),
   (42089, 241, 5), (42209, 193, 5)]

private def block7 : PairBlock 41851 42307 6 :=
  PairBlock.ofCheck rows7 (by decide +kernel) (by decide +kernel)

def pairedRowsPart02 : PairBlock 29401 42307 160 :=
  (((block0).append (block1) (by decide) (by decide)).append ((block2).append (block3) (by decide) (by decide)) (by decide) (by decide)).append (((block4).append (block5) (by decide) (by decide)).append ((block6).append (block7) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)

#print axioms pairedRowsPart02

end OMA.Erdos1052Z11NineThreeBinarySophiePairData
