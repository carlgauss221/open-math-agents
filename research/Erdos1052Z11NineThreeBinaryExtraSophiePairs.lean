import Erdos1052Z11NearSophieSuccessorRows
import Erdos1052Z11NineThreeBinaryExtraSophiePrimes

namespace OMA.Erdos1052Z11NineThreeBinaryExtraSophiePairs

open OMA.Erdos1052Z11NearSophieSuccessorRows
  (sophieSuccessorArithmeticCheck sophieSuccessorRowCheck sophie_successor_checked_of_arithmetic)
open OMA.Erdos1052Z11NineThreeBinaryExtraSophiePrimes
  (extraSophiePrimeCheck prime_of_extra_sophie_prime_check)

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 13000000

private def signCheck (s : ℕ) (sign : Bool) (r : ℕ) : Bool :=
  sophieSuccessorArithmeticCheck s sign r && extraSophiePrimeCheck r

private theorem sign_check_sound {s r : ℕ} {sign : Bool} (h : signCheck s sign r = true) :
    sophieSuccessorRowCheck s sign r = true := by
  obtain ⟨hArithmetic, hPrime⟩ := Bool.and_eq_true_iff.mp h
  exact sophie_successor_checked_of_arithmetic hArithmetic (prime_of_extra_sophie_prime_check hPrime)

private def pairCheck (row : ℕ × ℕ × ℕ) : Bool :=
  let (s, rMinus, rPlus) := row
  signCheck s false rMinus && signCheck s true rPlus

private structure CheckedPairs where
  rows : List (ℕ × ℕ × ℕ)
  checked : ∀ row ∈ rows, pairCheck row = true

private def CheckedPairs.ofCheck (rows : List (ℕ × ℕ × ℕ))
    (h : rows.all pairCheck = true) : CheckedPairs :=
  ⟨rows, List.all_eq_true.mp h⟩

private def CheckedPairs.join : List CheckedPairs → CheckedPairs
  | [] => ⟨[], by simp⟩
  | first :: rest =>
    let tail := join rest
    ⟨first.rows ++ tail.rows, fun row h => (List.mem_append.mp h).elim
      (first.checked row) (tail.checked row)⟩

private def rows00 : List (ℕ × ℕ × ℕ) :=
  [(2897, 97, 539687), (4177, 2054593, 67), (5419, 54409, 6967),
   (6067, 5, 262657), (6299, 53927, 7), (6529, 17047297, 5),
   (6553, 39313, 67), (6563, 87679, 7), (6659, 299501, 7),
   (7321, 433, 122753), (7433, 241, 21673), (7561, 1297, 424559),
   (9497, 241, 532141), (9697, 1153, 899387), (9833, 241, 191833),
   (10369, 1990657, 5), (10513, 63073, 67), (10531, 10476959, 487),
   (10891, 68501, 271), (11257, 433, 1672639), (11633, 97, 110419),
   (11969, 9335041, 5)]

private def checked00 : CheckedPairs :=
  CheckedPairs.ofCheck rows00 (by decide +kernel)

private def rows01 : List (ℕ × ℕ × ℕ) :=
  [(11971, 23743, 271), (12457, 3437857, 23), (12497, 97, 664141),
   (12547, 5, 262657), (12953, 241, 3275507), (12979, 14177, 44497),
   (13003, 659371, 73), (13121, 26881, 443), (13457, 97, 43103),
   (13627, 5, 40879), (13681, 6281281, 67), (13763, 41849, 7),
   (14563, 13007, 262657), (14731, 56401, 73), (14779, 323951, 262657),
   (15859, 67, 262657), (15913, 14927329, 647), (15923, 557533, 7),
   (16273, 1952641, 5333), (16417, 196993, 23), (17011, 19163, 80191),
   (17417, 241, 1027211)]

private def checked01 : CheckedPairs :=
  CheckedPairs.ofCheck rows01 (by decide +kernel)

private def rows02 : List (ℕ × ℕ × ℕ) :=
  [(17921, 1376257, 23), (18049, 1299457, 5), (18313, 433, 33911),
   (18433, 3870721, 67), (18691, 28571, 73), (19009, 331777, 5),
   (19121, 97, 5926783), (19457, 14241793, 463), (19891, 619279, 271),
   (20353, 17047297, 7309), (21187, 5, 63559), (21193, 433, 35839),
   (21563, 9940837, 7), (22073, 241, 26249), (22433, 193, 227231),
   (22481, 97, 331127), (22483, 59, 67447), (22699, 71, 262657),
   (23203, 191, 262657), (23291, 20507, 7), (23321, 241, 1601527),
   (24499, 302581, 262657)]

private def checked02 : CheckedPairs :=
  CheckedPairs.ofCheck rows02 (by decide +kernel)

private def rows03 : List (ℕ × ℕ × ℕ) :=
  [(24697, 7874497, 23), (25147, 5, 262657), (25243, 110269, 73),
   (25603, 1305253, 73), (26083, 34519, 487), (26113, 101377, 8353),
   (26227, 5, 262657), (26539, 27701, 73), (26921, 241, 3150233),
   (26953, 433, 32321), (27011, 19872623, 7), (27281, 97, 87407),
   (27539, 815413, 7), (27691, 708563, 73), (28387, 5, 57457),
   (28793, 241, 212633), (28843, 778391, 73), (30097, 17515873, 1907),
   (30931, 82031, 73), (30977, 9850369, 59239), (31627, 5, 262657),
   (32443, 285979, 73)]

private def checked03 : CheckedPairs :=
  CheckedPairs.ofCheck rows03 (by decide +kernel)

private def rows04 : List (ℕ × ℕ × ℕ) :=
  [(32497, 577, 496343), (33049, 139969, 5), (33931, 1774067, 271),
   (34651, 126041, 271), (35393, 8645761, 587), (35753, 241, 563447),
   (36097, 18433, 21319), (36307, 5, 262657), (36451, 67, 21871),
   (36691, 169843, 73), (36793, 2081377, 797), (36857, 241, 906541),
   (36899, 2415689, 7), (37243, 59, 262657), (37811, 5826533, 7),
   (38921, 241, 1650331), (38977, 3457, 6805159), (39979, 266447, 262657),
   (42017, 193, 94433), (42139, 317, 262657), (42283, 14221, 39367),
   (42451, 5920399, 73)]

private def checked04 : CheckedPairs :=
  CheckedPairs.ofCheck rows04 (by decide +kernel)

private def rows05 : List (ℕ × ℕ × ℕ) :=
  [(42643, 13049, 44497), (43201, 103681, 421), (43457, 19555201, 2267),
   (43867, 5, 262657), (44777, 241, 506113), (45361, 10194337, 67),
   (45377, 272257, 23), (47123, 2271791, 7), (47491, 38461, 73),
   (48121, 433, 68927), (48259, 245909, 262657), (49211, 2150333, 7),
   (49937, 97, 229139), (50753, 129793, 114371), (51137, 36097, 2473),
   (51203, 3114211, 7), (51257, 241, 20089), (51427, 5, 154279),
   (51713, 310273, 23), (52553, 241, 50873), (53171, 580529, 7),
   (53233, 577, 135829)]

private def checked05 : CheckedPairs :=
  CheckedPairs.ofCheck rows05 (by decide +kernel)

private def rows06 : List (ℕ × ℕ × ℕ) :=
  [(53401, 433, 2864843), (53731, 5458469, 2593), (54443, 4131307, 7),
   (55603, 32261, 262657), (56171, 514903, 7), (57097, 14927329, 269),
   (57131, 144497, 7), (58057, 433, 301753), (58193, 97, 424139),
   (58393, 1401409, 23), (59393, 12289, 177967), (59417, 241, 272999),
   (59473, 66529, 311), (59723, 94433, 7), (60289, 17047297, 5),
   (60913, 10194337, 116329), (61121, 26881, 23), (61561, 369361, 23),
   (62017, 3457, 1797031), (62299, 59, 262657), (62683, 295993, 73),
   (62929, 278209, 5)]

private def checked06 : CheckedPairs :=
  CheckedPairs.ofCheck rows06 (by decide +kernel)

private def rows07 : List (ℕ × ℕ × ℕ) :=
  [(62971, 1075163, 73), (63649, 1909441, 5), (63803, 95929, 7),
   (64513, 1161217, 1933957), (64937, 241, 534341), (65521, 66529, 23),
   (65539, 71, 262657), (66337, 1153, 1936819), (66643, 266599, 73),
   (66697, 433, 2764133), (67043, 326947, 7), (67619, 26987, 7),
   (68059, 71, 57457), (68993, 769, 47569), (69473, 193, 2319431),
   (69497, 241, 176389), (69697, 4181761, 443), (70241, 193, 369097),
   (70507, 5, 262657), (70793, 241, 719239), (70841, 241, 181669),
   (70867, 5, 262657)]

private def checked07 : CheckedPairs :=
  CheckedPairs.ofCheck rows07 (by decide +kernel)

private def rows08 : List (ℕ × ℕ × ℕ) :=
  [(73369, 13646449, 5), (73897, 433, 73331), (74161, 266977, 59),
   (74177, 7297, 2401727), (74201, 241, 18824149), (74257, 577, 58631),
   (74843, 247393, 7), (75577, 433, 1024189), (75683, 811691, 7),
   (77017, 433, 52121), (77249, 4634881, 5), (77347, 5, 262657),
   (77617, 42337, 58991), (77761, 466561, 23), (78017, 81409, 23),
   (78203, 16201387, 7), (78721, 17047297, 23), (79147, 5, 262657),
   (79193, 241, 73613), (79393, 1153, 19137847), (79579, 449, 262657),
   (79817, 241, 4681603)]

private def checked08 : CheckedPairs :=
  CheckedPairs.ofCheck rows08 (by decide +kernel)

private def rows09 : List (ℕ × ℕ × ℕ) :=
  [(79873, 147457, 23), (80233, 433, 38197), (80537, 241, 62731),
   (81163, 1699, 80191), (81667, 5, 262657), (81761, 193, 22247),
   (81953, 193, 4200227), (82387, 5, 262657), (82633, 433, 12199507),
   (82883, 7571017, 7), (82963, 23279, 262657), (83177, 241, 23057),
   (84017, 97, 1850941), (84673, 331777, 24407), (84691, 14413661, 271),
   (85259, 6493139, 7), (85619, 3252463, 7), (86923, 12295781, 262657),
   (87491, 15985157, 7), (87641, 241, 304643), (88379, 6106879, 7),
   (88867, 5, 262657)]

private def checked09 : CheckedPairs :=
  CheckedPairs.ofCheck rows09 (by decide +kernel)

private def rows10 : List (ℕ × ℕ × ℕ) :=
  [(89153, 152833, 59), (89227, 5, 262657), (90019, 2443741, 2593),
   (90379, 971, 262657), (90617, 241, 50131), (90731, 6100931, 7),
   (91673, 241, 830549), (91841, 26881, 23), (92683, 67, 57457),
   (93187, 5, 262657), (93761, 26881, 255259), (93763, 719, 262657),
   (93923, 613231, 7), (94219, 80963, 73), (94331, 122401, 7),
   (95443, 77621, 73), (95561, 241, 455921), (96137, 241, 22807),
   (96377, 241, 31991), (96643, 67, 22303), (96787, 5, 57457),
   (97003, 228853, 68473)]

private def checked10 : CheckedPairs :=
  CheckedPairs.ofCheck rows10 (by decide +kernel)

private def rows11 : List (ℕ × ℕ × ℕ) :=
  [(97177, 433, 12269137), (97673, 241, 126949), (98731, 98993, 271),
   (98737, 577, 570329), (98947, 5, 262657), (99241, 433, 448193),
   (99713, 769, 92753), (99817, 433, 47419), (100043, 61483, 7),
   (100313, 241, 129011), (100523, 525101, 7), (100801, 241921, 67),
   (101377, 1161217, 23291), (101561, 241, 1164439), (101603, 5608091, 7),
   (102497, 193, 55399), (102931, 145931, 73), (104491, 1973, 80191),
   (106273, 746497, 23), (106363, 1596043, 50383), (106451, 26801, 7)]

private def checked11 : CheckedPairs :=
  CheckedPairs.ofCheck rows11 (by decide +kernel)

private def allPairs : CheckedPairs :=
  CheckedPairs.join
    [checked00, checked01, checked02, checked03, checked04, checked05,
     checked06, checked07, checked08, checked09, checked10, checked11]

/-- Additional rows with a successor divisor for each normalized Sophie block. -/
def extraPairedSophieRows : List (ℕ × ℕ × ℕ) := allPairs.rows

theorem extra_paired_sophie_sign_checks {s rMinus rPlus : ℕ}
    (h : (s, rMinus, rPlus) ∈ extraPairedSophieRows) :
    sophieSuccessorRowCheck s false rMinus = true ∧ sophieSuccessorRowCheck s true rPlus = true := by
  have hPair := allPairs.checked (s, rMinus, rPlus) h
  obtain ⟨hMinus, hPlus⟩ := Bool.and_eq_true_iff.mp hPair
  exact ⟨sign_check_sound hMinus, sign_check_sound hPlus⟩

#print axioms extra_paired_sophie_sign_checks

end OMA.Erdos1052Z11NineThreeBinaryExtraSophiePairs
