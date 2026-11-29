import Erdos1052H2IndexRefinement6144
import Erdos1052PrimeIndexCertificates
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052H2AdditionalIndexExclusions28672

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)
open private squarePower squarePower_modEq prime_of_lucas_list from Erdos1052PrimeIndexCertificates
open private impossible_factor_residue pow_add_one_dvd_of_dvd_half from Erdos1052H2IndexRefinement6144

/-- The excluded prime indices in the interval from 26624 to 28672. -/
def excludedPrimeIndices : List ℕ :=
  [26633, 26641, 26681, 26683, 26699, 26713, 26723, 26729, 26731, 26737, 26777, 26801,
   26833, 26849, 26881, 26891, 26947, 26953, 26987, 26993, 27017, 27043, 27059, 27067,
   27073, 27091, 27107, 27179, 27211, 27241, 27259, 27283, 27299, 27329, 27337, 27409,
   27427, 27457, 27481, 27539, 27611, 27617, 27689, 27691, 27697, 27737, 27739, 27763,
   27779, 27793, 27803, 27809, 27817, 27827, 27851, 27883, 27947, 27953, 27961, 28001,
   28019, 28027, 28051, 28057, 28081, 28097, 28099, 28123, 28163, 28201, 28211, 28219,
   28289, 28297, 28307, 28393, 28403, 28409, 28411, 28433, 28499, 28513, 28537, 28547,
   28571, 28603, 28619, 28643, 28649, 28657]

/-- Additional two-prime products ruled out by the geometric factor. -/
def excludedCompositeIndices : List ℕ :=
  [70801193, 71083891, 71093249, 71095769, 71186513, 71259691, 71768227, 71806817,
   71822249, 71939201, 72346907, 72433099, 72485617, 72514171, 72568459, 72688657,
   72691889, 72698177, 72931993, 72986891, 73047529, 73199611, 73260449, 73365827,
   73475939, 73582507, 73675643, 73697051, 73845979, 73982123, 74238049, 74479523,
   74552267, 74566363, 75147931, 75411811, 75424259, 75502507, 76061939, 76119193]

private theorem geometric_dvd {p d : ℕ} (hd : d < 2 ^ 27)
    (h : (squarePower p 4 27 d + 1) % p = 0) : p ∣ 4 ^ d + 1 := by
  have hmod := (squarePower_modEq p 4 27 d hd).symm.add_right 1
  exact Nat.modEq_zero_iff_dvd.mp (hmod.trans (by simpa [Nat.ModEq] using h))

section Arithmetic

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

private theorem prime_witness_53777 : (53777 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 3) (fuel := 16) (by decide)
    [2, 2, 2, 2, 3361] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_62467 : (62467 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 3) (fuel := 16) (by decide)
    [2, 3, 29, 359] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_66943 : (66943 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 3) (fuel := 17) (by decide)
    [2, 3, 3, 3719] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_97711 : (97711 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 11) (fuel := 17) (by decide)
    [2, 3, 5, 3257] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_139739 : (139739 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 18) (by decide)
    [2, 109, 641] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_142327 : (142327 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 3) (fuel := 18) (by decide)
    [2, 3, 3, 7907] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_229799 : (229799 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 11) (fuel := 18) (by decide)
    [2, 89, 1291] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_498787 : (498787 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 19) (by decide)
    [2, 3, 59, 1409] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_546613 : (546613 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 20) (by decide)
    [2, 2, 3, 11, 41, 101] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_667273 : (667273 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 20) (by decide)
    [2, 2, 2, 3, 27803] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_679369 : (679369 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 13) (fuel := 20) (by decide)
    [2, 2, 2, 3, 28307] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_963973 : (963973 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 20) (by decide)
    [2, 2, 3, 3, 26777] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_1132301 : (1132301 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 21) (by decide)
    [2, 2, 5, 5, 13, 13, 67] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_1282993 : (1282993 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 21) (by decide)
    [2, 2, 2, 2, 3, 26729] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_1290649 : (1290649 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 7) (fuel := 21) (by decide)
    [2, 2, 2, 3, 53777] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | exact prime_witness_53777 | norm_num

private theorem prime_witness_1319707 : (1319707 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 21) (by decide)
    [2, 3, 3, 3, 24439] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_1367953 : (1367953 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 21) (by decide)
    [2, 2, 2, 2, 3, 28499] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_2854303 : (2854303 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 3) (fuel := 22) (by decide)
    [2, 3, 11, 59, 733] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_2932577 : (2932577 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 3) (fuel := 22) (by decide)
    [2, 2, 2, 2, 2, 113, 811] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_3763717 : (3763717 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 22) (by decide)
    [2, 2, 3, 11, 28513] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_3892087 : (3892087 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 22) (by decide)
    [2, 3, 3, 11, 11, 1787] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_5278829 : (5278829 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 23) (by decide)
    [2, 2, 1319707] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  all_goals first | exact prime_witness_1319707 | norm_num

private theorem prime_witness_6039577 : (6039577 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 23) (by decide)
    [2, 2, 2, 3, 3, 3, 27961] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_6324037 : (6324037 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 23) (by decide)
    [2, 2, 3, 19, 27737] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_7527433 : (7527433 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 15) (fuel := 23) (by decide)
    [2, 2, 2, 3, 11, 28513] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_9763837 : (9763837 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 24) (by decide)
    [2, 2, 3, 29, 28057] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_15120541 : (15120541 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 11) (fuel := 24) (by decide)
    [2, 2, 3, 3, 3, 5, 28001] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_16006171 : (16006171 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 3) (fuel := 24) (by decide)
    [2, 3, 5, 19, 28081] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_17125819 : (17125819 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 25) (by decide)
    [2, 3, 2854303] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  all_goals first | exact prime_witness_2854303 | norm_num

private theorem prime_witness_26509429 : (26509429 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 25) (by decide)
    [2, 2, 3, 3, 11, 66943] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact prime_witness_66943 | norm_num

private theorem prime_witness_32012341 : (32012341 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 25) (by decide)
    [2, 2, 3, 5, 19, 28081] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_32530241 : (32530241 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 25) (by decide)
    [2, 2, 2, 2, 2, 2, 5, 59, 1723] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_56141269 : (56141269 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 26) (by decide)
    [2, 2, 3, 173, 27043] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_65060483 : (65060483 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 26) (by decide)
    [2, 32530241] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  all_goals first | exact prime_witness_32530241 | norm_num

private theorem prime_witness_68503277 : (68503277 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 27) (by decide)
    [2, 2, 17125819] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  all_goals first | exact prime_witness_17125819 | norm_num

private theorem prime_witness_92848681 : (92848681 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 19) (fuel := 27) (by decide)
    [2, 2, 2, 3, 3, 3, 3, 5, 28657] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_106900219 : (106900219 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 27) (by decide)
    [2, 3, 3, 101, 127, 463] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_121748657 : (121748657 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 3) (fuel := 27) (by decide)
    [2, 2, 2, 2, 19, 31, 12919] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_126691897 : (126691897 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 27) (by decide)
    [2, 2, 2, 3, 5278829] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | exact prime_witness_5278829 | norm_num

private theorem prime_witness_146027503 : (146027503 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 3) (fuel := 28) (by decide)
    [2, 3, 3, 3, 19, 142327] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact prime_witness_142327 | norm_num

private theorem prime_witness_192874189 : (192874189 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 28) (by decide)
    [2, 2, 3, 13, 31, 39883] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_213800437 : (213800437 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 28) (by decide)
    [2, 2, 3, 3, 101, 127, 463] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_486807781 : (486807781 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 10) (fuel := 29) (by decide)
    [2, 2, 3, 5, 293, 27691] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_689245153 : (689245153 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 30) (by decide)
    [2, 2, 2, 2, 2, 3, 263, 27299] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_840690793 : (840690793 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 30) (by decide)
    [2, 2, 2, 3, 3, 3, 3892087] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact prime_witness_3892087 | norm_num

private theorem prime_witness_1129365427 : (1129365427 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 31) (by decide)
    [2, 3, 7, 7, 257, 14947] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_1706237977 : (1706237977 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 31) (by decide)
    [2, 2, 2, 3, 7211, 9859] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_1739654809 : (1739654809 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 17) (fuel := 31) (by decide)
    [2, 2, 2, 3, 2657, 27281] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_1773686557 : (1773686557 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 31) (by decide)
    [2, 2, 3, 3, 19, 59, 43951] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_1904922049 : (1904922049 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 11) (fuel := 31) (by decide)
    [2, 2, 2, 2, 2, 2, 3, 71, 139739] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact prime_witness_139739 | norm_num

private theorem prime_witness_2458439461 : (2458439461 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 14) (fuel := 32) (by decide)
    [2, 2, 3, 3, 5, 509, 26833] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_5014728913 : (5014728913 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 33) (by decide)
    [2, 2, 2, 2, 3, 3877, 26947] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_6031772629 : (6031772629 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 10) (fuel := 33) (by decide)
    [2, 2, 3, 7, 7561, 9497] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_7136679289 : (7136679289 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 7) (fuel := 33) (by decide)
    [2, 2, 2, 3, 17, 17, 37, 27809] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_8976039889 : (8976039889 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 23) (fuel := 34) (by decide)
    [2, 2, 2, 2, 3, 19, 349, 28201] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_10549504657 : (10549504657 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 34) (by decide)
    [2, 2, 2, 2, 3, 3, 5323, 13763] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_12558365257 : (12558365257 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 34) (by decide)
    [2, 2, 2, 3, 17, 1123, 27409] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_15239376391 : (15239376391 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 7) (fuel := 34) (by decide)
    [2, 3, 5, 7, 5323, 13633] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_15811115977 : (15811115977 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 34) (by decide)
    [2, 2, 2, 3, 3, 3, 2659, 27529] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_16525362683 : (16525362683 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 34) (by decide)
    [2, 127, 65060483] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  all_goals first | exact prime_witness_65060483 | norm_num

private theorem prime_witness_25590200761 : (25590200761 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 7) (fuel := 35) (by decide)
    [2, 2, 2, 3, 3, 5, 5939, 11969] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_30478752781 : (30478752781 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 10) (fuel := 35) (by decide)
    [2, 2, 3, 5, 7, 5323, 13633] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_31311952141 : (31311952141 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 13) (fuel := 35) (by decide)
    [2, 2, 3, 5, 7, 5939, 12553] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_207231656629 : (207231656629 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 38) (by decide)
    [2, 2, 3, 229, 3761, 20051] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_760166683417 : (760166683417 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 40) (by decide)
    [2, 2, 2, 3, 3, 3, 7, 7, 2659, 27011] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_2854519012021 : (2854519012021 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 42) (by decide)
    [2, 2, 3, 5, 13, 17, 7541, 28547] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_3345172846501 : (3345172846501 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 42) (by decide)
    [2, 2, 3, 5, 5, 5, 31, 5227, 13763] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_5113275138409 : (5113275138409 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 19) (fuel := 43) (by decide)
    [2, 2, 2, 3, 59, 79, 241, 241, 787] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_21261598257901 : (21261598257901 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 45) (by decide)
    [2, 2, 3, 5, 5, 7, 11, 13, 2659, 26627] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_35113914625969 : (35113914625969 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 31) (fuel := 45) (by decide)
    [2, 2, 2, 2, 3, 3, 53, 61, 2657, 28387] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_42523196515801 : (42523196515801 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 31) (fuel := 46) (by decide)
    [2, 2, 2, 3, 5, 5, 7, 11, 13, 2659, 26627] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_147320973183733 : (147320973183733 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 48) (by decide)
    [2, 2, 3, 7333, 26801, 62467] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact prime_witness_62467 | norm_num

private theorem prime_witness_1421490488477701 : (1421490488477701 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 10) (fuel := 51) (by decide)
    [2, 2, 3, 5, 5, 73, 881, 5323, 13841] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

end Arithmetic

set_option maxRecDepth 65536 in
set_option maxHeartbeats 14000000 in
theorem certificates_exclude {m e z : ℕ} {P : Finset ℕ}
    (hZ : z = 23 ∨ z = 41 ∨ z = 53) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) : ∀ d, d ∈ excludedPrimeIndices ++ excludedCompositeIndices → ¬ d ∣ m / 2 := by
  have hz : z.Prime := by rcases hZ with rfl | rfl | rfl <;> norm_num
  have hz7 : 7 ≤ z := by rcases hZ with rfl | rfl | rfl <;> decide
  have hK : ∀ c : ℕ, c.Prime → c ∣ z ^ e → c ∈ ({z} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨F1, F2, _, _, _, _, _, _⟩ := facts hP hK E
  obtain ⟨_, _, h5no, h3source⟩ := setup5 hP hz hz7 E hm4
  have outside (p : ℕ) (hp : p ≠ 23 ∧ p ≠ 41 ∧ p ≠ 53) : p ∉ ({z} : Finset ℕ) := by
    rw [Finset.mem_singleton]
    rcases hZ with rfl | rfl | rfl
    · exact hp.1
    · exact hp.2.1
    · exact hp.2.2
  have root (d p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
      (hpo : p ≠ 23 ∧ p ≠ 41 ∧ p ≠ 53) (hpd : p ∣ 4 ^ d + 1) (hd : d ∣ m / 2) : p ∈ P :=
    F2 p hp hp2 (outside p hpo) (hpd.trans (pow_add_one_dvd_of_dvd_half hm4 hd))
  have next (q : ℕ) {p : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
      (hqo : q ≠ 23 ∧ q ≠ 41 ∧ q ≠ 53) (hp : p ∈ P) (hqd : q ∣ p + 1) : q ∈ P :=
    F1 q hq hq2 (outside q hqo) p hp hqd
  have impossible {p : ℕ} (hp : p ∈ P) (hp5 : p ≠ 5) (hd : 3 ∣ p + 1 ∨ 5 ∣ p + 1) : False :=
    hd.elim (fun h => hp5 (h3source p hp h)) (h5no p hp)
  have forbidResidue (d a : ℕ) (ha : a ∣ 4 ^ d + 1) (ha3 : a % 3 = 2)
      (ha2 : ¬ 2 ∣ a) (ha5 : ¬ 5 ∣ a)
      (hao : (¬ 23 ∣ a) ∧ (¬ 41 ∣ a) ∧ (¬ 53 ∣ a)) : ¬ d ∣ m / 2 := by
    intro hd
    have haz : ¬ z ∣ a := by
      rcases hZ with rfl | rfl | rfl
      · exact hao.1
      · exact hao.2.1
      · exact hao.2.2
    have hak := ha.trans (pow_add_one_dvd_of_dvd_half hm4 hd)
    apply impossible_factor_residue h3source _ ha3 ha5
    intro p hp
    have hpa := Nat.dvd_of_mem_primeFactorsList hp
    have hp2 : p ≠ 2 := fun h => ha2 (h ▸ hpa)
    have hpz : p ∉ ({z} : Finset ℕ) := fun h => haz (Finset.mem_singleton.mp h ▸ hpa)
    exact F2 p (Nat.prime_of_mem_primeFactorsList hp) hp2 hpz (hpa.trans hak)
  intro d hd
  rcases List.mem_append.mp hd with hp | hc
  · simp only [excludedPrimeIndices, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      | rfl | rfl | rfl | rfl | rfl | rfl
    · exact forbidResidue 26633 85545197 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 26641 77775415709 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 26681 213449 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 26683 256583729 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 26699 3358520609 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 26713 106853 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 26723 156382997 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 26729 1282993 prime_witness_1282993 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 19 (by norm_num) (by decide) (by decide) hp0 (by decide)
      exact impossible hp1 (by decide) (by decide)
    · exact forbidResidue 26731 4865576621 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 26737 106949 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 26777 963973 prime_witness_963973 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 1019 (by norm_num) (by decide) (by decide) hp0 (by decide)
      exact impossible hp1 (by decide) (by decide)
    · intro hd
      have hp0 := root 26801 147320973183733 prime_witness_147320973183733 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 840690793 prime_witness_840690793 (by decide) (by decide) hp0 (by decide)
      have hp2 := next 546613 prime_witness_546613 (by decide) (by decide) hp1 (by decide)
      have hp3 := next 811 (by norm_num) (by decide) (by decide) hp2 (by decide)
      have hp4 := next 29 (by norm_num) (by decide) (by decide) hp3 (by decide)
      exact impossible hp4 (by decide) (by decide)
    · intro hd
      have hp0 := root 26833 2458439461 prime_witness_2458439461 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 38729 (by norm_num) (by decide) (by decide) hp0 (by decide)
      exact impossible hp1 (by decide) (by decide)
    · exact forbidResidue 26849 128106352037 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 26881 11720117 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 26891 149944217 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 26947 5014728913 prime_witness_5014728913 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 192874189 prime_witness_192874189 (by decide) (by decide) hp0 (by decide)
      exact impossible hp1 (by decide) (by decide)
    · exact forbidResidue 26953 9084778181 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 26987 13169657 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 26993 16444459517 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 27017 20924342297 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 27043 56141269 prime_witness_56141269 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      exact impossible hp0 (by decide) (by decide)
    · exact forbidResidue 27059 9620026070657 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 27067 1095960910757 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 27073 108293 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 27091 729614813 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 27107 542141 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 27179 983553653 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 27211 115374641 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 27241 10569509 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 27259 109037 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 27283 109133 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 27299 689245153 prime_witness_689245153 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 26509429 prime_witness_26509429 (by decide) (by decide) hp0 (by decide)
      exact impossible hp1 (by decide) (by decide)
    · exact forbidResidue 27329 13992449 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 27337 236629073 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 27409 12558365257 prime_witness_12558365257 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 146027503 prime_witness_146027503 (by decide) (by decide) hp0 (by decide)
      have hp2 := next 1277 (by norm_num) (by decide) (by decide) hp1 (by decide)
      exact impossible hp2 (by decide) (by decide)
    · exact forbidResidue 27427 7679561 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 27457 109829 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 27481 439697 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 27539 106683552413 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 27611 220889 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 27617 15134117 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 27689 138410265524646497 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 27691 486807781 prime_witness_486807781 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 2932577 prime_witness_2932577 (by decide) (by decide) hp0 (by decide)
      exact impossible hp1 (by decide) (by decide)
    · exact forbidResidue 27697 775517 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 27737 6324037 prime_witness_6324037 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 1373 (by norm_num) (by decide) (by decide) hp0 (by decide)
      exact impossible hp1 (by decide) (by decide)
    · exact forbidResidue 27739 776693 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 27763 111053 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 27779 1990643141 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 27793 5105574101 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 27803 667273 prime_witness_667273 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 7759 (by norm_num) (by decide) (by decide) hp0 (by decide)
      exact impossible hp1 (by decide) (by decide)
    · intro hd
      have hp0 := root 27809 7136679289 prime_witness_7136679289 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      exact impossible hp0 (by decide) (by decide)
    · exact forbidResidue 27817 111269 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 27827 3691084589 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 27851 557021 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 27883 111533 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 27947 4638307697 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 27953 17330861 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 27961 6039577 prime_witness_6039577 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 36383 (by norm_num) (by decide) (by decide) hp0 (by decide)
      exact impossible hp1 (by decide) (by decide)
    · intro hd
      have hp0 := root 28001 15120541 prime_witness_15120541 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 13721 (by norm_num) (by decide) (by decide) hp0 (by decide)
      exact impossible hp1 (by decide) (by decide)
    · exact forbidResidue 28019 309553913 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 28027 20964197 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 28051 132737333 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 28057 9763837 prime_witness_9763837 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 331 (by norm_num) (by decide) (by decide) hp0 (by decide)
      have hp2 := next 83 (by norm_num) (by decide) (by decide) hp1 (by decide)
      exact impossible hp2 (by decide) (by decide)
    · intro hd
      have hp0 := root 28081 32012341 prime_witness_32012341 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 16006171 prime_witness_16006171 (by decide) (by decide) hp0 (by decide)
      have hp2 := next 43973 (by norm_num) (by decide) (by decide) hp1 (by decide)
      exact impossible hp2 (by decide) (by decide)
    · exact forbidResidue 28097 19264089917 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 28099 112397 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 28123 1683442781 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 28163 39562706489 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 28201 8976039889 prime_witness_8976039889 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      exact impossible hp0 (by decide) (by decide)
    · exact forbidResidue 28211 973166657 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 28219 112877 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 28289 226313 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 28297 113189 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 28307 679369 prime_witness_679369 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      exact impossible hp0 (by decide) (by decide)
    · exact forbidResidue 28393 1446793709 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 28403 1249733 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 28409 64999793 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 28411 454577 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 28433 9439757 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 28499 1367953 prime_witness_1367953 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 97711 prime_witness_97711 (by decide) (by decide) hp0 (by decide)
      have hp2 := next 197 (by norm_num) (by decide) (by decide) hp1 (by decide)
      exact impossible hp2 (by decide) (by decide)
    · intro hd
      have hp0 := root 28513 7527433 prime_witness_7527433 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 3763717 prime_witness_3763717 (by decide) (by decide) hp0 (by decide)
      have hp2 := next 83 (by norm_num) (by decide) (by decide) hp1 (by decide)
      exact impossible hp2 (by decide) (by decide)
    · exact forbidResidue 28537 4565921 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 28547 2854519012021 prime_witness_2854519012021 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 121748657 prime_witness_121748657 (by decide) (by decide) hp0 (by decide)
      exact impossible hp1 (by decide) (by decide)
    · exact forbidResidue 28571 1599977 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 28603 5606189 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 28619 228953 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 28643 4353737 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 28649 2951586365370281 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 28657 92848681 prime_witness_92848681 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 1132301 prime_witness_1132301 (by decide) (by decide) hp0 (by decide)
      exact impossible hp1 (by decide) (by decide)
  · simp only [excludedCompositeIndices, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      | rfl | rfl | rfl | rfl
    · intro hd
      have hp0 := root 70801193 42523196515801 prime_witness_42523196515801 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 21261598257901 prime_witness_21261598257901 (by decide) (by decide) hp0 (by decide)
      have hp2 := next 213800437 prime_witness_213800437 (by decide) (by decide) hp1 (by decide)
      have hp3 := next 106900219 prime_witness_106900219 (by decide) (by decide) hp2 (by decide)
      exact impossible hp3 (by decide) (by decide)
    · intro hd
      have hp0 := root 71083891 25590200761 prime_witness_25590200761 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 2741 (by norm_num) (by decide) (by decide) hp0 (by decide)
      exact impossible hp1 (by decide) (by decide)
    · intro hd
      have hp0 := root 71093249 1706237977 prime_witness_1706237977 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 1290649 prime_witness_1290649 (by decide) (by decide) hp0 (by decide)
      exact impossible hp1 (by decide) (by decide)
    · exact forbidResidue 71095769 2975500124189 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 71186513 62074639337 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 71259691 3705503933 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 71768227 287072909 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 71806817 6031772629 prime_witness_6031772629 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      exact impossible hp0 (by decide) (by decide)
    · intro hd
      have hp0 := root 71822249 760166683417 prime_witness_760166683417 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 16525362683 prime_witness_16525362683 (by decide) (by decide) hp0 (by decide)
      exact impossible hp1 (by decide) (by decide)
    · intro hd
      have hp0 := root 71939201 3345172846501 prime_witness_3345172846501 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 1773686557 prime_witness_1773686557 (by decide) (by decide) hp0 (by decide)
      have hp2 := next 126691897 prime_witness_126691897 (by decide) (by decide) hp1 (by decide)
      have hp3 := next 498787 prime_witness_498787 (by decide) (by decide) hp2 (by decide)
      have hp4 := next 6563 (by norm_num) (by decide) (by decide) hp3 (by decide)
      exact impossible hp4 (by decide) (by decide)
    · exact forbidResidue 72346907 1225556604581 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 72433099 394163830546637 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 72485617 1739654809 prime_witness_1739654809 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      exact impossible hp0 (by decide) (by decide)
    · exact forbidResidue 72514171 17830944592217 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 72568459 30478752781 prime_witness_30478752781 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 15239376391 prime_witness_15239376391 (by decide) (by decide) hp0 (by decide)
      have hp2 := next 1904922049 prime_witness_1904922049 (by decide) (by decide) hp1 (by decide)
      exact impossible hp2 (by decide) (by decide)
    · exact forbidResidue 72688657 36925837757 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 72691889 6571637533157 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 72698177 22763543974949 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 72931993 3792463637 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 72986891 583895129 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 73047529 2045330813 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 73199611 15811115977 prime_witness_15811115977 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 1129365427 prime_witness_1129365427 (by decide) (by decide) hp0 (by decide)
      have hp2 := next 8167 (by norm_num) (by decide) (by decide) hp1 (by decide)
      have hp3 := next 1021 (by norm_num) (by decide) (by decide) hp2 (by decide)
      have hp4 := next 73 (by norm_num) (by decide) (by decide) hp3 (by decide)
      have hp5 := next 37 (by norm_num) (by decide) (by decide) hp4 (by decide)
      have hp6 := next 19 (by norm_num) (by decide) (by decide) hp5 (by decide)
      exact impossible hp6 (by decide) (by decide)
    · intro hd
      have hp0 := root 73260449 10549504657 prime_witness_10549504657 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 68503277 prime_witness_68503277 (by decide) (by decide) hp0 (by decide)
      exact impossible hp1 (by decide) (by decide)
    · exact forbidResidue 73365827 74816122668137 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 73475939 120500539961 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 73582507 15305161457 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 73675643 1421490488477701 prime_witness_1421490488477701 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 5113275138409 prime_witness_5113275138409 (by decide) (by decide) hp0 (by decide)
      exact impossible hp1 (by decide) (by decide)
    · exact forbidResidue 73697051 38963041287293 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 73845979 1734494354753 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 73982123 221166597423581 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 74238049 27009286987181 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 74479523 1489590461 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 74552267 31311952141 prime_witness_31311952141 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 229799 prime_witness_229799 (by decide) (by decide) hp0 (by decide)
      exact impossible hp1 (by decide) (by decide)
    · exact forbidResidue 74566363 298265453 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 75147931 754184635517 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 75411811 207231656629 prime_witness_207231656629 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      exact impossible hp0 (by decide) (by decide)
    · intro hd
      have hp0 := root 75424259 35113914625969 prime_witness_35113914625969 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      exact impossible hp0 (by decide) (by decide)
    · exact forbidResidue 75502507 4832160449 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 76061939 1650848324057 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 76119193 304476773 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)

end OMA.Erdos1052H2AdditionalIndexExclusions28672
