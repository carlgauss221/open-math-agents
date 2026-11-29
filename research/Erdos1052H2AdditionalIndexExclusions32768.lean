import Erdos1052H2IndexRefinement6144
import Erdos1052PrimeIndexCertificates
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052H2AdditionalIndexExclusions32768

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)
open private squarePower squarePower_modEq prime_of_lucas_list from Erdos1052PrimeIndexCertificates
open private impossible_factor_residue pow_add_one_dvd_of_dvd_half from Erdos1052H2IndexRefinement6144

/-- The excluded prime indices in the interval from 30720 to 32768. -/
def excludedPrimeIndices : List ℕ :=
  [30763, 30803, 30809, 30817, 30841, 30851, 30859, 30937, 30971, 31019, 31033, 31051,
   31081, 31091, 31121, 31123, 31139, 31147, 31177, 31219, 31249, 31259, 31267, 31307,
   31379, 31387, 31481, 31489, 31531, 31547, 31627, 31643, 31649, 31657, 31667, 31699,
   31723, 31769, 31771, 31793, 31817, 31849, 31859, 31873, 31883, 31891, 31907, 31963,
   32009, 32027, 32051, 32059, 32083, 32099, 32203, 32233, 32257, 32297, 32299, 32321,
   32323, 32353, 32369, 32371, 32377, 32401, 32411, 32441, 32443, 32467, 32491, 32507,
   32531, 32537, 32563, 32569, 32579, 32587, 32603, 32609, 32633, 32707]

/-- Additional two-prime products ruled out by the geometric factor. -/
def excludedCompositeIndices : List ℕ :=
  [81635731, 81738457, 82050817, 82053737, 82112579, 82144001, 82305889, 82367843,
   82773521, 82835827, 82881041, 82942187, 83012219, 83219897, 83258867, 83262409,
   83282539, 83302699, 83325083, 83375147, 83383939, 83411201, 83473987, 83484523,
   83730041, 83768753, 83836451, 84027059, 84282697, 84303953, 84346139, 84367411,
   84832651, 85031971, 85095977, 85175449, 85239563, 85249651, 85260473, 85324651,
   85521379, 85598081, 85690907, 85988491, 86053217, 86198059, 86308459, 86322881,
   86344529, 86409523, 86489657, 86514577, 86579699, 86712649, 86918441, 86983867]

private theorem geometric_dvd {p d : ℕ} (hd : d < 2 ^ 27)
    (h : (squarePower p 4 27 d + 1) % p = 0) : p ∣ 4 ^ d + 1 := by
  have hmod := (squarePower_modEq p 4 27 d hd).symm.add_right 1
  exact Nat.modEq_zero_iff_dvd.mp (hmod.trans (by simpa [Nat.ModEq] using h))

section Arithmetic

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

private theorem prime_witness_51439 : (51439 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 3) (fuel := 16) (by decide)
    [2, 3, 8573] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_56369 : (56369 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 3) (fuel := 16) (by decide)
    [2, 2, 2, 2, 13, 271] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_60913 : (60913 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 16) (by decide)
    [2, 2, 2, 2, 3, 3, 3, 3, 47] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_65287 : (65287 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 3) (fuel := 16) (by decide)
    [2, 3, 3, 3, 3, 13, 31] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_66749 : (66749 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 3) (fuel := 17) (by decide)
    [2, 2, 11, 37, 41] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_81131 : (81131 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 17) (by decide)
    [2, 5, 7, 19, 61] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_87481 : (87481 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 29) (fuel := 17) (by decide)
    [2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 5] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_98641 : (98641 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 17) (fuel := 17) (by decide)
    [2, 2, 2, 2, 3, 3, 5, 137] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_102877 : (102877 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 17) (by decide)
    [2, 2, 3, 8573] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_121607 : (121607 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 17) (by decide)
    [2, 41, 1483] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_159871 : (159871 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 18) (by decide)
    [2, 3, 5, 73, 73] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_373669 : (373669 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 10) (fuel := 19) (by decide)
    [2, 2, 3, 31139] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_383557 : (383557 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 19) (by decide)
    [2, 2, 3, 31963] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_390829 : (390829 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 19) (by decide)
    [2, 2, 3, 32569] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_445271 : (445271 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 7) (fuel := 19) (by decide)
    [2, 5, 7, 6361] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_450817 : (450817 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 7) (fuel := 19) (by decide)
    [2, 2, 2, 2, 2, 2, 2, 2, 3, 587] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_464213 : (464213 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 3) (fuel := 19) (by decide)
    [2, 2, 7, 59, 281] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_591847 : (591847 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 3) (fuel := 20) (by decide)
    [2, 3, 98641] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  all_goals first | exact prime_witness_98641 | norm_num

private theorem prime_witness_595277 : (595277 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 20) (by decide)
    [2, 2, 11, 83, 163] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_738313 : (738313 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 20) (by decide)
    [2, 2, 2, 3, 30763] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_781897 : (781897 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 11) (fuel := 20) (by decide)
    [2, 2, 2, 3, 32579] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_783193 : (783193 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 20) (by decide)
    [2, 2, 2, 3, 32633] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_890543 : (890543 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 20) (by decide)
    [2, 445271] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  all_goals first | exact prime_witness_445271 | norm_num

private theorem prime_witness_987803 : (987803 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 20) (by decide)
    [2, 17, 17, 1709] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_1052027 : (1052027 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 21) (by decide)
    [2, 229, 2297] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_1709479 : (1709479 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 3) (fuel := 21) (by decide)
    [2, 3, 3, 3, 31657] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_2211359 : (2211359 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 13) (fuel := 22) (by decide)
    [2, 23, 48073] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_2214907 : (2214907 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 22) (by decide)
    [2, 3, 19, 19429] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_2557937 : (2557937 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 3) (fuel := 22) (by decide)
    [2, 2, 2, 2, 159871] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | exact prime_witness_159871 | norm_num

private theorem prime_witness_3418957 : (3418957 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 22) (by decide)
    [2, 2, 3, 3, 3, 31657] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_3503629 : (3503629 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 10) (fuel := 22) (by decide)
    [2, 2, 3, 3, 3, 32441] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_4622257 : (4622257 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 7) (fuel := 23) (by decide)
    [2, 2, 2, 2, 3, 3, 32099] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_5969473 : (5969473 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 19) (fuel := 23) (by decide)
    [2, 2, 2, 2, 2, 2, 3, 31091] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_8156989 : (8156989 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 23) (by decide)
    [2, 2, 3, 3, 7, 32369] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_9244513 : (9244513 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 24) (by decide)
    [2, 2, 2, 2, 2, 3, 3, 32099] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_11144479 : (11144479 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 3) (fuel := 24) (by decide)
    [2, 3, 107, 17359] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_11905541 : (11905541 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 24) (by decide)
    [2, 2, 5, 595277] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | exact prime_witness_595277 | norm_num

private theorem prime_witness_15804847 : (15804847 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 13) (fuel := 24) (by decide)
    [2, 3, 3, 19, 37, 1249] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_16004273 : (16004273 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 3) (fuel := 24) (by decide)
    [2, 2, 2, 2, 191, 5237] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_16313977 : (16313977 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 29) (fuel := 24) (by decide)
    [2, 2, 2, 3, 3, 7, 32369] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_18648599 : (18648599 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 7) (fuel := 25) (by decide)
    [2, 223, 41813] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_19128229 : (19128229 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 25) (by decide)
    [2, 2, 3, 7, 7, 32531] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_21353797 : (21353797 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 25) (by decide)
    [2, 2, 3, 3, 19, 31219] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_35768917 : (35768917 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 26) (by decide)
    [2, 2, 3, 3, 31, 32051] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_37297199 : (37297199 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 7) (fuel := 26) (by decide)
    [2, 18648599] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  all_goals first | exact prime_witness_18648599 | norm_num

private theorem prime_witness_49372441 : (49372441 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 11) (fuel := 26) (by decide)
    [2, 2, 2, 3, 5, 13, 31649] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_85512073 : (85512073 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 27) (by decide)
    [2, 2, 2, 3, 113, 31531] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_222480341 : (222480341 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 28) (by decide)
    [2, 2, 5, 673, 16529] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_223429621 : (223429621 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 28) (by decide)
    [2, 2, 3, 5, 809, 4603] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_437375929 : (437375929 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 17) (fuel := 29) (by decide)
    [2, 2, 2, 3, 11, 53, 31259] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_449477377 : (449477377 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 29) (by decide)
    [2, 2, 2, 2, 2, 2, 2, 2, 3, 19, 30803] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_505392749 : (505392749 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 29) (by decide)
    [2, 2, 7, 3769, 4789] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_518340913 : (518340913 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 29) (by decide)
    [2, 2, 2, 2, 3, 61, 211, 839] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_736196557 : (736196557 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 7) (fuel := 30) (by decide)
    [2, 2, 3, 31, 61, 32443] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_1005225037 : (1005225037 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 30) (by decide)
    [2, 2, 3, 3761, 22273] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_1790265553 : (1790265553 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 7) (fuel := 31) (by decide)
    [2, 2, 2, 2, 3, 37297199] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact prime_witness_37297199 | norm_num

private theorem prime_witness_2071403017 : (2071403017 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 31) (by decide)
    [2, 2, 2, 3, 7211, 11969] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_2669764093 : (2669764093 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 32) (by decide)
    [2, 2, 3, 222480341] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | exact prime_witness_222480341 | norm_num

private theorem prime_witness_3128014693 : (3128014693 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 15) (fuel := 32) (by decide)
    [2, 2, 3, 3, 3, 11, 83, 31723] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_3667720129 : (3667720129 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 7) (fuel := 32) (by decide)
    [2, 2, 2, 2, 2, 2, 3, 599, 31891] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_5466479449 : (5466479449 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 13) (fuel := 33) (by decide)
    [2, 2, 2, 3, 103, 2211359] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact prime_witness_2211359 | norm_num

private theorem prime_witness_6015564817 : (6015564817 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 7) (fuel := 33) (by decide)
    [2, 2, 2, 2, 3, 4027, 31121] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_26037716917 : (26037716917 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 35) (by decide)
    [2, 2, 3, 32507, 66749] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | exact prime_witness_66749 | norm_num

private theorem prime_witness_54664794491 : (54664794491 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 36) (by decide)
    [2, 5, 5466479449] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  all_goals first | exact prime_witness_5466479449 | norm_num

private theorem prime_witness_67722628367 : (67722628367 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 36) (by decide)
    [2, 67, 505392749] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  all_goals first | exact prime_witness_505392749 | norm_num

private theorem prime_witness_78929405917 : (78929405917 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 37) (by decide)
    [2, 2, 3, 79, 7817, 10651] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_91990891633 : (91990891633 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 37) (by decide)
    [2, 2, 2, 2, 3, 23, 2659, 31337] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_136101857291 : (136101857291 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 7) (fuel := 37) (by decide)
    [2, 5, 7, 223, 863, 10103] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_159343760743 : (159343760743 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 38) (by decide)
    [2, 3, 2383, 11144479] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | exact prime_witness_11144479 | norm_num

private theorem prime_witness_530500786177 : (530500786177 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 7) (fuel := 39) (by decide)
    [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 2657, 32497] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_634110412489 : (634110412489 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 13) (fuel := 40) (by decide)
    [2, 2, 2, 3, 7, 47, 2593, 30971] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_811608284273 : (811608284273 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 3) (fuel := 40) (by decide)
    [2, 2, 2, 2, 19, 2669764093] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact prime_witness_2669764093 | norm_num

private theorem prime_witness_871528930429 : (871528930429 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 40) (by decide)
    [2, 2, 3, 13, 67, 7817, 10667] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_1268220824977 : (1268220824977 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 41) (by decide)
    [2, 2, 2, 2, 3, 7, 47, 2593, 30971] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_4501272488491 : (4501272488491 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 3) (fuel := 43) (by decide)
    [2, 3, 3, 3, 3, 5, 67, 2659, 31193] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_7977640270339 : (7977640270339 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 43) (by decide)
    [2, 3, 3, 19, 281, 7561, 10979] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_9002544976981 : (9002544976981 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 44) (by decide)
    [2, 2, 3, 3, 3, 3, 5, 67, 2659, 31193] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_15955280540677 : (15955280540677 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 44) (by decide)
    [2, 2, 3, 3, 19, 281, 7561, 10979] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_22129748987209 : (22129748987209 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 11) (fuel := 45) (by decide)
    [2, 2, 2, 3, 17, 659, 2657, 30977] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_24730728349141 : (24730728349141 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 45) (by decide)
    [2, 2, 3, 3, 3, 3, 5, 11, 17, 7211, 11321] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_27594681665281 : (27594681665281 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 7) (fuel := 45) (by decide)
    [2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 83, 2659, 32561] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_269671506157393 : (269671506157393 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 48) (by decide)
    [2, 2, 2, 2, 3, 2659, 32363, 65287] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact prime_witness_65287 | norm_num

private theorem prime_witness_287208830255713 : (287208830255713 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 49) (by decide)
    [2, 2, 2, 2, 2, 3, 2659, 31321, 35923] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_930361765131529 : (930361765131529 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 7) (fuel := 50) (by decide)
    [2, 2, 2, 3, 2657, 32363, 450817] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact prime_witness_450817 | norm_num

private theorem prime_witness_6284367158554633 : (6284367158554633 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 15) (fuel := 53) (by decide)
    [2, 2, 2, 3, 7, 137, 2659, 3271, 31393] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_6727174891047973 : (6727174891047973 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 7) (fuel := 53) (by decide)
    [2, 2, 3, 3, 2659, 31729, 2214907] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact prime_witness_2214907 | norm_num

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
      | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · intro hd
      have hp0 := root 30763 738313 prime_witness_738313 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 1187 (by norm_num) (by decide) (by decide) hp0 (by decide)
      exact impossible hp1 (by decide) (by decide)
    · intro hd
      have hp0 := root 30803 449477377 prime_witness_449477377 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 87481 prime_witness_87481 (by decide) (by decide) hp0 (by decide)
      have hp2 := next 83 (by norm_num) (by decide) (by decide) hp1 (by decide)
      exact impossible hp2 (by decide) (by decide)
    · exact forbidResidue 30809 246473 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 30817 123269 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 30841 2714009 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 30851 1702851797 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 30859 858086708429 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 30937 10518581 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 30971 1268220824977 prime_witness_1268220824977 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 634110412489 prime_witness_634110412489 (by decide) (by decide) hp0 (by decide)
      exact impossible hp1 (by decide) (by decide)
    · exact forbidResidue 31019 332275529 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 31033 124133 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 31051 48191153 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 31081 32572889 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 31091 5969473 prime_witness_5969473 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 60913 prime_witness_60913 (by decide) (by decide) hp0 (by decide)
      have hp2 := next 229 (by norm_num) (by decide) (by decide) hp1 (by decide)
      exact impossible hp2 (by decide) (by decide)
    · intro hd
      have hp0 := root 31121 6015564817 prime_witness_6015564817 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 24923 (by norm_num) (by decide) (by decide) hp0 (by decide)
      exact impossible hp1 (by decide) (by decide)
    · exact forbidResidue 31123 124493 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 31139 373669 prime_witness_373669 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      exact impossible hp0 (by decide) (by decide)
    · exact forbidResidue 31147 19186553 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 31177 128769864269 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 31219 21353797 prime_witness_21353797 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 464213 prime_witness_464213 (by decide) (by decide) hp0 (by decide)
      exact impossible hp1 (by decide) (by decide)
    · exact forbidResidue 31249 6499793 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 31259 437375929 prime_witness_437375929 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      exact impossible hp0 (by decide) (by decide)
    · exact forbidResidue 31267 15263767099661 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 31307 143673458261 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 31379 251033 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 31387 878837 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 31481 18007133 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 31489 7683317 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 31531 85512073 prime_witness_85512073 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 81131 prime_witness_81131 (by decide) (by decide) hp0 (by decide)
      exact impossible hp1 (by decide) (by decide)
    · exact forbidResidue 31547 630941 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 31627 20560080161 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 31643 5452215473 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 31649 49372441 prime_witness_49372441 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 121607 prime_witness_121607 (by decide) (by decide) hp0 (by decide)
      exact impossible hp1 (by decide) (by decide)
    · intro hd
      have hp0 := root 31657 3418957 prime_witness_3418957 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 1709479 prime_witness_1709479 (by decide) (by decide) hp0 (by decide)
      exact impossible hp1 (by decide) (by decide)
    · exact forbidResidue 31667 204116741909 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 31699 123752897 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 31723 3128014693 prime_witness_3128014693 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 223429621 prime_witness_223429621 (by decide) (by decide) hp0 (by decide)
      have hp2 := next 16883 (by norm_num) (by decide) (by decide) hp1 (by decide)
      exact impossible hp2 (by decide) (by decide)
    · exact forbidResidue 31769 182099909 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 31771 2414597 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 31793 22763789 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 31817 254537 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 31849 3567089 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 31859 254873 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 31873 127493 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 31883 60471083249 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 31891 3667720129 prime_witness_3667720129 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      exact impossible hp0 (by decide) (by decide)
    · exact forbidResidue 31907 2169677 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 31963 383557 prime_witness_383557 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 27397 (by norm_num) (by decide) (by decide) hp0 (by decide)
      have hp2 := next 19 (by norm_num) (by decide) (by decide) hp1 (by decide)
      exact impossible hp2 (by decide) (by decide)
    · exact forbidResidue 32009 1408397 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 32027 24468629 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 32051 35768917 prime_witness_35768917 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 1052027 prime_witness_1052027 (by decide) (by decide) hp0 (by decide)
      exact impossible hp1 (by decide) (by decide)
    · exact forbidResidue 32059 128237 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 32083 13988189 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 32099 9244513 prime_witness_9244513 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 4622257 prime_witness_4622257 (by decide) (by decide) hp0 (by decide)
      have hp2 := next 56369 prime_witness_56369 (by decide) (by decide) hp1 (by decide)
      exact impossible hp2 (by decide) (by decide)
    · exact forbidResidue 32203 128813 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 32233 3610097 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 32257 2838617 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 32297 7622093 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 32299 129197 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 32321 258569 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 32323 129293 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 32353 3206570537 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 32369 16313977 prime_witness_16313977 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 8156989 prime_witness_8156989 (by decide) (by decide) hp0 (by decide)
      exact impossible hp1 (by decide) (by decide)
    · exact forbidResidue 32371 3155136629 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 32377 129509 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 32401 107760930653 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 32411 173722961 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 32441 3503629 prime_witness_3503629 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      exact impossible hp0 (by decide) (by decide)
    · intro hd
      have hp0 := root 32443 736196557 prime_witness_736196557 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 16004273 prime_witness_16004273 (by decide) (by decide) hp0 (by decide)
      exact impossible hp1 (by decide) (by decide)
    · exact forbidResidue 32467 8832263590061 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 32491 11680124609 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 32507 26037716917 prime_witness_26037716917 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 591847 prime_witness_591847 (by decide) (by decide) hp0 (by decide)
      have hp2 := next 443 (by norm_num) (by decide) (by decide) hp1 (by decide)
      exact impossible hp2 (by decide) (by decide)
    · intro hd
      have hp0 := root 32531 19128229 prime_witness_19128229 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      exact impossible hp0 (by decide) (by decide)
    · exact forbidResidue 32537 25650478877 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 32563 130253 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 32569 390829 prime_witness_390829 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      exact impossible hp0 (by decide) (by decide)
    · intro hd
      have hp0 := root 32579 781897 prime_witness_781897 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 29 (by norm_num) (by decide) (by decide) hp0 (by decide)
      exact impossible hp1 (by decide) (by decide)
    · exact forbidResidue 32587 130349 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 32603 50519783033 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 32609 260873 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 32633 783193 prime_witness_783193 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 2029 (by norm_num) (by decide) (by decide) hp0 (by decide)
      exact impossible hp1 (by decide) (by decide)
    · exact forbidResidue 32707 130829 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
  · simp only [excludedCompositeIndices, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · intro hd
      have hp0 := root 81635731 24730728349141 prime_witness_24730728349141 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 1790265553 prime_witness_1790265553 (by decide) (by decide) hp0 (by decide)
      have hp2 := next 102877 prime_witness_102877 (by decide) (by decide) hp1 (by decide)
      have hp3 := next 51439 prime_witness_51439 (by decide) (by decide) hp2 (by decide)
      exact impossible hp3 (by decide) (by decide)
    · exact forbidResidue 81738457 22886767961 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 82050817 328203269 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 82053737 656429897 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 82112579 8539708217 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 82144001 101620343637101 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 82305889 22129748987209 prime_witness_22129748987209 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      exact impossible hp0 (by decide) (by decide)
    · exact forbidResidue 82367843 216133220033 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 82773521 13504046352254921 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 82835827 6295522853 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 82881041 663048329 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 82942187 9002544976981 prime_witness_9002544976981 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 4501272488491 prime_witness_4501272488491 (by decide) (by decide) hp0 (by decide)
      have hp2 := next 518340913 prime_witness_518340913 (by decide) (by decide) hp1 (by decide)
      have hp3 := next 263 (by norm_num) (by decide) (by decide) hp2 (by decide)
      exact impossible hp3 (by decide) (by decide)
    · intro hd
      have hp0 := root 83012219 15955280540677 prime_witness_15955280540677 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 7977640270339 prime_witness_7977640270339 (by decide) (by decide) hp0 (by decide)
      exact impossible hp1 (by decide) (by decide)
    · exact forbidResidue 83219897 95536441757 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 83258867 78929405917 prime_witness_78929405917 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 15804847 prime_witness_15804847 (by decide) (by decide) hp0 (by decide)
      have hp2 := next 987803 prime_witness_987803 (by decide) (by decide) hp1 (by decide)
      exact impossible hp2 (by decide) (by decide)
    · exact forbidResidue 83262409 70265480004737 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 83282539 287208830255713 prime_witness_287208830255713 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 54664794491 prime_witness_54664794491 (by decide) (by decide) hp0 (by decide)
      exact impossible hp1 (by decide) (by decide)
    · exact forbidResidue 83302699 1506779219513 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 83325083 91990891633 prime_witness_91990891633 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 47741 (by norm_num) (by decide) (by decide) hp0 (by decide)
      exact impossible hp1 (by decide) (by decide)
    · exact forbidResidue 83375147 2230785433133 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 83383939 871528930429 prime_witness_871528930429 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      exact impossible hp0 (by decide) (by decide)
    · exact forbidResidue 83411201 1668224021 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 83473987 6284367158554633 prime_witness_6284367158554633 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 136101857291 prime_witness_136101857291 (by decide) (by decide) hp0 (by decide)
      exact impossible hp1 (by decide) (by decide)
    · exact forbidResidue 83484523 2502865999541 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 83730041 30812655089 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 83768753 1005225037 prime_witness_1005225037 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 11159 (by norm_num) (by decide) (by decide) hp0 (by decide)
      exact impossible hp1 (by decide) (by decide)
    · exact forbidResidue 83836451 9725028317 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 84027059 16805411801 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 84282697 337130789 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 84303953 34058797013 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 84346139 674769113 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 84367411 6727174891047973 prime_witness_6727174891047973 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 159343760743 prime_witness_159343760743 (by decide) (by decide) hp0 (by decide)
      have hp2 := next 11905541 prime_witness_11905541 (by decide) (by decide) hp1 (by decide)
      exact impossible hp2 (by decide) (by decide)
    · exact forbidResidue 84832651 2375314229 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 85031971 2118656589437 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 85095977 541891181537 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 85175449 26972679785729 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 85239563 771317803423913 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 85249651 20457188251169 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 85260473 1805475776249 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 85324651 142948483403549 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 85521379 7525881353 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 85598081 684784649 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 85690907 72665889137 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 85988491 930361765131529 prime_witness_930361765131529 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      exact impossible hp0 (by decide) (by decide)
    · intro hd
      have hp0 := root 86053217 269671506157393 prime_witness_269671506157393 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 67722628367 prime_witness_67722628367 (by decide) (by decide) hp0 (by decide)
      exact impossible hp1 (by decide) (by decide)
    · exact forbidResidue 86198059 344792237 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 86308459 2071403017 prime_witness_2071403017 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 890543 prime_witness_890543 (by decide) (by decide) hp0 (by decide)
      exact impossible hp1 (by decide) (by decide)
    · exact forbidResidue 86322881 176789260289 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 86344529 530500786177 prime_witness_530500786177 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 2557937 prime_witness_2557937 (by decide) (by decide) hp0 (by decide)
      exact impossible hp1 (by decide) (by decide)
    · exact forbidResidue 86409523 345638093 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 86489657 26638814357 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 86514577 6578222376773 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 86579699 27594681665281 prime_witness_27594681665281 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 811608284273 prime_witness_811608284273 (by decide) (by decide) hp0 (by decide)
      exact impossible hp1 (by decide) (by decide)
    · exact forbidResidue 86712649 2427954173 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 86918441 1198531246878269 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 86983867 2435548277 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)

end OMA.Erdos1052H2AdditionalIndexExclusions32768
