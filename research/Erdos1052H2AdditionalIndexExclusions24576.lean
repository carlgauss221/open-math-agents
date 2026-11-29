import Erdos1052H2IndexRefinement6144
import Erdos1052PrimeIndexCertificates
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052H2AdditionalIndexExclusions24576

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)
open private squarePower squarePower_modEq prime_of_lucas_list from Erdos1052PrimeIndexCertificates
open private impossible_factor_residue pow_add_one_dvd_of_dvd_half from Erdos1052H2IndexRefinement6144

/-- The excluded prime indices in the interval from 22528 to 24576. -/
def excludedPrimeIndices : List ℕ :=
  [22531, 22571, 22619, 22651, 22691, 22697, 22699, 22721, 22769, 22777, 22787, 22811,
   22817, 22859, 22907, 22921, 22937, 22961, 22963, 22993, 23003, 23011, 23017, 23027,
   23041, 23057, 23059, 23081, 23099, 23131, 23201, 23203, 23209, 23227, 23251, 23291,
   23321, 23339, 23369, 23371, 23417, 23459, 23473, 23497, 23531, 23537, 23539, 23561,
   23563, 23593, 23609, 23627, 23633, 23689, 23747, 23753, 23761, 23801, 23819, 23827,
   23833, 23857, 23873, 23899, 23929, 23971, 23977, 23993, 24001, 24019, 24043, 24049,
   24083, 24091, 24097, 24107, 24113, 24121, 24137, 24169, 24179, 24203, 24251, 24281,
   24329, 24337, 24371, 24379, 24419, 24443, 24473, 24481, 24499, 24547, 24571]

/-- Additional two-prime products ruled out by the geometric factor. -/
def excludedCompositeIndices : List ℕ :=
  [59939057, 60162451, 60261683, 60417523, 60463001, 60474299, 61105489, 61900129,
   62116259, 62180113, 62561963, 62572417, 62590603, 62773043, 63128801, 63256289,
   63429827, 63978371, 64113977, 64861843, 64989689]

private theorem geometric_dvd {p d : ℕ} (hd : d < 2 ^ 26)
    (h : (squarePower p 4 26 d + 1) % p = 0) : p ∣ 4 ^ d + 1 := by
  have hmod := (squarePower_modEq p 4 26 d hd).symm.add_right 1
  exact Nat.modEq_zero_iff_dvd.mp (hmod.trans (by simpa [Nat.ModEq] using h))

section Arithmetic

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

private theorem prime_witness_51631 : (51631 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 15) (fuel := 16) (by decide)
    [2, 3, 5, 1721] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_65173 : (65173 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 16) (by decide)
    [2, 2, 3, 5431] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_76147 : (76147 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 17) (by decide)
    [2, 3, 7, 7, 7, 37] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_77563 : (77563 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 17) (by decide)
    [2, 3, 3, 31, 139] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_97259 : (97259 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 17) (by decide)
    [2, 7, 6947] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_106487 : (106487 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 17) (by decide)
    [2, 37, 1439] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_184687 : (184687 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 3) (fuel := 18) (by decide)
    [2, 3, 30781] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_224969 : (224969 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 3) (fuel := 18) (by decide)
    [2, 2, 2, 61, 461] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_275053 : (275053 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 19) (by decide)
    [2, 2, 3, 22921] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_278413 : (278413 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 19) (by decide)
    [2, 2, 3, 23201] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_280069 : (280069 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 19) (by decide)
    [2, 2, 3, 23339] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_281509 : (281509 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 19) (by decide)
    [2, 2, 3, 23459] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_283117 : (283117 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 19) (by decide)
    [2, 2, 3, 23593] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_285997 : (285997 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 19) (by decide)
    [2, 2, 3, 23833] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_293483 : (293483 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 19) (by decide)
    [2, 7, 20963] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_293773 : (293773 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 19) (by decide)
    [2, 2, 3, 24481] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_516169 : (516169 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 7) (fuel := 19) (by decide)
    [2, 2, 2, 3, 3, 67, 107] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_550489 : (550489 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 17) (fuel := 20) (by decide)
    [2, 2, 2, 3, 22937] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_577033 : (577033 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 20) (by decide)
    [2, 2, 2, 3, 24043] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_638923 : (638923 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 20) (by decide)
    [2, 3, 106487] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  all_goals first | exact prime_witness_106487 | norm_num

private theorem prime_witness_781997 : (781997 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 20) (by decide)
    [2, 2, 137, 1427] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_820333 : (820333 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 20) (by decide)
    [2, 2, 3, 3, 22787] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_1133533 : (1133533 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 21) (by decide)
    [2, 2, 3, 3, 23, 37, 37] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_1539799 : (1539799 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 21) (by decide)
    [2, 3, 13, 19, 1039] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_1936789 : (1936789 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 21) (by decide)
    [2, 2, 3, 7, 23057] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_3447733 : (3447733 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 22) (by decide)
    [2, 2, 3, 47, 6113] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_4367609 : (4367609 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 3) (fuel := 23) (by decide)
    [2, 2, 2, 7, 23, 3391] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_6801199 : (6801199 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 3) (fuel := 23) (by decide)
    [2, 3, 1133533] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  all_goals first | exact prime_witness_1133533 | norm_num

private theorem prime_witness_7756961 : (7756961 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 3) (fuel := 23) (by decide)
    [2, 2, 2, 2, 2, 5, 48481] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_8394109 : (8394109 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 24) (by decide)
    [2, 2, 3, 29, 24121] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_10083191 : (10083191 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 19) (fuel := 24) (by decide)
    [2, 5, 13, 77563] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | exact prime_witness_77563 | norm_num

private theorem prime_witness_12511951 : (12511951 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 3) (fuel := 24) (by decide)
    [2, 3, 5, 5, 11, 7583] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_12911071 : (12911071 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 24) (by decide)
    [2, 3, 5, 19, 22651] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_15513923 : (15513923 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 24) (by decide)
    [2, 7756961] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  all_goals first | exact prime_witness_7756961 | norm_num

private theorem prime_witness_25822141 : (25822141 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 10) (fuel := 25) (by decide)
    [2, 2, 3, 5, 19, 22651] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_36198653 : (36198653 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 26) (by decide)
    [2, 2, 7, 7, 184687] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | exact prime_witness_184687 | norm_num

private theorem prime_witness_47808251 : (47808251 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 26) (by decide)
    [2, 5, 5, 5, 7, 17, 1607] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_85375481 : (85375481 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 3) (fuel := 27) (by decide)
    [2, 2, 2, 5, 193, 11059] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_112616233 : (112616233 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 27) (by decide)
    [2, 2, 2, 3, 197, 23819] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_118774489 : (118774489 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 23) (fuel := 27) (by decide)
    [2, 2, 2, 3, 7, 29, 24379] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_135236279 : (135236279 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 19) (fuel := 28) (by decide)
    [2, 131, 516169] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  all_goals first | exact prime_witness_516169 | norm_num

private theorem prime_witness_183439579 : (183439579 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 7) (fuel := 28) (by decide)
    [2, 3, 7, 4367609] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | exact prime_witness_4367609 | norm_num

private theorem prime_witness_294281989 : (294281989 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 10) (fuel := 29) (by decide)
    [2, 2, 3, 7, 11, 13, 24499] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_366879157 : (366879157 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 29) (by decide)
    [2, 2, 3, 7, 4367609] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | exact prime_witness_4367609 | norm_num

private theorem prime_witness_419749909 : (419749909 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 29) (by decide)
    [2, 2, 3, 23, 67, 22699] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_490693669 : (490693669 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 10) (fuel := 29) (by decide)
    [2, 2, 3, 31, 89, 14821] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_1200200389 : (1200200389 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 7) (fuel := 31) (by decide)
    [2, 2, 3, 4153, 24083] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_1431584941 : (1431584941 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 13) (fuel := 31) (by decide)
    [2, 2, 3, 5, 1021, 23369] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_1525927009 : (1525927009 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 7) (fuel := 31) (by decide)
    [2, 2, 2, 2, 2, 3, 691, 23003] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_2272636837 : (2272636837 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 14) (fuel := 32) (by decide)
    [2, 2, 3, 3, 4561, 13841] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_2277175081 : (2277175081 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 17) (fuel := 32) (by decide)
    [2, 2, 2, 3, 5, 19, 43, 23227] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_2902766353 : (2902766353 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 32) (by decide)
    [2, 2, 2, 2, 3, 4561, 13259] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_3925549351 : (3925549351 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 32) (by decide)
    [2, 3, 3, 5, 5, 379, 23017] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_7851098701 : (7851098701 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 7) (fuel := 33) (by decide)
    [2, 2, 3, 3, 5, 5, 379, 23017] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_7895291101 : (7895291101 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 17) (fuel := 33) (by decide)
    [2, 2, 3, 5, 5, 1117, 23561] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_8397408949 : (8397408949 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 10) (fuel := 33) (by decide)
    [2, 2, 3, 19, 1621, 22721] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_14366731133 : (14366731133 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 34) (by decide)
    [2, 2, 13, 23, 1193, 10069] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_18485320237 : (18485320237 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 35) (by decide)
    [2, 2, 3, 2411, 638923] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | exact prime_witness_638923 | norm_num

private theorem prime_witness_22746507733 : (22746507733 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 35) (by decide)
    [2, 2, 3, 3, 13, 2017, 24097] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_29056007131 : (29056007131 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 35) (by decide)
    [2, 3, 5, 17, 37, 1539799] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact prime_witness_1539799 | norm_num

private theorem prime_witness_35928799729 : (35928799729 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 17) (fuel := 36) (by decide)
    [2, 2, 2, 2, 3, 23539, 31799] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_87362636233 : (87362636233 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 37) (by decide)
    [2, 2, 2, 3, 59, 2659, 23203] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_102877220569 : (102877220569 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 11) (fuel := 37) (by decide)
    [2, 2, 2, 3, 67, 3761, 17011] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_1894936320671 : (1894936320671 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 7) (fuel := 41) (by decide)
    [2, 5, 73, 223, 2029, 5737] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_3185029536331 : (3185029536331 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 11) (fuel := 42) (by decide)
    [2, 3, 5, 1697, 5227, 11969] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_3789872641343 : (3789872641343 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 42) (by decide)
    [2, 1894936320671] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  all_goals first | exact prime_witness_1894936320671 | norm_num

private theorem prime_witness_4350675086299 : (4350675086299 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 42) (by decide)
    [2, 3, 3, 23971, 10083191] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | exact prime_witness_10083191 | norm_num

private theorem prime_witness_6370059072661 : (6370059072661 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 43) (by decide)
    [2, 2, 3, 5, 1697, 5227, 11969] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_8701350172597 : (8701350172597 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 43) (by decide)
    [2, 2, 3, 3, 23971, 10083191] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact prime_witness_10083191 | norm_num

private theorem prime_witness_10315312953493 : (10315312953493 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 44) (by decide)
    [2, 2, 3, 23747, 36198653] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | exact prime_witness_36198653 | norm_num

private theorem prime_witness_57959892438829 : (57959892438829 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 46) (by decide)
    [2, 2, 3, 4561, 13907, 76147] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact prime_witness_76147 | norm_num

private theorem prime_witness_77974236668821 : (77974236668821 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 7) (fuel := 47) (by decide)
    [2, 2, 3, 5, 37, 73, 20359, 23633] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_374270813230081 : (374270813230081 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 19) (fuel := 49) (by decide)
    [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 13, 31, 2659, 22739] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_811032745247401 : (811032745247401 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 7) (fuel := 50) (by decide)
    [2, 2, 2, 3, 5, 5, 13, 1721, 2657, 22739] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_1123227247595518873 : (1123227247595518873 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 60) (by decide)
    [2, 2, 2, 3, 3, 19, 19, 167, 211, 23753, 51631] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact prime_witness_51631 | norm_num

private theorem prime_witness_276146412921557890559343404611453 : (276146412921557890559343404611453 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 108) (by decide)
    [2, 2, 3, 3, 257, 14387, 22691, 48281, 65173, 29056007131] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact prime_witness_65173 | exact prime_witness_29056007131 | norm_num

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
      | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact forbidResidue 22531 114930646140833 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 22571 180569 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 22619 8323793 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 22651 25822141 prime_witness_25822141 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 12911071 prime_witness_12911071 (by decide) (by decide) hp0 (by decide)
      have hp2 := next 5527 (by norm_num) (by decide) (by decide) hp1 (by decide)
      have hp3 := next 691 (by norm_num) (by decide) (by decide) hp2 (by decide)
      have hp4 := next 173 (by norm_num) (by decide) (by decide) hp3 (by decide)
      exact impossible hp4 (by decide) (by decide)
    · intro hd
      have hp0 := root 22691 276146412921557890559343404611453 prime_witness_276146412921557890559343404611453 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 15513923 prime_witness_15513923 (by decide) (by decide) hp0 (by decide)
      exact impossible hp1 (by decide) (by decide)
    · exact forbidResidue 22697 1271033 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 22699 419749909 prime_witness_419749909 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      exact impossible hp0 (by decide) (by decide)
    · intro hd
      have hp0 := root 22721 8397408949 prime_witness_8397408949 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      exact impossible hp0 (by decide) (by decide)
    · exact forbidResidue 22769 5100257 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 22777 153425873 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 22787 820333 prime_witness_820333 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 109 (by norm_num) (by decide) (by decide) hp0 (by decide)
      exact impossible hp1 (by decide) (by decide)
    · exact forbidResidue 22811 96558766369181 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 22817 182537 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 22859 11764704377 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 22907 57292331189 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 22921 275053 prime_witness_275053 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 149 (by norm_num) (by decide) (by decide) hp0 (by decide)
      exact impossible hp1 (by decide) (by decide)
    · intro hd
      have hp0 := root 22937 550489 prime_witness_550489 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      exact impossible hp0 (by decide) (by decide)
    · exact forbidResidue 22961 5497280188073 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 22963 199318841 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 22993 32098229 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 23003 1525927009 prime_witness_1525927009 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      exact impossible hp0 (by decide) (by decide)
    · exact forbidResidue 23011 19697417 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 23017 7851098701 prime_witness_7851098701 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 3925549351 prime_witness_3925549351 (by decide) (by decide) hp0 (by decide)
      have hp2 := next 490693669 prime_witness_490693669 (by decide) (by decide) hp1 (by decide)
      exact impossible hp2 (by decide) (by decide)
    · exact forbidResidue 23027 1289513 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 23041 7169253233 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 23057 1936789 prime_witness_1936789 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      exact impossible hp0 (by decide) (by decide)
    · exact forbidResidue 23059 92237 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 23081 182881707098408177 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 23099 166989727173954701 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 23131 17849637557 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 23201 278413 prime_witness_278413 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 1301 (by norm_num) (by decide) (by decide) hp0 (by decide)
      exact impossible hp1 (by decide) (by decide)
    · intro hd
      have hp0 := root 23203 87362636233 prime_witness_87362636233 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 135236279 prime_witness_135236279 (by decide) (by decide) hp0 (by decide)
      exact impossible hp1 (by decide) (by decide)
    · exact forbidResidue 23209 72356471237 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 23227 2277175081 prime_witness_2277175081 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 12511951 prime_witness_12511951 (by decide) (by decide) hp0 (by decide)
      have hp2 := next 781997 prime_witness_781997 (by decide) (by decide) hp1 (by decide)
      exact impossible hp2 (by decide) (by decide)
    · exact forbidResidue 23251 41385105929 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 23291 11783714663333 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 23321 1267746817541 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 23339 280069 prime_witness_280069 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      exact impossible hp0 (by decide) (by decide)
    · intro hd
      have hp0 := root 23369 1431584941 prime_witness_1431584941 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 27953 (by norm_num) (by decide) (by decide) hp0 (by decide)
      exact impossible hp1 (by decide) (by decide)
    · exact forbidResidue 23371 8226593 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 23417 1030349 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 23459 281509 prime_witness_281509 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      exact impossible hp0 (by decide) (by decide)
    · exact forbidResidue 23473 93893 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 23497 1974123953 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 23531 220629009101 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 23537 150166061 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 23539 35928799729 prime_witness_35928799729 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      exact impossible hp0 (by decide) (by decide)
    · intro hd
      have hp0 := root 23561 7895291101 prime_witness_7895291101 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 97259 prime_witness_97259 (by decide) (by decide) hp0 (by decide)
      exact impossible hp1 (by decide) (by decide)
    · exact forbidResidue 23563 94253 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 23593 283117 prime_witness_283117 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 757 (by norm_num) (by decide) (by decide) hp0 (by decide)
      have hp2 := next 379 (by norm_num) (by decide) (by decide) hp1 (by decide)
      exact impossible hp2 (by decide) (by decide)
    · exact forbidResidue 23609 2455337 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 23627 189017 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 23633 77974236668821 prime_witness_77974236668821 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 6801199 prime_witness_6801199 (by decide) (by decide) hp0 (by decide)
      exact impossible hp1 (by decide) (by decide)
    · exact forbidResidue 23689 5211581 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 23747 10315312953493 prime_witness_10315312953493 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 14366731133 prime_witness_14366731133 (by decide) (by decide) hp0 (by decide)
      exact impossible hp1 (by decide) (by decide)
    · intro hd
      have hp0 := root 23753 1123227247595518873 prime_witness_1123227247595518873 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 18485320237 prime_witness_18485320237 (by decide) (by decide) hp0 (by decide)
      have hp2 := next 293483 prime_witness_293483 (by decide) (by decide) hp1 (by decide)
      exact impossible hp2 (by decide) (by decide)
    · exact forbidResidue 23761 1235573 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 23801 190409 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 23819 112616233 prime_witness_112616233 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 521 (by norm_num) (by decide) (by decide) hp0 (by decide)
      exact impossible hp1 (by decide) (by decide)
    · exact forbidResidue 23827 953081 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 23833 285997 prime_witness_285997 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 4931 (by norm_num) (by decide) (by decide) hp0 (by decide)
      exact impossible hp1 (by decide) (by decide)
    · exact forbidResidue 23857 95429 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 23873 477461 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 23899 95597 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 23929 95717 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 23971 8701350172597 prime_witness_8701350172597 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 4350675086299 prime_witness_4350675086299 (by decide) (by decide) hp0 (by decide)
      exact impossible hp1 (by decide) (by decide)
    · exact forbidResidue 23977 383633 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 23993 2207357 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 24001 384017 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 24019 1400884157 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 24043 577033 prime_witness_577033 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 227 (by norm_num) (by decide) (by decide) hp0 (by decide)
      exact impossible hp1 (by decide) (by decide)
    · exact forbidResidue 24049 2780801897023169 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 24083 1200200389 prime_witness_1200200389 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      exact impossible hp0 (by decide) (by decide)
    · exact forbidResidue 24091 48663821 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 24097 22746507733 prime_witness_22746507733 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 366879157 prime_witness_366879157 (by decide) (by decide) hp0 (by decide)
      have hp2 := next 183439579 prime_witness_183439579 (by decide) (by decide) hp1 (by decide)
      exact impossible hp2 (by decide) (by decide)
    · exact forbidResidue 24107 35196221 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 24113 15239417 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 24121 8394109 prime_witness_8394109 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      exact impossible hp0 (by decide) (by decide)
    · exact forbidResidue 24137 91041964109 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 24169 70418315021 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 24179 85580931017902084997 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 24203 43591442429 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 24251 8682537029 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 24281 24929982569 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 24329 28202603052157229 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 24337 15283637 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 24371 779873 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 24379 118774489 prime_witness_118774489 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      exact impossible hp0 (by decide) (by decide)
    · exact forbidResidue 24419 195353 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 24443 488861 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 24473 8125037 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 24481 293773 prime_witness_293773 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 11299 (by norm_num) (by decide) (by decide) hp0 (by decide)
      exact impossible hp1 (by decide) (by decide)
    · intro hd
      have hp0 := root 24499 294281989 prime_witness_294281989 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      exact impossible hp0 (by decide) (by decide)
    · exact forbidResidue 24547 3632957 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 24571 4815917 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
  · simp only [excludedCompositeIndices, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact forbidResidue 59939057 276616830005177 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 60162451 962599217 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 60261683 34469682677 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 60417523 811032745247401 prime_witness_811032745247401 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 3789872641343 prime_witness_3789872641343 (by decide) (by decide) hp0 (by decide)
      exact impossible hp1 (by decide) (by decide)
    · intro hd
      have hp0 := root 60463001 374270813230081 prime_witness_374270813230081 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 47808251 prime_witness_47808251 (by decide) (by decide) hp0 (by decide)
      exact impossible hp1 (by decide) (by decide)
    · intro hd
      have hp0 := root 60474299 2902766353 prime_witness_2902766353 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 85375481 prime_witness_85375481 (by decide) (by decide) hp0 (by decide)
      exact impossible hp1 (by decide) (by decide)
    · exact forbidResidue 61105489 363211026617 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 61900129 232001683493 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 62116259 43729846337 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 62180113 16653824025017 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 62561963 6370059072661 prime_witness_6370059072661 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 3185029536331 prime_witness_3185029536331 (by decide) (by decide) hp0 (by decide)
      have hp2 := next 3447733 prime_witness_3447733 (by decide) (by decide) hp1 (by decide)
      have hp3 := next 37 (by norm_num) (by decide) (by decide) hp2 (by decide)
      have hp4 := next 19 (by norm_num) (by decide) (by decide) hp3 (by decide)
      exact impossible hp4 (by decide) (by decide)
    · exact forbidResidue 62572417 13015062737 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 62590603 715635417735977 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 62773043 14061161633 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 63128801 2272636837 prime_witness_2272636837 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 224969 prime_witness_224969 (by decide) (by decide) hp0 (by decide)
      exact impossible hp1 (by decide) (by decide)
    · exact forbidResidue 63256289 174117995975621 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 63429827 57959892438829 prime_witness_57959892438829 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      exact impossible hp0 (by decide) (by decide)
    · intro hd
      have hp0 := root 63978371 102877220569 prime_witness_102877220569 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      exact impossible hp0 (by decide) (by decide)
    · exact forbidResidue 64113977 59594967445133 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 64861843 259447373 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 64989689 519917513 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)

end OMA.Erdos1052H2AdditionalIndexExclusions24576
