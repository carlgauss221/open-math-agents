import Erdos1052H2IndexRefinement6144
import Erdos1052PrimeIndexCertificates
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052H2AdditionalIndexExclusions18432

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)
open private squarePower squarePower_modEq prime_of_lucas_list from Erdos1052PrimeIndexCertificates
open private impossible_factor_residue pow_add_one_dvd_of_dvd_half from Erdos1052H2IndexRefinement6144

/-- The excluded prime indices in the interval from 16384 to 18432. -/
def excludedPrimeIndices : List ℕ :=
  [16411, 16417, 16427, 16433, 16451, 16481, 16529, 16547, 16553, 16561, 16603, 16619,
   16633, 16649, 16651, 16657, 16673, 16691, 16699, 16729, 16747, 16763, 16811, 16843,
   16883, 16889, 16921, 16931, 16937, 16963, 16979, 16987, 16993, 17027, 17033, 17041,
   17099, 17107, 17123, 17137, 17203, 17209, 17257, 17291, 17299, 17321, 17377, 17387,
   17393, 17401, 17417, 17419, 17443, 17449, 17467, 17483, 17491, 17497, 17539, 17569,
   17579, 17609, 17627, 17657, 17659, 17681, 17683, 17707, 17713, 17729, 17737, 17747,
   17761, 17851, 17881, 17891, 17921, 17923, 17929, 17939, 17971, 17977, 17987, 18041,
   18043, 18049, 18059, 18089, 18097, 18121, 18131, 18169, 18211, 18217, 18233, 18251,
   18257, 18289, 18307, 18313, 18329, 18353, 18371, 18379, 18401, 18427]

/-- Additional two-prime products ruled out by the geometric factor. -/
def excludedCompositeIndices : List ℕ :=
  [44966899, 46425163, 46468273, 46503251, 46670249, 47159179, 47211833, 47366339,
   47401993, 48001643, 48579211, 48652187, 48814019]

private theorem geometric_dvd {p d : ℕ} (hd : d < 2 ^ 26)
    (h : (squarePower p 4 26 d + 1) % p = 0) : p ∣ 4 ^ d + 1 := by
  have hmod := (squarePower_modEq p 4 26 d hd).symm.add_right 1
  exact Nat.modEq_zero_iff_dvd.mp (hmod.trans (by simpa [Nat.ModEq] using h))

section Arithmetic

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

private theorem prime_witness_75323 : (75323 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 17) (by decide)
    [2, 13, 2897] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_78797 : (78797 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 17) (by decide)
    [2, 2, 19699] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_87539 : (87539 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 17) (by decide)
    [2, 11, 23, 173] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_126601 : (126601 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 11) (fuel := 17) (by decide)
    [2, 2, 2, 3, 5, 5, 211] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_169283 : (169283 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 18) (by decide)
    [2, 53, 1597] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_203173 : (203173 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 18) (by decide)
    [2, 2, 3, 16931] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_205477 : (205477 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 18) (by decide)
    [2, 2, 3, 17123] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_217069 : (217069 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 18) (by decide)
    [2, 2, 3, 18089] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_226549 : (226549 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 18) (fuel := 18) (by decide)
    [2, 2, 3, 3, 7, 29, 31] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_561931 : (561931 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 20) (by decide)
    [2, 3, 5, 18731] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_646957 : (646957 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 20) (by decide)
    [2, 2, 3, 3, 17971] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_661961 : (661961 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 20) (by decide)
    [2, 2, 2, 5, 13, 19, 67] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_810079 : (810079 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 3) (fuel := 20) (by decide)
    [2, 3, 37, 41, 89] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_846407 : (846407 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 20) (by decide)
    [2, 11, 79, 487] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_906197 : (906197 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 20) (by decide)
    [2, 2, 226549] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  all_goals first | exact prime_witness_226549 | norm_num

private theorem prime_witness_908363 : (908363 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 20) (by decide)
    [2, 7, 7, 13, 23, 31] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_1028221 : (1028221 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 7) (fuel := 20) (by decide)
    [2, 2, 3, 5, 17137] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_1205447 : (1205447 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 21) (by decide)
    [2, 11, 157, 349] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_1320973 : (1320973 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 21) (by decide)
    [2, 2, 3, 31, 53, 67] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_1379869 : (1379869 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 21) (by decide)
    [2, 2, 3, 7, 16427] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_1609249 : (1609249 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 7) (fuel := 21) (by decide)
    [2, 2, 2, 2, 2, 3, 16763] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_1716577 : (1716577 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 21) (by decide)
    [2, 2, 2, 2, 2, 3, 17881] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_1927909 : (1927909 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 10) (fuel := 21) (by decide)
    [2, 2, 3, 3, 3, 17851] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_2542609 : (2542609 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 19) (fuel := 22) (by decide)
    [2, 2, 2, 2, 3, 3, 17657] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_3197783 : (3197783 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 22) (by decide)
    [2, 7, 23, 9931] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_3624787 : (3624787 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 22) (by decide)
    [2, 3, 3, 11, 18307] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_3942349 : (3942349 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 22) (by decide)
    [2, 2, 3, 19, 17291] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_5748859 : (5748859 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 3) (fuel := 23) (by decide)
    [2, 3, 3, 277, 1153] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_6094189 : (6094189 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 23) (by decide)
    [2, 2, 3, 3, 169283] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | exact prime_witness_169283 | norm_num

private theorem prime_witness_6480631 : (6480631 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 11) (fuel := 23) (by decide)
    [2, 3, 3, 5, 13, 29, 191] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_6584671 : (6584671 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 3) (fuel := 23) (by decide)
    [2, 3, 3, 5, 23, 3181] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_7249573 : (7249573 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 23) (by decide)
    [2, 2, 3, 3, 11, 18307] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_7928497 : (7928497 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 23) (by decide)
    [2, 2, 2, 2, 3, 3, 3, 18353] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_7986229 : (7986229 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 23) (by decide)
    [2, 2, 3, 37, 17987] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_8352481 : (8352481 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 13) (fuel := 23) (by decide)
    [2, 2, 2, 2, 2, 3, 5, 17401] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_18493621 : (18493621 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 7) (fuel := 25) (by decide)
    [2, 2, 3, 5, 17, 18131] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_19091521 : (19091521 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 13) (fuel := 25) (by decide)
    [2, 2, 2, 2, 2, 2, 3, 3, 5, 7, 947] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_56951449 : (56951449 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 19) (fuel := 26) (by decide)
    [2, 2, 2, 3, 137, 17321] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_144108709 : (144108709 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 10) (fuel := 28) (by decide)
    [2, 2, 3, 23, 31, 16843] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_157546717 : (157546717 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 28) (by decide)
    [2, 2, 3, 727, 18059] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_168296917 : (168296917 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 28) (by decide)
    [2, 2, 3, 823, 17041] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_218779633 : (218779633 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 13) (fuel := 28) (by decide)
    [2, 2, 2, 2, 3, 3, 251, 6053] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_246263977 : (246263977 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 13) (fuel := 28) (by decide)
    [2, 2, 2, 3, 3, 3, 3, 3, 7, 18097] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_248286901 : (248286901 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 10) (fuel := 28) (by decide)
    [2, 2, 3, 5, 5, 47, 17609] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_356429257 : (356429257 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 29) (by decide)
    [2, 2, 2, 3, 29, 29, 17659] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_366448609 : (366448609 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 13) (fuel := 29) (by decide)
    [2, 2, 2, 2, 2, 3, 3, 71, 17921] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_460480753 : (460480753 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 10) (fuel := 29) (by decide)
    [2, 2, 2, 2, 3, 3, 3197783] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact prime_witness_3197783 | norm_num

private theorem prime_witness_740065961 : (740065961 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 3) (fuel := 30) (by decide)
    [2, 2, 2, 5, 19, 197, 4943] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_875118533 : (875118533 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 30) (by decide)
    [2, 2, 218779633] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  all_goals first | exact prime_witness_218779633 | norm_num

private theorem prime_witness_1131820297 : (1131820297 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 31) (by decide)
    [2, 2, 2, 3, 3761, 12539] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_1427972353 : (1427972353 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 31) (by decide)
    [2, 2, 2, 2, 2, 2, 2, 2, 3, 107, 17377] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_1976526169 : (1976526169 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 13) (fuel := 31) (by decide)
    [2, 2, 2, 3, 4651, 17707] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_5153950729 : (5153950729 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 13) (fuel := 33) (by decide)
    [2, 2, 2, 3, 3, 3, 1433, 16651] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_6801726653 : (6801726653 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 33) (by decide)
    [2, 2, 7, 7, 41, 846407] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact prime_witness_846407 | norm_num

private theorem prime_witness_7371852661 : (7371852661 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 33) (by decide)
    [2, 2, 3, 3, 3, 5, 761, 17939] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_10651776193 : (10651776193 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 34) (by decide)
    [2, 2, 2, 2, 2, 2, 3, 3, 23, 47, 17107] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_13603453307 : (13603453307 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 34) (by decide)
    [2, 6801726653] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  all_goals first | exact prime_witness_6801726653 | norm_num

private theorem prime_witness_16354570381 : (16354570381 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 34) (by decide)
    [2, 2, 3, 5, 15359, 17747] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_25250964173 : (25250964173 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 35) (by decide)
    [2, 2, 7, 83, 503, 21601] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_45884089583 : (45884089583 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 36) (by decide)
    [2, 31, 740065961] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  all_goals first | exact prime_witness_740065961 | norm_num

private theorem prime_witness_88156859143 : (88156859143 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 3) (fuel := 37) (by decide)
    [2, 3, 11, 2377, 561931] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | exact prime_witness_561931 | norm_num

private theorem prime_witness_131609919503 : (131609919503 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 37) (by decide)
    [2, 431, 2027, 75323] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | exact prime_witness_75323 | norm_num

private theorem prime_witness_263219839007 : (263219839007 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 38) (by decide)
    [2, 131609919503] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  all_goals first | exact prime_witness_131609919503 | norm_num

private theorem prime_witness_303011570077 : (303011570077 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 11) (fuel := 39) (by decide)
    [2, 2, 3, 25250964173] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | exact prime_witness_25250964173 | norm_num

private theorem prime_witness_1818069420463 : (1818069420463 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 3) (fuel := 41) (by decide)
    [2, 3, 303011570077] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  all_goals first | exact prime_witness_303011570077 | norm_num

private theorem prime_witness_2563575746059 : (2563575746059 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 3) (fuel := 42) (by decide)
    [2, 3, 3, 3, 23, 43, 3761, 12763] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_2586325058089 : (2586325058089 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 13) (fuel := 42) (by decide)
    [2, 2, 2, 3, 17683, 6094189] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact prime_witness_6094189 | norm_num

private theorem prime_witness_4692319993969 : (4692319993969 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 7) (fuel := 43) (by decide)
    [2, 2, 2, 2, 3, 251, 17483, 22277] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_5127151492117 : (5127151492117 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 43) (by decide)
    [2, 2, 3, 3, 3, 23, 43, 3761, 12763] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_7740555848929 : (7740555848929 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 11) (fuel := 43) (by decide)
    [2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 7, 2659, 17827] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_12831429853621 : (12831429853621 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 10) (fuel := 44) (by decide)
    [2, 2, 3, 3, 5, 7, 7, 16619, 87539] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact prime_witness_87539 | norm_num

private theorem prime_witness_127924841757403 : (127924841757403 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 47) (by decide)
    [2, 3, 3, 3, 3, 3, 263219839007] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact prime_witness_263219839007 | norm_num

private theorem prime_witness_483826206215593 : (483826206215593 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 49) (by decide)
    [2, 2, 2, 3, 3, 3, 109, 457, 4561, 9859] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_19434355911792637 : (19434355911792637 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 55) (by decide)
    [2, 2, 3, 18371, 88156859143] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | exact prime_witness_88156859143 | norm_num

private theorem prime_witness_1790180235553097581 : (1790180235553097581 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 61) (by decide)
    [2, 2, 3, 5, 16411, 1818069420463] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact prime_witness_1818069420463 | norm_num

private theorem prime_witness_18719782518674840737 : (18719782518674840737 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 11) (fuel := 65) (by decide)
    [2, 2, 2, 2, 2, 3, 7, 19, 4217, 18211, 19091521] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact prime_witness_19091521 | norm_num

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
      | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · intro hd
      have hp0 := root 16411 1790180235553097581 prime_witness_1790180235553097581 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 127924841757403 prime_witness_127924841757403 (by decide) (by decide) hp0 (by decide)
      have hp2 := next 45884089583 prime_witness_45884089583 (by decide) (by decide) hp1 (by decide)
      exact impossible hp2 (by decide) (by decide)
    · exact forbidResidue 16417 200988077561 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 16427 1379869 prime_witness_1379869 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      exact impossible hp0 (by decide) (by decide)
    · exact forbidResidue 16433 723053 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 16451 20184554434865081 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 16481 131849 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 16529 1123973 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 16547 357150449 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 16553 6888431633 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 16561 4570703513 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 16603 66413 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 16619 12831429853621 prime_witness_12831429853621 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 6584671 prime_witness_6584671 (by decide) (by decide) hp0 (by decide)
      have hp2 := next 593 (by norm_num) (by decide) (by decide) hp1 (by decide)
      exact impossible hp2 (by decide) (by decide)
    · exact forbidResidue 16633 66533 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 16649 21903211692377 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 16651 5153950729 prime_witness_5153950729 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      exact impossible hp0 (by decide) (by decide)
    · exact forbidResidue 16657 66629 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 16673 16739693 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 16691 333821 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 16699 66797 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 16729 1472153 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 16747 151934277017 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 16763 1609249 prime_witness_1609249 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      exact impossible hp0 (by decide) (by decide)
    · exact forbidResidue 16811 134489 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 16843 144108709 prime_witness_144108709 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      exact impossible hp0 (by decide) (by decide)
    · exact forbidResidue 16883 337661 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 16889 337781 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 16921 190124357 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 16931 203173 prime_witness_203173 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 113 (by norm_num) (by decide) (by decide) hp0 (by decide)
      exact impossible hp1 (by decide) (by decide)
    · exact forbidResidue 16937 58669769 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 16963 67853 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 16979 3741356609 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 16987 79073193989 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 16993 1087553 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 17027 136217 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 17033 211890521 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 17041 168296917 prime_witness_168296917 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 1151 (by norm_num) (by decide) (by decide) hp0 (by decide)
      exact impossible hp1 (by decide) (by decide)
    · exact forbidResidue 17099 5882057 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 17107 10651776193 prime_witness_10651776193 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 35527 (by norm_num) (by decide) (by decide) hp0 (by decide)
      have hp2 := next 4441 (by norm_num) (by decide) (by decide) hp1 (by decide)
      have hp3 := next 2221 (by norm_num) (by decide) (by decide) hp2 (by decide)
      have hp4 := next 101 (by norm_num) (by decide) (by decide) hp3 (by decide)
      exact impossible hp4 (by decide) (by decide)
    · intro hd
      have hp0 := root 17123 205477 prime_witness_205477 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 1129 (by norm_num) (by decide) (by decide) hp0 (by decide)
      exact impossible hp1 (by decide) (by decide)
    · intro hd
      have hp0 := root 17137 1028221 prime_witness_1028221 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 557 (by norm_num) (by decide) (by decide) hp0 (by decide)
      exact impossible hp1 (by decide) (by decide)
    · exact forbidResidue 17203 68813 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 17209 2959949 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 17257 69029 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 17291 3942349 prime_witness_3942349 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      exact impossible hp0 (by decide) (by decide)
    · exact forbidResidue 17299 69197 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 17321 56951449 prime_witness_56951449 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      exact impossible hp0 (by decide) (by decide)
    · intro hd
      have hp0 := root 17377 1427972353 prime_witness_1427972353 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 1223 (by norm_num) (by decide) (by decide) hp0 (by decide)
      exact impossible hp1 (by decide) (by decide)
    · exact forbidResidue 17387 47918573 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 17393 32907557 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 17401 8352481 prime_witness_8352481 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 78797 prime_witness_78797 (by decide) (by decide) hp0 (by decide)
      exact impossible hp1 (by decide) (by decide)
    · exact forbidResidue 17417 985023488648507155517 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 17419 69677 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 17443 1325669 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 17449 79637237 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 17467 4890761 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 17483 4692319993969 prime_witness_4692319993969 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      exact impossible hp0 (by decide) (by decide)
    · exact forbidResidue 17491 6786509 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 17497 15817289 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 17539 70157 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 17569 2178557 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 17579 63003137 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 17609 248286901 prime_witness_248286901 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 3491 (by norm_num) (by decide) (by decide) hp0 (by decide)
      exact impossible hp1 (by decide) (by decide)
    · exact forbidResidue 17627 128959133 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 17657 2542609 prime_witness_2542609 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      exact impossible hp0 (by decide) (by decide)
    · intro hd
      have hp0 := root 17659 356429257 prime_witness_356429257 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 5748859 prime_witness_5748859 (by decide) (by decide) hp0 (by decide)
      exact impossible hp1 (by decide) (by decide)
    · exact forbidResidue 17681 4138556309 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 17683 2586325058089 prime_witness_2586325058089 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      exact impossible hp0 (by decide) (by decide)
    · intro hd
      have hp0 := root 17707 1976526169 prime_witness_1976526169 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      exact impossible hp0 (by decide) (by decide)
    · exact forbidResidue 17713 70853 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 17729 141833 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 17737 70949 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 17747 16354570381 prime_witness_16354570381 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 126601 prime_witness_126601 (by decide) (by decide) hp0 (by decide)
      have hp2 := next 9043 (by norm_num) (by decide) (by decide) hp1 (by decide)
      have hp3 := next 19 (by norm_num) (by decide) (by decide) hp2 (by decide)
      exact impossible hp3 (by decide) (by decide)
    · exact forbidResidue 17761 379035537775302856411121 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 17851 1927909 prime_witness_1927909 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      exact impossible hp0 (by decide) (by decide)
    · intro hd
      have hp0 := root 17881 1716577 prime_witness_1716577 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 23197 (by norm_num) (by decide) (by decide) hp0 (by decide)
      have hp2 := next 1657 (by norm_num) (by decide) (by decide) hp1 (by decide)
      have hp3 := next 829 (by norm_num) (by decide) (by decide) hp2 (by decide)
      exact impossible hp3 (by decide) (by decide)
    · exact forbidResidue 17891 6426948149 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 17921 366448609 prime_witness_366448609 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      exact impossible hp0 (by decide) (by decide)
    · exact forbidResidue 17923 71693 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 17929 2223197 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 17939 7371852661 prime_witness_7371852661 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 40037 (by norm_num) (by decide) (by decide) hp0 (by decide)
      exact impossible hp1 (by decide) (by decide)
    · intro hd
      have hp0 := root 17971 646957 prime_witness_646957 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 167 (by norm_num) (by decide) (by decide) hp0 (by decide)
      exact impossible hp1 (by decide) (by decide)
    · exact forbidResidue 17977 71909 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 17987 7986229 prime_witness_7986229 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      exact impossible hp0 (by decide) (by decide)
    · exact forbidResidue 18041 360821 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 18043 72173 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 18049 726075173 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 18059 157546717 prime_witness_157546717 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 661961 prime_witness_661961 (by decide) (by decide) hp0 (by decide)
      exact impossible hp1 (by decide) (by decide)
    · intro hd
      have hp0 := root 18089 217069 prime_witness_217069 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      exact impossible hp0 (by decide) (by decide)
    · intro hd
      have hp0 := root 18097 246263977 prime_witness_246263977 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 6480631 prime_witness_6480631 (by decide) (by decide) hp0 (by decide)
      have hp2 := next 810079 prime_witness_810079 (by decide) (by decide) hp1 (by decide)
      exact impossible hp2 (by decide) (by decide)
    · exact forbidResidue 18121 289937 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 18131 18493621 prime_witness_18493621 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 1320973 prime_witness_1320973 (by decide) (by decide) hp0 (by decide)
      have hp2 := next 17851 (by norm_num) (by decide) (by decide) hp1 (by decide)
      have hp3 := next 4463 (by norm_num) (by decide) (by decide) hp2 (by decide)
      exact impossible hp3 (by decide) (by decide)
    · exact forbidResidue 18169 11587170737 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 18211 18719782518674840737 prime_witness_18719782518674840737 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 875118533 prime_witness_875118533 (by decide) (by decide) hp0 (by decide)
      exact impossible hp1 (by decide) (by decide)
    · exact forbidResidue 18217 72869 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 18233 113700989 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 18251 584033 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 18257 146057 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 18289 512093 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 18307 7249573 prime_witness_7249573 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 3624787 prime_witness_3624787 (by decide) (by decide) hp0 (by decide)
      have hp2 := next 906197 prime_witness_906197 (by decide) (by decide) hp1 (by decide)
      exact impossible hp2 (by decide) (by decide)
    · exact forbidResidue 18313 23077969349 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 18329 7844813 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 18353 7928497 prime_witness_7928497 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 3119 (by norm_num) (by decide) (by decide) hp0 (by decide)
      exact impossible hp1 (by decide) (by decide)
    · intro hd
      have hp0 := root 18371 19434355911792637 prime_witness_19434355911792637 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 13603453307 prime_witness_13603453307 (by decide) (by decide) hp0 (by decide)
      exact impossible hp1 (by decide) (by decide)
    · exact forbidResidue 18379 73517 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 18401 147209 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 18427 73709 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
  · simp only [excludedCompositeIndices, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      | rfl
    · intro hd
      have hp0 := root 44966899 483826206215593 prime_witness_483826206215593 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 460480753 prime_witness_460480753 (by decide) (by decide) hp0 (by decide)
      have hp2 := next 1205447 prime_witness_1205447 (by decide) (by decide) hp1 (by decide)
      exact impossible hp2 (by decide) (by decide)
    · exact forbidResidue 46425163 39739939529 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 46468273 11477663431001 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 46503251 50693193915101 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 46670249 373361993 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 47159179 1131820297 prime_witness_1131820297 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 908363 prime_witness_908363 (by decide) (by decide) hp0 (by decide)
      exact impossible hp1 (by decide) (by decide)
    · exact forbidResidue 47211833 23153815987193 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 47366339 9473267801 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 47401993 7740555848929 prime_witness_7740555848929 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      exact impossible hp0 (by decide) (by decide)
    · intro hd
      have hp0 := root 48001643 5127151492117 prime_witness_5127151492117 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 2563575746059 prime_witness_2563575746059 (by decide) (by decide) hp0 (by decide)
      exact impossible hp1 (by decide) (by decide)
    · exact forbidResidue 48579211 197607599753141 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 48652187 156854650889 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 48814019 10934340257 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)

end OMA.Erdos1052H2AdditionalIndexExclusions18432
