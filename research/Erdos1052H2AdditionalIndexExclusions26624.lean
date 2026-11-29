import Erdos1052H2IndexRefinement6144
import Erdos1052PrimeIndexCertificates
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052H2AdditionalIndexExclusions26624

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)
open private squarePower squarePower_modEq prime_of_lucas_list from Erdos1052PrimeIndexCertificates
open private impossible_factor_residue pow_add_one_dvd_of_dvd_half from Erdos1052H2IndexRefinement6144

/-- The excluded prime indices in the interval from 24576 to 26624. -/
def excludedPrimeIndices : List ℕ :=
  [24593, 24611, 24659, 24683, 24691, 24697, 24763, 24793, 24809, 24841, 24851, 24859,
   24907, 24923, 24953, 24971, 24977, 24979, 25033, 25057, 25073, 25121, 25147, 25153,
   25163, 25169, 25171, 25219, 25243, 25307, 25321, 25339, 25409, 25411, 25457, 25523,
   25537, 25561, 25577, 25579, 25601, 25609, 25633, 25643, 25657, 25667, 25673, 25747,
   25763, 25771, 25793, 25801, 25819, 25849, 25867, 25873, 25889, 25913, 25931, 25939,
   25969, 26003, 26017, 26083, 26099, 26107, 26113, 26153, 26161, 26171, 26177, 26209,
   26227, 26249, 26251, 26297, 26321, 26339, 26347, 26371, 26387, 26393, 26417, 26449,
   26459, 26489, 26497, 26513, 26539, 26561]

/-- Additional two-prime products ruled out by the geometric factor. -/
def excludedCompositeIndices : List ℕ :=
  [65489353, 65698163, 65776129, 66130073, 66179851, 66308611, 66421843, 66450851,
   66682729, 66712201, 66745097, 66850577, 66904787, 67047347, 67671299, 67937449,
   68207123, 68583467, 68711219, 68785729, 68803001, 69087217, 69190937, 69214969,
   69304793, 69374659, 69459827, 69527537, 69621371, 69791419, 69835019, 69843083,
   69843953, 70066649, 70577657]

private theorem geometric_dvd {p d : ℕ} (hd : d < 2 ^ 27)
    (h : (squarePower p 4 27 d + 1) % p = 0) : p ∣ 4 ^ d + 1 := by
  have hmod := (squarePower_modEq p 4 27 d hd).symm.add_right 1
  exact Nat.modEq_zero_iff_dvd.mp (hmod.trans (by simpa [Nat.ModEq] using h))

section Arithmetic

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

private theorem prime_witness_53527 : (53527 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 3) (fuel := 16) (by decide)
    [2, 3, 11, 811] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_65147 : (65147 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 16) (by decide)
    [2, 32573] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_83257 : (83257 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 17) (by decide)
    [2, 2, 2, 3, 3469] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_92333 : (92333 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 17) (by decide)
    [2, 2, 41, 563] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_107053 : (107053 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 17) (by decide)
    [2, 2, 3, 11, 811] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_128351 : (128351 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 11) (fuel := 17) (by decide)
    [2, 5, 5, 17, 151] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_158359 : (158359 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 11) (fuel := 18) (by decide)
    [2, 3, 26393] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_298213 : (298213 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 19) (by decide)
    [2, 2, 3, 24851] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_316717 : (316717 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 19) (by decide)
    [2, 2, 3, 26393] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_344987 : (344987 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 19) (by decide)
    [2, 181, 953] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_766891 : (766891 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 20) (by decide)
    [2, 3, 3, 5, 8521] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_918829 : (918829 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 20) (by decide)
    [2, 2, 3, 3, 25523] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_1270033 : (1270033 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 21) (by decide)
    [2, 2, 2, 2, 3, 26459] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_1498741 : (1498741 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 21) (by decide)
    [2, 2, 3, 5, 24979] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_1998169 : (1998169 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 17) (fuel := 21) (by decide)
    [2, 2, 2, 3, 83257] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | exact prime_witness_83257 | norm_num

private theorem prime_witness_2123773 : (2123773 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 22) (by decide)
    [2, 2, 3, 7, 131, 193] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_2225749 : (2225749 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 14) (fuel := 22) (by decide)
    [2, 2, 3, 7, 26497] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_3139321 : (3139321 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 19) (fuel := 22) (by decide)
    [2, 2, 2, 3, 5, 26161] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_3321517 : (3321517 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 22) (by decide)
    [2, 2, 3, 11, 25163] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_4801711 : (4801711 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 23) (by decide)
    [2, 3, 5, 23, 6959] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_6615503 : (6615503 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 23) (by decide)
    [2, 263, 12577] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_6643033 : (6643033 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 23) (by decide)
    [2, 2, 2, 3, 11, 25163] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_7485901 : (7485901 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 13) (fuel := 23) (by decide)
    [2, 2, 3, 5, 5, 24953] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_8495093 : (8495093 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 24) (by decide)
    [2, 2, 2123773] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  all_goals first | exact prime_witness_2123773 | norm_num

private theorem prime_witness_8888767 : (8888767 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 3) (fuel := 24) (by decide)
    [2, 3, 151, 9811] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_9361081 : (9361081 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 17) (fuel := 24) (by decide)
    [2, 2, 2, 3, 3, 5, 26003] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_13514993 : (13514993 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 3) (fuel := 24) (by decide)
    [2, 2, 2, 2, 71, 11897] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_15869401 : (15869401 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 13) (fuel := 24) (by decide)
    [2, 2, 2, 3, 5, 5, 26449] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_22591771 : (22591771 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 25) (by decide)
    [2, 3, 5, 43, 83, 211] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_35498653 : (35498653 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 26) (by decide)
    [2, 2, 3, 7, 17, 24859] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_45185797 : (45185797 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 26) (by decide)
    [2, 2, 3, 3, 3, 17, 24611] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_72431329 : (72431329 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 7) (fuel := 27) (by decide)
    [2, 2, 2, 2, 2, 3, 29, 26017] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_94431661 : (94431661 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 27) (by decide)
    [2, 2, 3, 5, 61, 25801] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_158307211 : (158307211 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 28) (by decide)
    [2, 3, 3, 3, 3, 3, 5, 65147] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact prime_witness_65147 | norm_num

private theorem prime_witness_188863321 : (188863321 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 19) (fuel := 28) (by decide)
    [2, 2, 2, 3, 5, 61, 25801] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_377726641 : (377726641 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 7) (fuel := 29) (by decide)
    [2, 2, 2, 2, 3, 5, 61, 25801] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_584095429 : (584095429 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 13) (fuel := 30) (by decide)
    [2, 2, 3, 3, 3, 7, 31, 24923] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_638338271 : (638338271 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 7) (fuel := 30) (by decide)
    [2, 5, 17, 199, 18869] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_645627067 : (645627067 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 3) (fuel := 30) (by decide)
    [2, 3, 7, 23, 647, 1033] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_1667035849 : (1667035849 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 7) (fuel := 31) (by decide)
    [2, 2, 2, 3, 5323, 13049] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_1890543469 : (1890543469 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 31) (by decide)
    [2, 2, 3, 11, 569, 25171] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_3027297313 : (3027297313 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 11) (fuel := 32) (by decide)
    [2, 2, 2, 2, 2, 3, 3, 13, 31, 26083] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_5528087809 : (5528087809 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 17) (fuel := 33) (by decide)
    [2, 2, 2, 2, 2, 2, 2, 2, 3, 271, 26561] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_11848337513 : (11848337513 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 3) (fuel := 34) (by decide)
    [2, 2, 2, 11, 1049, 128351] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact prime_witness_128351 | norm_num

private theorem prime_witness_15217882117 : (15217882117 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 34) (by decide)
    [2, 2, 3, 19, 5323, 12539] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_16786303741 : (16786303741 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 34) (by decide)
    [2, 2, 3, 3, 5, 29, 127, 25321] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_20071436101 : (20071436101 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 35) (by decide)
    [2, 2, 3, 5, 5, 5323, 12569] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_43200374209 : (43200374209 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 19) (fuel := 36) (by decide)
    [2, 2, 2, 2, 2, 2, 3, 8527, 26387] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_43216617709 : (43216617709 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 36) (by decide)
    [2, 2, 3, 3, 11, 4219, 25867] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_58896970141 : (58896970141 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 36) (by decide)
    [2, 2, 3, 5, 43, 907, 25169] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_283195974697 : (283195974697 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 39) (by decide)
    [2, 2, 2, 3, 173, 5227, 13049] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_566391949393 : (566391949393 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 40) (by decide)
    [2, 2, 2, 2, 3, 173, 5227, 13049] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_1317299290009 : (1317299290009 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 7) (fuel := 41) (by decide)
    [2, 2, 2, 3, 13, 61, 5323, 13003] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_5716385853229 : (5716385853229 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 43) (by decide)
    [2, 2, 3, 3, 3, 26489, 1998169] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact prime_witness_1998169 | norm_num

private theorem prime_witness_25864548747601 : (25864548747601 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 13) (fuel := 45) (by decide)
    [2, 2, 2, 2, 3, 5, 5, 311, 5227, 13259] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_130393905132949 : (130393905132949 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 47) (by decide)
    [2, 2, 3, 47, 3371, 5227, 13121] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_292961249275549 : (292961249275549 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 49) (by decide)
    [2, 2, 3, 7, 23, 2293, 2657, 24889] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_143359125615268681 : (143359125615268681 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 11) (fuel := 57) (by decide)
    [2, 2, 2, 3, 5, 13, 19, 6947, 24907, 27953] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_976141329671042784709 : (976141329671042784709 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 7) (fuel := 70) (by decide)
    [2, 2, 3, 26539, 4801711, 638338271] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact prime_witness_4801711 | exact prime_witness_638338271 | norm_num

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
    · exact forbidResidue 24593 1082093 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 24611 45185797 prime_witness_45185797 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 7703 (by norm_num) (by decide) (by decide) hp0 (by decide)
      exact impossible hp1 (by decide) (by decide)
    · exact forbidResidue 24659 45144513569 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 24683 1974641 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 24691 1876517 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 24697 231270445258819013 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 24763 99053 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 24793 99173 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 24809 612792521309 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 24841 3792127697 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 24851 298213 prime_witness_298213 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 179 (by norm_num) (by decide) (by decide) hp0 (by decide)
      exact impossible hp1 (by decide) (by decide)
    · intro hd
      have hp0 := root 24859 35498653 prime_witness_35498653 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 857 (by norm_num) (by decide) (by decide) hp0 (by decide)
      exact impossible hp1 (by decide) (by decide)
    · intro hd
      have hp0 := root 24907 143359125615268681 prime_witness_143359125615268681 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 11848337513 prime_witness_11848337513 (by decide) (by decide) hp0 (by decide)
      exact impossible hp1 (by decide) (by decide)
    · intro hd
      have hp0 := root 24923 584095429 prime_witness_584095429 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      exact impossible hp0 (by decide) (by decide)
    · intro hd
      have hp0 := root 24953 7485901 prime_witness_7485901 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 1493 (by norm_num) (by decide) (by decide) hp0 (by decide)
      exact impossible hp1 (by decide) (by decide)
    · exact forbidResidue 24971 13628972033 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 24977 417210912509 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 24979 1498741 prime_witness_1498741 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 107053 prime_witness_107053 (by decide) (by decide) hp0 (by decide)
      have hp2 := next 53527 prime_witness_53527 (by decide) (by decide) hp1 (by decide)
      have hp3 := next 6691 (by norm_num) (by decide) (by decide) hp2 (by decide)
      have hp4 := next 239 (by norm_num) (by decide) (by decide) hp3 (by decide)
      exact impossible hp4 (by decide) (by decide)
    · exact forbidResidue 25033 1602113 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 25057 10022801 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 25073 2005841 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 25121 1074199985357 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 25147 628373237 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 25153 100613 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 25163 6643033 prime_witness_6643033 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 3321517 prime_witness_3321517 (by decide) (by decide) hp0 (by decide)
      have hp2 := next 1129 (by norm_num) (by decide) (by decide) hp1 (by decide)
      exact impossible hp2 (by decide) (by decide)
    · intro hd
      have hp0 := root 25169 58896970141 prime_witness_58896970141 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 8888767 prime_witness_8888767 (by decide) (by decide) hp0 (by decide)
      have hp2 := next 19841 (by norm_num) (by decide) (by decide) hp1 (by decide)
      exact impossible hp2 (by decide) (by decide)
    · intro hd
      have hp0 := root 25171 1890543469 prime_witness_1890543469 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      exact impossible hp0 (by decide) (by decide)
    · exact forbidResidue 25219 162822438461 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 25243 2306332248461 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 25307 19599965028844125857 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 25321 16786303741 prime_witness_16786303741 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 645627067 prime_witness_645627067 (by decide) (by decide) hp0 (by decide)
      have hp2 := next 8495093 prime_witness_8495093 (by decide) (by decide) hp1 (by decide)
      exact impossible hp2 (by decide) (by decide)
    · exact forbidResidue 25339 7094921 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 25409 7825973 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 25411 2846033 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 25457 35334317 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 25523 918829 prime_witness_918829 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      exact impossible hp0 (by decide) (by decide)
    · exact forbidResidue 25537 102149 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 25561 21266753 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 25577 14936969 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 25579 102317 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 25601 512021 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 25609 102437 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 25633 102533 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 25643 2974589 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 25657 27056347065806516177 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 25667 5749409 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 25673 71987093 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 25747 31344614892455100113 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 25763 234546353 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 25771 2577101 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 25793 21392285520341 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 25801 377726641 prime_witness_377726641 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 188863321 prime_witness_188863321 (by decide) (by decide) hp0 (by decide)
      have hp2 := next 94431661 prime_witness_94431661 (by decide) (by decide) hp1 (by decide)
      have hp3 := next 4723 (by norm_num) (by decide) (by decide) hp2 (by decide)
      have hp4 := next 1181 (by norm_num) (by decide) (by decide) hp3 (by decide)
      exact impossible hp4 (by decide) (by decide)
    · exact forbidResidue 25819 722933 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 25849 51284417 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 25867 43216617709 prime_witness_43216617709 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      exact impossible hp0 (by decide) (by decide)
    · exact forbidResidue 25873 615722358193769 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 25889 207113 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 25913 283799177 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 25931 518621 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 25939 7885457 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 25969 279010937 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 26003 9361081 prime_witness_9361081 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 661 (by norm_num) (by decide) (by decide) hp0 (by decide)
      have hp2 := next 331 (by norm_num) (by decide) (by decide) hp1 (by decide)
      have hp3 := next 83 (by norm_num) (by decide) (by decide) hp2 (by decide)
      exact impossible hp3 (by decide) (by decide)
    · intro hd
      have hp0 := root 26017 72431329 prime_witness_72431329 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      exact impossible hp0 (by decide) (by decide)
    · intro hd
      have hp0 := root 26083 3027297313 prime_witness_3027297313 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 22591771 prime_witness_22591771 (by decide) (by decide) hp0 (by decide)
      have hp2 := next 17167 (by norm_num) (by decide) (by decide) hp1 (by decide)
      have hp3 := next 37 (by norm_num) (by decide) (by decide) hp2 (by decide)
      have hp4 := next 19 (by norm_num) (by decide) (by decide) hp3 (by decide)
      exact impossible hp4 (by decide) (by decide)
    · exact forbidResidue 26099 10230809 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 26107 337511297 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 26113 51607644161 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 26153 47912297 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 26161 3139321 prime_witness_3139321 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 92333 prime_witness_92333 (by decide) (by decide) hp0 (by decide)
      exact impossible hp1 (by decide) (by decide)
    · exact forbidResidue 26171 22507061 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 26177 46218081922805537 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 26209 104018279201 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 26227 9881809061 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 26249 59251657709 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 26251 1050041 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 26297 45423754793 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 26321 2421533 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 26339 210713 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 26347 105389 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 26371 7067429 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 26387 43200374209 prime_witness_43200374209 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      exact impossible hp0 (by decide) (by decide)
    · intro hd
      have hp0 := root 26393 316717 prime_witness_316717 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 158359 prime_witness_158359 (by decide) (by decide) hp0 (by decide)
      exact impossible hp1 (by decide) (by decide)
    · exact forbidResidue 26417 2113361 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 26449 15869401 prime_witness_15869401 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 344987 prime_witness_344987 (by decide) (by decide) hp0 (by decide)
      exact impossible hp1 (by decide) (by decide)
    · intro hd
      have hp0 := root 26459 1270033 prime_witness_1270033 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 229 (by norm_num) (by decide) (by decide) hp0 (by decide)
      exact impossible hp1 (by decide) (by decide)
    · intro hd
      have hp0 := root 26489 5716385853229 prime_witness_5716385853229 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      exact impossible hp0 (by decide) (by decide)
    · intro hd
      have hp0 := root 26497 2225749 prime_witness_2225749 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      exact impossible hp0 (by decide) (by decide)
    · exact forbidResidue 26513 530261 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 26539 976141329671042784709 prime_witness_976141329671042784709 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      exact impossible hp0 (by decide) (by decide)
    · intro hd
      have hp0 := root 26561 5528087809 prime_witness_5528087809 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      exact impossible hp0 (by decide) (by decide)
  · simp only [excludedCompositeIndices, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact forbidResidue 65489353 261957413 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 65698163 352142153681 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 65776129 16049375477 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 66130073 292961249275549 prime_witness_292961249275549 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      exact impossible hp0 (by decide) (by decide)
    · exact forbidResidue 66179851 14559567221 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 66308611 242159047373 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 66421843 1062749489 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 66450851 495275203920857 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 66682729 1827106774601 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 66712201 54704004821 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 66745097 15217882117 prime_witness_15217882117 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 13514993 prime_witness_13514993 (by decide) (by decide) hp0 (by decide)
      exact impossible hp1 (by decide) (by decide)
    · exact forbidResidue 66850577 534804617 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 66904787 20071436101 prime_witness_20071436101 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 6615503 prime_witness_6615503 (by decide) (by decide) hp0 (by decide)
      exact impossible hp1 (by decide) (by decide)
    · exact forbidResidue 67047347 1340946941 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 67671299 9473981861 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 67937449 52447710629 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 68207123 566391949393 prime_witness_566391949393 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 283195974697 prime_witness_283195974697 (by decide) (by decide) hp0 (by decide)
      have hp2 := next 766891 prime_witness_766891 (by decide) (by decide) hp1 (by decide)
      have hp3 := next 449 (by norm_num) (by decide) (by decide) hp2 (by decide)
      exact impossible hp3 (by decide) (by decide)
    · intro hd
      have hp0 := root 68583467 130393905132949 prime_witness_130393905132949 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      exact impossible hp0 (by decide) (by decide)
    · exact forbidResidue 68711219 549689753 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 68785729 923929911929 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 68803001 550424009 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 69087217 276348869 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 69190937 3044401229 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 69214969 1317299290009 prime_witness_1317299290009 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      exact impossible hp0 (by decide) (by decide)
    · intro hd
      have hp0 := root 69304793 25864548747601 prime_witness_25864548747601 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 158307211 prime_witness_158307211 (by decide) (by decide) hp0 (by decide)
      have hp2 := next 43159 (by norm_num) (by decide) (by decide) hp1 (by decide)
      exact impossible hp2 (by decide) (by decide)
    · exact forbidResidue 69374659 16927416797 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 69459827 1667035849 prime_witness_1667035849 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      exact impossible hp0 (by decide) (by decide)
    · exact forbidResidue 69527537 18077159621 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 69621371 556970969 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 69791419 3629153789 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 69835019 558680153 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 69843083 1133692923257 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 69843953 18997555217 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 70066649 63620517293 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 70577657 564621257 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)

end OMA.Erdos1052H2AdditionalIndexExclusions26624
