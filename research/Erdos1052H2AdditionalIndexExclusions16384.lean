import Erdos1052H2IndexRefinement6144
import Erdos1052PrimeIndexCertificates
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052H2AdditionalIndexExclusions16384

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)
open private squarePower squarePower_modEq prime_of_lucas_list from Erdos1052PrimeIndexCertificates
open private impossible_factor_residue pow_add_one_dvd_of_dvd_half from Erdos1052H2IndexRefinement6144

/-- The excluded prime indices in the interval from 14336 to 16384. -/
def excludedPrimeIndices : List ℕ :=
  [14347, 14369, 14387, 14401, 14411, 14419, 14449, 14489, 14537, 14561, 14593, 14627,
   14633, 14683, 14699, 14713, 14723, 14731, 14737, 14747, 14753, 14771, 14827, 14843,
   14851, 14867, 14891, 14897, 14923, 14929, 14939, 14947, 14969, 15017, 15073, 15083,
   15091, 15107, 15121, 15131, 15137, 15139, 15161, 15187, 15193, 15217, 15227, 15233,
   15241, 15259, 15289, 15299, 15307, 15313, 15329, 15331, 15361, 15377, 15401, 15427,
   15443, 15451, 15467, 15473, 15569, 15601, 15619, 15641, 15643, 15649, 15667, 15683,
   15731, 15737, 15739, 15761, 15787, 15803, 15809, 15817, 15859, 15881, 15889, 15907,
   15913, 15923, 15971, 16001, 16033, 16057, 16067, 16073, 16091, 16097, 16139, 16187,
   16193, 16217, 16249, 16267, 16273, 16339, 16361, 16363, 16369]

/-- Additional two-prime products ruled out by the geometric factor. -/
def excludedCompositeIndices : List ℕ :=
  [32970713, 33098249, 33123163, 33316123, 33341201, 33395833, 33420971, 33778441,
   33911291, 34485203, 34485721, 34511161, 34548971, 34574977, 34654747, 34671193,
   34697291, 34862497, 34888739, 34974091, 35000417, 35229163, 35255681, 35271721,
   35653337, 35718217, 36185683, 36212921, 36250147, 36462011, 36489457, 36568291,
   36888307, 36950899, 37349449, 37377563, 37888091, 38266867, 38943649, 38969683,
   39267803, 39521347, 40058411, 40118587, 40247203, 40859459, 41175529, 41206523,
   41292019, 41609891, 42344609, 42376483, 42578281, 42826129, 43479419]

private theorem geometric_dvd {p d : ℕ} (hd : d < 2 ^ 26)
    (h : (squarePower p 4 26 d + 1) % p = 0) : p ∣ 4 ^ d + 1 := by
  have hmod := (squarePower_modEq p 4 26 d hd).symm.add_right 1
  exact Nat.modEq_zero_iff_dvd.mp (hmod.trans (by simpa [Nat.ModEq] using h))

section Arithmetic

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

private theorem prime_witness_58417 : (58417 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 16) (by decide)
    [2, 2, 2, 2, 3, 1217] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_67409 : (67409 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 3) (fuel := 17) (by decide)
    [2, 2, 2, 2, 11, 383] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_108533 : (108533 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 17) (by decide)
    [2, 2, 43, 631] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_169667 : (169667 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 18) (by decide)
    [2, 7, 12119] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_178117 : (178117 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 18) (by decide)
    [2, 2, 3, 14843] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_243343 : (243343 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 18) (by decide)
    [2, 3, 3, 11, 1229] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_255457 : (255457 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 7) (fuel := 18) (by decide)
    [2, 2, 2, 2, 2, 3, 3, 887] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_278639 : (278639 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 7) (fuel := 19) (by decide)
    [2, 127, 1097] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_348889 : (348889 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 11) (fuel := 19) (by decide)
    [2, 2, 2, 3, 14537] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_363343 : (363343 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 3) (fuel := 19) (by decide)
    [2, 3, 7, 41, 211] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_386329 : (386329 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 7) (fuel := 19) (by decide)
    [2, 2, 2, 3, 16097] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_548677 : (548677 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 20) (by decide)
    [2, 2, 3, 3, 15241] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_691729 : (691729 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 7) (fuel := 20) (by decide)
    [2, 2, 2, 2, 3, 14411] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_794449 : (794449 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 7) (fuel := 20) (by decide)
    [2, 2, 2, 2, 3, 3, 3, 3, 613] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_1039081 : (1039081 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 11) (fuel := 20) (by decide)
    [2, 2, 2, 3, 5, 7, 1237] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_1243523 : (1243523 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 21) (by decide)
    [2, 7, 7, 12689] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_2016851 : (2016851 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 21) (by decide)
    [2, 5, 5, 11, 19, 193] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_2078161 : (2078161 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 13) (fuel := 21) (by decide)
    [2, 2, 2, 2, 3, 5, 7, 1237] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_3776239 : (3776239 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 3) (fuel := 22) (by decide)
    [2, 3, 3, 193, 1087] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_4408961 : (4408961 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 11) (fuel := 23) (by decide)
    [2, 2, 2, 2, 2, 2, 2, 5, 83, 83] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_4465459 : (4465459 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 3) (fuel := 23) (by decide)
    [2, 3, 3, 17, 14593] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_4577701 : (4577701 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 11) (fuel := 23) (by decide)
    [2, 2, 3, 5, 5, 15259] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_7415939 : (7415939 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 23) (by decide)
    [2, 29, 29, 4409] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_8930917 : (8930917 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 24) (by decide)
    [2, 2, 3, 3, 17, 14593] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_14491093 : (14491093 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 14) (fuel := 24) (by decide)
    [2, 2, 3, 7, 11, 15683] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_18340969 : (18340969 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 7) (fuel := 25) (by decide)
    [2, 2, 2, 3, 53, 14419] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_21211909 : (21211909 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 7) (fuel := 25) (by decide)
    [2, 2, 3, 113, 15643] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_30376553 : (30376553 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 3) (fuel := 25) (by decide)
    [2, 2, 2, 17, 401, 557] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_37361677 : (37361677 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 26) (by decide)
    [2, 2, 3, 11, 19, 14897] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_38921989 : (38921989 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 10) (fuel := 26) (by decide)
    [2, 2, 3, 7, 31, 14947] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_53431999 : (53431999 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 26) (by decide)
    [2, 3, 599, 14867] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_68158723 : (68158723 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 27) (by decide)
    [2, 3, 71, 193, 829] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_77843977 : (77843977 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 23) (fuel := 27) (by decide)
    [2, 2, 2, 3, 7, 31, 14947] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_106863997 : (106863997 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 27) (by decide)
    [2, 2, 3, 599, 14867] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_182095429 : (182095429 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 10) (fuel := 28) (by decide)
    [2, 2, 3, 953, 15923] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_255048623 : (255048623 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 28) (by decide)
    [2, 37, 59, 58417] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | exact prime_witness_58417 | norm_num

private theorem prime_witness_311899439 : (311899439 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 11) (fuel := 29) (by decide)
    [2, 11399, 13681] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_376942597 : (376942597 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 29) (by decide)
    [2, 2, 3, 19, 107, 15451] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_380620873 : (380620873 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 29) (by decide)
    [2, 2, 2, 3, 3, 331, 15971] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_708637717 : (708637717 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 30) (by decide)
    [2, 2, 3, 3, 1237, 15913] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_770437081 : (770437081 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 29) (fuel := 30) (by decide)
    [2, 2, 2, 3, 3, 5, 7, 19, 16091] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_1540874161 : (1540874161 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 11) (fuel := 31) (by decide)
    [2, 2, 2, 2, 3, 3, 5, 7, 19, 16091] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_1773052627 : (1773052627 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 31) (by decide)
    [2, 3, 31, 41, 43, 5407] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_2070669661 : (2070669661 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 31) (by decide)
    [2, 2, 3, 5, 2659, 12979] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_2213298421 : (2213298421 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 32) (by decide)
    [2, 2, 3, 5, 2659, 13873] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_2650537873 : (2650537873 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 32) (by decide)
    [2, 2, 2, 2, 3, 3, 1249, 14737] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_3172366019 : (3172366019 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 32) (by decide)
    [2, 89, 431, 41351] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_4082244781 : (4082244781 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 29) (fuel := 32) (by decide)
    [2, 2, 3, 5, 37, 113, 16273] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_5947583077 : (5947583077 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 33) (by decide)
    [2, 2, 3, 3, 17, 659, 14747] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_6237854461 : (6237854461 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 33) (by decide)
    [2, 2, 3, 3, 5, 2659, 13033] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_6861787657 : (6861787657 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 11) (fuel := 33) (by decide)
    [2, 2, 2, 3, 17, 1097, 15331] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_16909998241 : (16909998241 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 7) (fuel := 34) (by decide)
    [2, 2, 2, 2, 2, 3, 5, 2657, 13259] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_19939839109 : (19939839109 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 13) (fuel := 35) (by decide)
    [2, 2, 3, 7, 7, 2657, 12763] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_28308709141 : (28308709141 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 7) (fuel := 35) (by decide)
    [2, 2, 3, 5, 19, 1697, 14633] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_54043059709 : (54043059709 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 36) (by decide)
    [2, 2, 3, 3, 3, 3, 11, 1013, 14969] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_57203410909 : (57203410909 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 36) (by decide)
    [2, 2, 3, 7, 17, 3761, 10651] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_252498136771 : (252498136771 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 38) (by decide)
    [2, 3, 3, 5, 11, 255048623] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact prime_witness_255048623 | norm_num

private theorem prime_witness_311757999001 : (311757999001 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 31) (fuel := 39) (by decide)
    [2, 2, 2, 3, 5, 5, 5, 7, 971, 15289] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_3534973914793 : (3534973914793 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 42) (by decide)
    [2, 2, 2, 3, 2657, 4421, 12539] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_8638820640733 : (8638820640733 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 43) (by decide)
    [2, 2, 3, 31, 577, 5323, 7561] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_22149459544657 : (22149459544657 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 45) (by decide)
    [2, 2, 2, 2, 3, 5939, 7321, 10613] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_60815482159309 : (60815482159309 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 13) (fuel := 46) (by decide)
    [2, 2, 3, 283, 14401, 1243523] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact prime_witness_1243523 | norm_num

private theorem prime_witness_2240664342370669 : (2240664342370669 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 51) (by decide)
    [2, 2, 3, 3, 131, 15641, 30376553] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact prime_witness_30376553 | norm_num

private theorem prime_witness_8462503592461189 : (8462503592461189 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 53) (by decide)
    [2, 2, 3, 3, 3, 3, 14731, 1773052627] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact prime_witness_1773052627 | norm_num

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
      | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact forbidResidue 14347 57389 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 14369 3908369 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 14387 702444788259017 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 14401 60815482159309 prime_witness_60815482159309 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      exact impossible hp0 (by decide) (by decide)
    · intro hd
      have hp0 := root 14411 691729 prime_witness_691729 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      exact impossible hp0 (by decide) (by decide)
    · intro hd
      have hp0 := root 14419 18340969 prime_witness_18340969 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      exact impossible hp0 (by decide) (by decide)
    · exact forbidResidue 14449 1095866661629 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 14489 8100626033 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 14537 348889 prime_witness_348889 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      exact impossible hp0 (by decide) (by decide)
    · exact forbidResidue 14561 13473176813 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 14593 8930917 prime_witness_8930917 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 4465459 prime_witness_4465459 (by decide) (by decide) hp0 (by decide)
      exact impossible hp1 (by decide) (by decide)
    · exact forbidResidue 14627 117017 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 14633 28308709141 prime_witness_28308709141 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 2078161 prime_witness_2078161 (by decide) (by decide) hp0 (by decide)
      have hp2 := next 1039081 prime_witness_1039081 (by decide) (by decide) hp1 (by decide)
      have hp3 := next 647 (by norm_num) (by decide) (by decide) hp2 (by decide)
      exact impossible hp3 (by decide) (by decide)
    · exact forbidResidue 14683 58733 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 14699 45933890578333136801 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 14713 56691484229 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 14723 720249161 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 14731 8462503592461189 prime_witness_8462503592461189 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      exact impossible hp0 (by decide) (by decide)
    · intro hd
      have hp0 := root 14737 2650537873 prime_witness_2650537873 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 169667 prime_witness_169667 (by decide) (by decide) hp0 (by decide)
      exact impossible hp1 (by decide) (by decide)
    · intro hd
      have hp0 := root 14747 5947583077 prime_witness_5947583077 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 7415939 prime_witness_7415939 (by decide) (by decide) hp0 (by decide)
      exact impossible hp1 (by decide) (by decide)
    · exact forbidResidue 14753 21837154553 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 14771 69135070318448597 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 14827 237233 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 14843 178117 prime_witness_178117 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 83 (by norm_num) (by decide) (by decide) hp0 (by decide)
      exact impossible hp1 (by decide) (by decide)
    · exact forbidResidue 14851 604345643537 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 14867 106863997 prime_witness_106863997 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 53431999 prime_witness_53431999 (by decide) (by decide) hp0 (by decide)
      exact impossible hp1 (by decide) (by decide)
    · exact forbidResidue 14891 119129 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 14897 37361677 prime_witness_37361677 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 32831 (by norm_num) (by decide) (by decide) hp0 (by decide)
      exact impossible hp1 (by decide) (by decide)
    · exact forbidResidue 14923 59693 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 14929 955457 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 14939 119513 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 14947 77843977 prime_witness_77843977 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 38921989 prime_witness_38921989 (by decide) (by decide) hp0 (by decide)
      exact impossible hp1 (by decide) (by decide)
    · intro hd
      have hp0 := root 14969 54043059709 prime_witness_54043059709 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      exact impossible hp0 (by decide) (by decide)
    · exact forbidResidue 15017 420430468457 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 15073 60293 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 15083 13333373 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 15091 105274817 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 15107 1208561 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 15121 423389 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 15131 4478777 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 15137 55159229 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 15139 3970414697 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 15161 737855549 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 15187 425237 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 15193 60773 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 15217 60869 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 15227 183759437 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 15233 487457 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 15241 548677 prime_witness_548677 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 449 (by norm_num) (by decide) (by decide) hp0 (by decide)
      exact impossible hp1 (by decide) (by decide)
    · intro hd
      have hp0 := root 15259 4577701 prime_witness_4577701 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 8263 (by norm_num) (by decide) (by decide) hp0 (by decide)
      have hp2 := next 1033 (by norm_num) (by decide) (by decide) hp1 (by decide)
      have hp3 := next 47 (by norm_num) (by decide) (by decide) hp2 (by decide)
      exact impossible hp3 (by decide) (by decide)
    · intro hd
      have hp0 := root 15289 311757999001 prime_witness_311757999001 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 68158723 prime_witness_68158723 (by decide) (by decide) hp0 (by decide)
      have hp2 := next 108533 prime_witness_108533 (by decide) (by decide) hp1 (by decide)
      exact impossible hp2 (by decide) (by decide)
    · exact forbidResidue 15299 122393 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 15307 1163333 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 15313 61253 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 15329 119320937 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 15331 6861787657 prime_witness_6861787657 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 311899439 prime_witness_311899439 (by decide) (by decide) hp0 (by decide)
      exact impossible hp1 (by decide) (by decide)
    · exact forbidResidue 15361 3757300601 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 15377 123017 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 15401 113597777 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 15427 246833 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 15443 699320813 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 15451 376942597 prime_witness_376942597 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 7057 (by norm_num) (by decide) (by decide) hp0 (by decide)
      have hp2 := next 3529 (by norm_num) (by decide) (by decide) hp1 (by decide)
      exact impossible hp2 (by decide) (by decide)
    · exact forbidResidue 15467 123737 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 15473 1609193 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 15569 2366489 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 15601 28631891261 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 15619 62477 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 15641 2240664342370669 prime_witness_2240664342370669 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      exact impossible hp0 (by decide) (by decide)
    · intro hd
      have hp0 := root 15643 21211909 prime_witness_21211909 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      exact impossible hp0 (by decide) (by decide)
    · exact forbidResidue 15649 62597 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 15667 250673 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 15683 14491093 prime_witness_14491093 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 13907 (by norm_num) (by decide) (by decide) hp0 (by decide)
      exact impossible hp1 (by decide) (by decide)
    · exact forbidResidue 15731 3712517 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 15737 34873193 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 15739 28679324144425313 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 15761 914957573 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 15787 63149 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 15803 172126277 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 15809 126473 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 15817 98761349 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 15859 4040278487501 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 15881 317621 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 15889 4448921 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 15907 63629 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 15913 708637717 prime_witness_708637717 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 255457 prime_witness_255457 (by decide) (by decide) hp0 (by decide)
      have hp2 := next 257 (by norm_num) (by decide) (by decide) hp1 (by decide)
      exact impossible hp2 (by decide) (by decide)
    · intro hd
      have hp0 := root 15923 182095429 prime_witness_182095429 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      exact impossible hp0 (by decide) (by decide)
    · intro hd
      have hp0 := root 15971 380620873 prime_witness_380620873 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 278639 prime_witness_278639 (by decide) (by decide) hp0 (by decide)
      exact impossible hp1 (by decide) (by decide)
    · exact forbidResidue 16001 5888369 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 16033 9179740004381 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 16057 33013193 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 16067 1584122137457 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 16073 4757609 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 16091 1540874161 prime_witness_1540874161 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 770437081 prime_witness_770437081 (by decide) (by decide) hp0 (by decide)
      have hp2 := next 2016851 prime_witness_2016851 (by decide) (by decide) hp1 (by decide)
      exact impossible hp2 (by decide) (by decide)
    · intro hd
      have hp0 := root 16097 386329 prime_witness_386329 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      exact impossible hp0 (by decide) (by decide)
    · exact forbidResidue 16139 322781 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 16187 129497 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 16193 8411680553 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 16217 129737 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 16249 64997 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 16267 596413289 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 16273 4082244781 prime_witness_4082244781 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 661 (by norm_num) (by decide) (by decide) hp0 (by decide)
      have hp2 := next 331 (by norm_num) (by decide) (by decide) hp1 (by decide)
      have hp3 := next 83 (by norm_num) (by decide) (by decide) hp2 (by decide)
      exact impossible hp3 (by decide) (by decide)
    · exact forbidResidue 16339 65357 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 16361 523553 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 16363 1250353280751641215361 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 16369 1145666816320342541 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
  · simp only [excludedCompositeIndices, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact forbidResidue 32970713 37838904715877 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 33098249 528362309195549 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 33123163 132492653 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 33316123 3534973914793 prime_witness_3534973914793 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 252498136771 prime_witness_252498136771 (by decide) (by decide) hp0 (by decide)
      have hp2 := next 794449 prime_witness_794449 (by decide) (by decide) hp1 (by decide)
      exact impossible hp2 (by decide) (by decide)
    · exact forbidResidue 33341201 210316295909 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 33395833 1018038573173 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 33420971 267367769 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 33778441 2972502809 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 33911291 19939839109 prime_witness_19939839109 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      exact impossible hp0 (by decide) (by decide)
    · exact forbidResidue 34485203 802263762593 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 34485721 965600189 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 34511161 2070669661 prime_witness_2070669661 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 67409 prime_witness_67409 (by decide) (by decide) hp0 (by decide)
      exact impossible hp1 (by decide) (by decide)
    · exact forbidResidue 34548971 15201547241 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 34574977 58224261269 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 34654747 6237854461 prime_witness_6237854461 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 243343 prime_witness_243343 (by decide) (by decide) hp0 (by decide)
      have hp2 := next 227 (by norm_num) (by decide) (by decide) hp1 (by decide)
      exact impossible hp2 (by decide) (by decide)
    · exact forbidResidue 34671193 138684773 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 34697291 87298384157 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 34862497 1394499881 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 34888739 279109913 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 34974091 62253881981 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 35000417 12880153457 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 35229163 16909998241 prime_witness_16909998241 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 3776239 prime_witness_3776239 (by decide) (by decide) hp0 (by decide)
      exact impossible hp1 (by decide) (by decide)
    · exact forbidResidue 35255681 355407584365661 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 35271721 1087074441221 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 35653337 128199987371033 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 35718217 142872869 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 36185683 144742733 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 36212921 724258421 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 36250147 1015004117 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 36462011 291696089 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 36489457 668340894413 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 36568291 585092657 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 36888307 2213298421 prime_witness_2213298421 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 4408961 prime_witness_4408961 (by decide) (by decide) hp0 (by decide)
      exact impossible hp1 (by decide) (by decide)
    · exact forbidResidue 36950899 147803597 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 37349449 149397797 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 37377563 11063758649 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 37888091 757761821 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 38266867 612269873 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 38943649 14175488237 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 38969683 134835103181 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 39267803 337703105801 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 39521347 48057957953 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 40058411 57203410909 prime_witness_57203410909 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      exact impossible hp0 (by decide) (by decide)
    · exact forbidResidue 40118587 69966815729 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 40247203 8638820640733 prime_witness_8638820640733 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 363343 prime_witness_363343 (by decide) (by decide) hp0 (by decide)
      have hp2 := next 22709 (by norm_num) (by decide) (by decide) hp1 (by decide)
      exact impossible hp2 (by decide) (by decide)
    · exact forbidResidue 40859459 817189181 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 41175529 164702117 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 41206523 5768913221 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 41292019 165168077 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 41609891 1331516513 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 42344609 506441523641 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 42376483 169505933 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 42578281 53308007813 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 42826129 150234060533 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 43479419 22149459544657 prime_witness_22149459544657 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 3172366019 prime_witness_3172366019 (by decide) (by decide) hp0 (by decide)
      exact impossible hp1 (by decide) (by decide)

end OMA.Erdos1052H2AdditionalIndexExclusions16384
