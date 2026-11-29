import Erdos1052H2IndexRefinement6144
import Erdos1052PrimeIndexCertificates
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052H2AdditionalIndexExclusions30720

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)
open private squarePower squarePower_modEq prime_of_lucas_list from Erdos1052PrimeIndexCertificates
open private impossible_factor_residue pow_add_one_dvd_of_dvd_half from Erdos1052H2IndexRefinement6144

/-- The excluded prime indices in the interval from 28672 to 30720. -/
def excludedPrimeIndices : List ℕ :=
  [28697, 28723, 28729, 28753, 28817, 28859, 28867, 28979, 29009, 29017, 29033, 29059,
   29123, 29131, 29137, 29153, 29201, 29243, 29251, 29297, 29339, 29347, 29363, 29401,
   29411, 29443, 29473, 29483, 29531, 29537, 29569, 29587, 29611, 29633, 29641, 29683,
   29723, 29753, 29761, 29803, 29819, 29833, 29851, 29867, 29873, 29881, 29947, 30011,
   30059, 30089, 30091, 30113, 30139, 30161, 30169, 30187, 30203, 30211, 30241, 30259,
   30307, 30313, 30323, 30347, 30403, 30427, 30449, 30467, 30491, 30529, 30539, 30553,
   30577, 30593, 30649, 30689, 30697, 30707, 30713]

/-- Additional two-prime products ruled out by the geometric factor. -/
def excludedCompositeIndices : List ℕ :=
  [76444547, 76502089, 76503001, 76560587, 76565507, 76612139, 76635851, 76693537,
   76900939, 76919737, 76949377, 77007299, 77082281, 77224817, 77402987, 77443579,
   77454011, 77498011, 77518849, 77587171, 77608313, 77666731, 77925619, 77975971,
   78081259, 78093107, 78140033, 78175057, 78668617, 78745201, 79169569, 79232987,
   79500097, 79515697, 79654219, 80027923, 80074009, 80134283, 80377259, 80653187,
   80728667, 80966387, 81002819, 81030529, 81091523, 81151097, 81301537, 81308947,
   81418451, 81479737, 81500897]

private theorem geometric_dvd {p d : ℕ} (hd : d < 2 ^ 27)
    (h : (squarePower p 4 27 d + 1) % p = 0) : p ∣ 4 ^ d + 1 := by
  have hmod := (squarePower_modEq p 4 27 d hd).symm.add_right 1
  exact Nat.modEq_zero_iff_dvd.mp (hmod.trans (by simpa [Nat.ModEq] using h))

section Arithmetic

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

private theorem prime_witness_64109 : (64109 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 16) (by decide)
    [2, 2, 11, 31, 47] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_81457 : (81457 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 17) (by decide)
    [2, 2, 2, 2, 3, 1697] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_92849 : (92849 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 3) (fuel := 17) (by decide)
    [2, 2, 2, 2, 7, 829] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_93811 : (93811 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 17) (by decide)
    [2, 3, 5, 53, 59] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_110083 : (110083 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 17) (by decide)
    [2, 3, 7, 2621] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_119953 : (119953 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 17) (by decide)
    [2, 2, 2, 2, 3, 3, 7, 7, 17] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_123091 : (123091 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 17) (by decide)
    [2, 3, 5, 11, 373] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_154229 : (154229 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 18) (by decide)
    [2, 2, 38557] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_176179 : (176179 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 18) (by decide)
    [2, 3, 29363] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_180547 : (180547 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 18) (by decide)
    [2, 3, 30091] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_185699 : (185699 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 18) (by decide)
    [2, 92849] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  all_goals first | exact prime_witness_92849 | norm_num

private theorem prime_witness_234959 : (234959 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 7) (fuel := 18) (by decide)
    [2, 29, 4051] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_262681 : (262681 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 7) (fuel := 19) (by decide)
    [2, 2, 2, 3, 5, 11, 199] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_352357 : (352357 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 19) (by decide)
    [2, 2, 3, 29363] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_354373 : (354373 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 19) (by decide)
    [2, 2, 3, 29531] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_361069 : (361069 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 19) (by decide)
    [2, 2, 3, 30089] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_361093 : (361093 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 19) (by decide)
    [2, 2, 3, 30091] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_440333 : (440333 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 19) (by decide)
    [2, 2, 110083] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  all_goals first | exact prime_witness_110083 | norm_num

private theorem prime_witness_469919 : (469919 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 7) (fuel := 19) (by decide)
    [2, 234959] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  all_goals first | exact prime_witness_234959 | norm_num

private theorem prime_witness_479813 : (479813 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 19) (by decide)
    [2, 2, 119953] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  all_goals first | exact prime_witness_119953 | norm_num

private theorem prime_witness_704713 : (704713 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 15) (fuel := 20) (by decide)
    [2, 2, 2, 3, 29363] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_731209 : (731209 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 7) (fuel := 20) (by decide)
    [2, 2, 2, 3, 30467] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_877291 : (877291 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 3) (fuel := 20) (by decide)
    [2, 3, 5, 29243] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_880667 : (880667 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 20) (by decide)
    [2, 440333] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  all_goals first | exact prime_witness_440333 | norm_num

private theorem prime_witness_909691 : (909691 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 10) (fuel := 20) (by decide)
    [2, 3, 5, 30323] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_1034029 : (1034029 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 10) (fuel := 20) (by decide)
    [2, 2, 3, 3, 28723] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_1445879 : (1445879 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 7) (fuel := 21) (by decide)
    [2, 7, 139, 743] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_1754581 : (1754581 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 21) (by decide)
    [2, 2, 3, 5, 29243] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_1819381 : (1819381 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 10) (fuel := 21) (by decide)
    [2, 2, 3, 5, 30323] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_2177353 : (2177353 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 7) (fuel := 22) (by decide)
    [2, 2, 2, 3, 3, 30241] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_2609209 : (2609209 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 23) (fuel := 22) (by decide)
    [2, 2, 2, 3, 3, 7, 31, 167] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_2878879 : (2878879 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 22) (by decide)
    [2, 3, 479813] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  all_goals first | exact prime_witness_479813 | norm_num

private theorem prime_witness_3846541 : (3846541 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 22) (by decide)
    [2, 2, 3, 5, 64109] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | exact prime_witness_64109 | norm_num

private theorem prime_witness_3974917 : (3974917 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 22) (by decide)
    [2, 2, 3, 11, 30113] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_5218417 : (5218417 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 23) (by decide)
    [2, 2, 2, 2, 3, 3, 7, 31, 167] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_5809729 : (5809729 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 29) (fuel := 23) (by decide)
    [2, 2, 2, 2, 2, 2, 3, 30259] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_11801989 : (11801989 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 24) (by decide)
    [2, 2, 3, 3, 11, 29803] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_15208069 : (15208069 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 10) (fuel := 24) (by decide)
    [2, 2, 3, 43, 29473] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_24290843 : (24290843 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 25) (by decide)
    [2, 397, 30593] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_38469169 : (38469169 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 17) (fuel := 26) (by decide)
    [2, 2, 2, 2, 3, 3, 3, 3, 29683] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_47931739 : (47931739 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 26) (by decide)
    [2, 3, 17, 469919] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | exact prime_witness_469919 | norm_num

private theorem prime_witness_101641489 : (101641489 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 7) (fuel := 27) (by decide)
    [2, 2, 2, 2, 3, 13, 19, 8573] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_135678841 : (135678841 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 29) (fuel := 28) (by decide)
    [2, 2, 2, 3, 5, 11, 23, 41, 109] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_155087029 : (155087029 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 28) (by decide)
    [2, 2, 3, 3, 3, 47, 30553] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_379617353 : (379617353 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 3) (fuel := 29) (by decide)
    [2, 2, 2, 109, 419, 1039] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_459789523 : (459789523 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 3) (fuel := 29) (by decide)
    [2, 3, 53, 1445879] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | exact prime_witness_1445879 | norm_num

private theorem prime_witness_727054123 : (727054123 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 30) (by decide)
    [2, 3, 4007, 30241] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_922811269 : (922811269 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 30) (by decide)
    [2, 2, 3, 2659, 28921] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_924087589 : (924087589 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 7) (fuel := 30) (by decide)
    [2, 2, 3, 2659, 28961] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_977021413 : (977021413 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 30) (by decide)
    [2, 2, 3, 2657, 30643] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_1839158093 : (1839158093 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 31) (by decide)
    [2, 2, 459789523] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  all_goals first | exact prime_witness_459789523 | norm_num

private theorem prime_witness_2010427403 : (2010427403 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 31) (by decide)
    [2, 179, 421, 13339] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_2391891571 : (2391891571 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 3) (fuel := 32) (by decide)
    [2, 3, 3, 5, 19, 47, 29761] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_4341722911 : (4341722911 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 33) (by decide)
    [2, 3, 5, 7, 7, 97, 30449] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_4783783141 : (4783783141 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 29) (fuel := 33) (by decide)
    [2, 2, 3, 3, 5, 19, 47, 29761] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_5895490879 : (5895490879 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 33) (by decide)
    [2, 3, 3, 3, 3, 1229, 29611] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_7450398049 : (7450398049 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 7) (fuel := 33) (by decide)
    [2, 2, 2, 2, 2, 3, 2657, 29209] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_8683445821 : (8683445821 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 14) (fuel := 34) (by decide)
    [2, 2, 3, 5, 7, 7, 97, 30449] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_11790981757 : (11790981757 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 34) (by decide)
    [2, 2, 3, 3, 3, 3, 1229, 29611] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_12062564419 : (12062564419 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 34) (by decide)
    [2, 3, 2010427403] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  all_goals first | exact prime_witness_2010427403 | norm_num

private theorem prime_witness_15400394461 : (15400394461 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 34) (by decide)
    [2, 2, 3, 3, 3, 5, 11, 89, 29131] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_16517142949 : (16517142949 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 34) (by decide)
    [2, 2, 3, 17, 5939, 13633] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_16799849929 : (16799849929 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 13) (fuel := 34) (by decide)
    [2, 2, 2, 3, 3, 3, 2699, 28817] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_17562732553 : (17562732553 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 13) (fuel := 35) (by decide)
    [2, 2, 2, 3, 3, 3, 4561, 17827] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_28424094323 : (28424094323 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 35) (by decide)
    [2, 13, 13421, 81457] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | exact prime_witness_81457 | norm_num

private theorem prime_witness_87873800341 : (87873800341 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 37) (by decide)
    [2, 2, 3, 5, 19, 5939, 12979] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_109976091097 : (109976091097 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 37) (by decide)
    [2, 2, 2, 3, 59, 2659, 29209] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_116857579681 : (116857579681 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 7) (fuel := 37) (by decide)
    [2, 2, 2, 2, 2, 3, 3, 5, 3761, 21577] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_271132053337 : (271132053337 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 38) (by decide)
    [2, 2, 2, 3, 3, 30593, 123091] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact prime_witness_123091 | norm_num

private theorem prime_witness_651723892009 : (651723892009 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 13) (fuel := 40) (by decide)
    [2, 2, 2, 3, 7, 7, 7, 7211, 10979] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_735162162529 : (735162162529 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 13) (fuel := 40) (by decide)
    [2, 2, 2, 2, 2, 3, 29153, 262681] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact prime_witness_262681 | norm_num

private theorem prime_witness_2350103778553 : (2350103778553 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 42) (by decide)
    [2, 2, 2, 3, 1279, 2659, 28793] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_5868064584001 : (5868064584001 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 19) (fuel := 43) (by decide)
    [2, 2, 2, 2, 2, 2, 3, 3, 5, 5, 5, 5939, 13723] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_10880433105937 : (10880433105937 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 44) (by decide)
    [2, 2, 2, 2, 3, 2659, 2963, 28771] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_13852734645049 : (13852734645049 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 21) (fuel := 44) (by decide)
    [2, 2, 2, 3, 13, 577, 2657, 28961] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_98859000055393 : (98859000055393 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 13) (fuel := 47) (by decide)
    [2, 2, 2, 2, 2, 3, 3, 3, 17, 83, 2659, 30497] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_160866541146733 : (160866541146733 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 48) (by decide)
    [2, 2, 3, 29, 2657, 6047, 28771] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_2138808961649653 : (2138808961649653 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 51) (by decide)
    [2, 2, 3, 809, 2741, 7321, 10979] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_2617110931390441 : (2617110931390441 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 11) (fuel := 52) (by decide)
    [2, 2, 2, 3, 5, 347, 811, 5939, 13049] (by decide) _ (by decide) (by decide)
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
      | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact forbidResidue 28697 5739401 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 28723 1034029 prime_witness_1034029 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      exact impossible hp0 (by decide) (by decide)
    · exact forbidResidue 28729 8733617 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 28753 115013 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 28817 16799849929 prime_witness_16799849929 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      exact impossible hp0 (by decide) (by decide)
    · exact forbidResidue 28859 230873 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 28867 115469 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 28979 20401217 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 29009 2668829 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 29017 812477 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 29033 25316777 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 29059 12321017 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 29123 4776173 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 29131 15400394461 prime_witness_15400394461 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 24290843 prime_witness_24290843 (by decide) (by decide) hp0 (by decide)
      exact impossible hp1 (by decide) (by decide)
    · exact forbidResidue 29137 116549 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 29153 735162162529 prime_witness_735162162529 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      exact impossible hp0 (by decide) (by decide)
    · exact forbidResidue 29201 28266569 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 29243 1754581 prime_witness_1754581 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 877291 prime_witness_877291 (by decide) (by decide) hp0 (by decide)
      have hp2 := next 16871 (by norm_num) (by decide) (by decide) hp1 (by decide)
      exact impossible hp2 (by decide) (by decide)
    · exact forbidResidue 29251 819029 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 29297 22734473 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 29339 234713 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 29347 117389 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 29363 704713 prime_witness_704713 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 352357 prime_witness_352357 (by decide) (by decide) hp0 (by decide)
      have hp2 := next 176179 prime_witness_176179 (by decide) (by decide) hp1 (by decide)
      exact impossible hp2 (by decide) (by decide)
    · exact forbidResidue 29401 320118089 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 29411 8705657 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 29443 117773 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 29473 15208069 prime_witness_15208069 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      exact impossible hp0 (by decide) (by decide)
    · exact forbidResidue 29483 5896601 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 29531 354373 prime_witness_354373 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 1061 (by norm_num) (by decide) (by decide) hp0 (by decide)
      exact impossible hp1 (by decide) (by decide)
    · exact forbidResidue 29537 236297 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 29569 118277 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 29587 33137441 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 29611 11790981757 prime_witness_11790981757 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 5895490879 prime_witness_5895490879 (by decide) (by decide) hp0 (by decide)
      exact impossible hp1 (by decide) (by decide)
    · exact forbidResidue 29633 5926601 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 29641 1541333 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 29683 38469169 prime_witness_38469169 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      exact impossible hp0 (by decide) (by decide)
    · exact forbidResidue 29723 4161221 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 29753 647187257 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 29761 4783783141 prime_witness_4783783141 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 2391891571 prime_witness_2391891571 (by decide) (by decide) hp0 (by decide)
      have hp2 := next 880667 prime_witness_880667 (by decide) (by decide) hp1 (by decide)
      exact impossible hp2 (by decide) (by decide)
    · intro hd
      have hp0 := root 29803 11801989 prime_witness_11801989 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      exact impossible hp0 (by decide) (by decide)
    · exact forbidResidue 29819 3147693641 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 29833 205251041 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 29851 2268677 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 29867 404518649 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 29873 43614581 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 29881 137094029 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 29947 838517 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 30011 10683917 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 30059 189612173 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 30089 361069 prime_witness_361069 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      exact impossible hp0 (by decide) (by decide)
    · intro hd
      have hp0 := root 30091 361093 prime_witness_361093 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 180547 prime_witness_180547 (by decide) (by decide) hp0 (by decide)
      have hp2 := next 45137 (by norm_num) (by decide) (by decide) hp1 (by decide)
      exact impossible hp2 (by decide) (by decide)
    · intro hd
      have hp0 := root 30113 3974917 prime_witness_3974917 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 137 (by norm_num) (by decide) (by decide) hp0 (by decide)
      exact impossible hp1 (by decide) (by decide)
    · exact forbidResidue 30139 120557 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 30161 12546977 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 30169 120677 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 30187 120749 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 30203 4590857 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 30211 483377 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 30241 2177353 prime_witness_2177353 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 6679 (by norm_num) (by decide) (by decide) hp0 (by decide)
      exact impossible hp1 (by decide) (by decide)
    · intro hd
      have hp0 := root 30259 5809729 prime_witness_5809729 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      exact impossible hp0 (by decide) (by decide)
    · exact forbidResidue 30307 121229 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 30313 1576277 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 30323 1819381 prime_witness_1819381 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 909691 prime_witness_909691 (by decide) (by decide) hp0 (by decide)
      have hp2 := next 613 (by norm_num) (by decide) (by decide) hp1 (by decide)
      have hp3 := next 307 (by norm_num) (by decide) (by decide) hp2 (by decide)
      have hp4 := next 11 (by norm_num) (by decide) (by decide) hp3 (by decide)
      exact impossible hp4 (by decide) (by decide)
    · exact forbidResidue 30347 435418757 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 30403 486449 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 30427 3042701 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 30449 8683445821 prime_witness_8683445821 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 4341722911 prime_witness_4341722911 (by decide) (by decide) hp0 (by decide)
      have hp2 := next 135678841 prime_witness_135678841 (by decide) (by decide) hp1 (by decide)
      have hp3 := next 5218417 prime_witness_5218417 (by decide) (by decide) hp2 (by decide)
      have hp4 := next 2609209 prime_witness_2609209 (by decide) (by decide) hp3 (by decide)
      exact impossible hp4 (by decide) (by decide)
    · intro hd
      have hp0 := root 30467 731209 prime_witness_731209 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      exact impossible hp0 (by decide) (by decide)
    · exact forbidResidue 30491 10854797 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 30529 122117 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 30539 25243659557 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 30553 155087029 prime_witness_155087029 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      exact impossible hp0 (by decide) (by decide)
    · exact forbidResidue 30577 3791549 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 30593 271132053337 prime_witness_271132053337 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 185699 prime_witness_185699 (by decide) (by decide) hp0 (by decide)
      exact impossible hp1 (by decide) (by decide)
    · exact forbidResidue 30649 122597 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 30689 245513 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 30697 122789 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 30707 486644537 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 30713 633349321532957 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
  · simp only [excludedCompositeIndices, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      | rfl | rfl | rfl
    · intro hd
      have hp0 := root 76444547 160866541146733 prime_witness_160866541146733 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 727054123 prime_witness_727054123 (by decide) (by decide) hp0 (by decide)
      have hp2 := next 42379 (by norm_num) (by decide) (by decide) hp1 (by decide)
      exact impossible hp2 (by decide) (by decide)
    · intro hd
      have hp0 := root 76502089 10880433105937 prime_witness_10880433105937 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 12062564419 prime_witness_12062564419 (by decide) (by decide) hp0 (by decide)
      exact impossible hp1 (by decide) (by decide)
    · exact forbidResidue 76503001 346647031999157 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 76560587 2350103778553 prime_witness_2350103778553 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 2878879 prime_witness_2878879 (by decide) (by decide) hp0 (by decide)
      exact impossible hp1 (by decide) (by decide)
    · exact forbidResidue 76565507 1531310141 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 76612139 7967662457 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 76635851 613086809 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 76693537 1227096593 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 76900939 922811269 prime_witness_922811269 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      exact impossible hp0 (by decide) (by decide)
    · exact forbidResidue 76919737 398867603892449 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 76949377 13852734645049 prime_witness_13852734645049 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      exact impossible hp0 (by decide) (by decide)
    · intro hd
      have hp0 := root 77007299 924087589 prime_witness_924087589 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      exact impossible hp0 (by decide) (by decide)
    · intro hd
      have hp0 := root 77082281 87873800341 prime_witness_87873800341 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 28541 (by norm_num) (by decide) (by decide) hp0 (by decide)
      exact impossible hp1 (by decide) (by decide)
    · exact forbidResidue 77224817 61728885220781 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 77402987 2177893108622117 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 77443579 2168420213 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 77454011 619632089 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 77498011 2617110931390441 prime_witness_2617110931390441 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 1839158093 prime_witness_1839158093 (by decide) (by decide) hp0 (by decide)
      exact impossible hp1 (by decide) (by decide)
    · exact forbidResidue 77518849 6821658713 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 77587171 86897631521 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 77608313 7450398049 prime_witness_7450398049 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      exact impossible hp0 (by decide) (by decide)
    · intro hd
      have hp0 := root 77666731 109976091097 prime_witness_109976091097 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 101641489 prime_witness_101641489 (by decide) (by decide) hp0 (by decide)
      exact impossible hp1 (by decide) (by decide)
    · exact forbidResidue 77925619 4987239617 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 77975971 438224957021 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 78081259 148354392101 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 78093107 685657479461 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 78140033 1084239529334669 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 78175057 312700229 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 78668617 314674469 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 78745201 3873633927593 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 79169569 651723892009 prime_witness_651723892009 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      exact impossible hp0 (by decide) (by decide)
    · exact forbidResidue 79232987 57681614537 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 79500097 1272001553 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 79515697 3180627881 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 79654219 318616877 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 80027923 111664241408669 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 80074009 2242072253 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 80134283 6410742641 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 80377259 2138808961649653 prime_witness_2138808961649653 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 379617353 prime_witness_379617353 (by decide) (by decide) hp0 (by decide)
      exact impossible hp1 (by decide) (by decide)
    · exact forbidResidue 80653187 3495509124581 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 80728667 2775128656793 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 80966387 16517142949 prime_witness_16517142949 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      exact impossible hp0 (by decide) (by decide)
    · exact forbidResidue 81002819 648022553 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 81030529 2268854813 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 81091523 98859000055393 prime_witness_98859000055393 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 28424094323 prime_witness_28424094323 (by decide) (by decide) hp0 (by decide)
      exact impossible hp1 (by decide) (by decide)
    · intro hd
      have hp0 := root 81151097 116857579681 prime_witness_116857579681 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 47931739 prime_witness_47931739 (by decide) (by decide) hp0 (by decide)
      exact impossible hp1 (by decide) (by decide)
    · exact forbidResidue 81301537 325206149 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 81308947 17562732553 prime_witness_17562732553 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 93811 prime_witness_93811 (by decide) (by decide) hp0 (by decide)
      have hp2 := next 499 (by norm_num) (by decide) (by decide) hp1 (by decide)
      exact impossible hp2 (by decide) (by decide)
    · intro hd
      have hp0 := root 81418451 977021413 prime_witness_977021413 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 3846541 prime_witness_3846541 (by decide) (by decide) hp0 (by decide)
      have hp2 := next 8863 (by norm_num) (by decide) (by decide) hp1 (by decide)
      have hp3 := next 277 (by norm_num) (by decide) (by decide) hp2 (by decide)
      have hp4 := next 139 (by norm_num) (by decide) (by decide) hp3 (by decide)
      exact impossible hp4 (by decide) (by decide)
    · exact forbidResidue 81479737 325918949 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 81500897 5868064584001 prime_witness_5868064584001 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 154229 prime_witness_154229 (by decide) (by decide) hp0 (by decide)
      exact impossible hp1 (by decide) (by decide)

end OMA.Erdos1052H2AdditionalIndexExclusions30720
