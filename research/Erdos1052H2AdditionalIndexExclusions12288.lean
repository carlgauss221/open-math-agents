import Erdos1052H2IndexRefinement6144
import Erdos1052PrimeIndexCertificates
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052H2AdditionalIndexExclusions12288

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)
open private squarePower squarePower_modEq prime_of_lucas_list from Erdos1052PrimeIndexCertificates
open private impossible_factor_residue pow_add_one_dvd_of_dvd_half from Erdos1052H2IndexRefinement6144

/-- The excluded prime indices through 12288, including two earlier cases. -/
def excludedPrimeIndices : List ℕ :=
  [6529, 7243, 10243, 10259, 10267, 10273, 10289, 10313, 10321, 10331, 10337, 10369,
   10427, 10433, 10457, 10459, 10499, 10513, 10529, 10531, 10601, 10627, 10657, 10691,
   10723, 10729, 10739, 10753, 10771, 10859, 10867, 10883, 10889, 10891, 10937, 10939,
   10987, 10993, 11003, 11057, 11059, 11083, 11113, 11131, 11161, 11171, 11177, 11243,
   11251, 11257, 11273, 11299, 11329, 11353, 11369, 11393, 11411, 11443, 11467, 11483,
   11489, 11491, 11497, 11579, 11587, 11593, 11617, 11633, 11657, 11681, 11689, 11699,
   11731, 11777, 11779, 11801, 11827, 11833, 11867, 11897, 11923, 11939, 11953, 11987,
   12011, 12041, 12043, 12049, 12073, 12097, 12107, 12113, 12161, 12163, 12203, 12211,
   12227, 12241, 12251, 12281]

/-- Two-prime products excluded by divisors of the geometric factor. -/
def excludedCompositeIndices : List ℕ :=
  [25252523, 27534281, 27823321, 28299707, 28321009, 28334329, 28342219, 29171203,
   29193161, 29298739, 29320793, 29399737, 30079897, 30102539, 31806947, 31825571,
   31830889]

private theorem geometric_dvd {p d : ℕ} (hd : d < 2 ^ 25)
    (h : (squarePower p 4 25 d + 1) % p = 0) : p ∣ 4 ^ d + 1 := by
  have hmod := (squarePower_modEq p 4 25 d hd).symm.add_right 1
  exact Nat.modEq_zero_iff_dvd.mp (hmod.trans (by simpa [Nat.ModEq] using h))

section Arithmetic

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

private theorem prime_witness_55817 : (55817 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 3) (fuel := 16) (by decide)
    [2, 2, 2, 6977] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_76259 : (76259 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 17) (by decide)
    [2, 7, 13, 419] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_92317 : (92317 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 17) (by decide)
    [2, 2, 3, 7, 7, 157] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_119033 : (119033 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 3) (fuel := 17) (by decide)
    [2, 2, 2, 14879] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_140773 : (140773 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 18) (by decide)
    [2, 2, 3, 11731] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_277897 : (277897 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 15) (fuel := 19) (by decide)
    [2, 2, 2, 3, 11579] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_287689 : (287689 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 11) (fuel := 19) (by decide)
    [2, 2, 2, 3, 11987] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_362633 : (362633 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 3) (fuel := 19) (by decide)
    [2, 2, 2, 45329] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_405829 : (405829 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 19) (by decide)
    [2, 2, 3, 3, 11273] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_416401 : (416401 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 17) (fuel := 19) (by decide)
    [2, 2, 2, 2, 3, 5, 5, 347] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_649141 : (649141 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 20) (by decide)
    [2, 2, 3, 5, 31, 349] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_728809 : (728809 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 29) (fuel := 20) (by decide)
    [2, 2, 2, 3, 30367] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_923171 : (923171 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 20) (by decide)
    [2, 5, 92317] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  all_goals first | exact prime_witness_92317 | norm_num

private theorem prime_witness_1230521 : (1230521 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 3) (fuel := 21) (by decide)
    [2, 2, 2, 5, 30763] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_1306477 : (1306477 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 21) (by decide)
    [2, 2, 3, 3, 3, 12097] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_1326349 : (1326349 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 21) (by decide)
    [2, 2, 3, 3, 3, 12281] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_1398841 : (1398841 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 7) (fuel := 21) (by decide)
    [2, 2, 2, 3, 5, 11657] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_1450531 : (1450531 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 21) (by decide)
    [2, 3, 3, 5, 71, 227] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_1583149 : (1583149 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 21) (by decide)
    [2, 2, 3, 7, 47, 401] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_1602589 : (1602589 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 21) (by decide)
    [2, 2, 3, 13, 10273] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_1655909 : (1655909 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 21) (by decide)
    [2, 2, 23, 41, 439] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_1851253 : (1851253 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 21) (by decide)
    [2, 2, 3, 13, 11867] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_2261569 : (2261569 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 11) (fuel := 22) (by decide)
    [2, 2, 2, 2, 2, 2, 3, 11779] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_2347273 : (2347273 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 22) (by decide)
    [2, 2, 2, 3, 3, 3, 10867] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_5395813 : (5395813 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 7) (fuel := 23) (by decide)
    [2, 2, 3, 43, 10457] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_10547521 : (10547521 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 7) (fuel := 24) (by decide)
    [2, 2, 2, 2, 2, 2, 3, 5, 10987] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_13726249 : (13726249 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 7) (fuel := 24) (by decide)
    [2, 2, 2, 3, 239, 2393] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_13841489 : (13841489 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 3) (fuel := 24) (by decide)
    [2, 2, 2, 2, 317, 2729] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_14132401 : (14132401 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 21) (fuel := 24) (by decide)
    [2, 2, 2, 2, 3, 5, 5, 11777] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_17717941 : (17717941 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 25) (by decide)
    [2, 2, 3, 3, 3, 3, 5, 10937] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_20570089 : (20570089 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 13) (fuel := 25) (by decide)
    [2, 2, 2, 3, 7, 11, 11131] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_27682979 : (27682979 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 25) (by decide)
    [2, 13841489] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  all_goals first | exact prime_witness_13841489 | norm_num

private theorem prime_witness_57658487 : (57658487 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 26) (by decide)
    [2, 3823, 7541] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_66319249 : (66319249 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 7) (fuel := 26) (by decide)
    [2, 2, 2, 2, 3, 113, 12227] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_75700021 : (75700021 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 27) (by decide)
    [2, 2, 3, 5, 11, 11, 10427] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_80781793 : (80781793 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 27) (by decide)
    [2, 2, 2, 2, 2, 3, 7, 7, 13, 1321] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_96042721 : (96042721 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 7) (fuel := 27) (by decide)
    [2, 2, 2, 2, 2, 3, 5, 19, 10531] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_143435641 : (143435641 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 7) (fuel := 28) (by decide)
    [2, 2, 2, 3, 5, 107, 11171] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_179880511 : (179880511 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 28) (by decide)
    [2, 3, 5, 307, 19531] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_195131929 : (195131929 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 13) (fuel := 28) (by decide)
    [2, 2, 2, 3, 787, 10331] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_229635421 : (229635421 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 10) (fuel := 28) (by decide)
    [2, 2, 3, 5, 7, 47, 11633] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_271504141 : (271504141 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 19) (fuel := 29) (by decide)
    [2, 2, 3, 5, 431, 10499] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_286871281 : (286871281 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 37) (fuel := 29) (by decide)
    [2, 2, 2, 2, 3, 5, 107, 11171] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_312264961 : (312264961 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 13) (fuel := 29) (by decide)
    [2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 7, 11617] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_866979109 : (866979109 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 30) (by decide)
    [2, 2, 3, 3, 31, 47, 16529] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_1012470637 : (1012470637 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 30) (by decide)
    [2, 2, 3, 79, 103, 10369] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_1181029153 : (1181029153 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 31) (by decide)
    [2, 2, 2, 2, 2, 3, 1019, 12073] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_1599303749 : (1599303749 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 31) (by decide)
    [2, 2, 7, 7, 107, 76259] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact prime_witness_76259 | norm_num

private theorem prime_witness_2100326617 : (2100326617 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 31) (by decide)
    [2, 2, 2, 3, 3, 2657, 10979] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_3204565729 : (3204565729 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 19) (fuel := 32) (by decide)
    [2, 2, 2, 2, 2, 3, 7, 13, 31, 11833] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_5572056829 : (5572056829 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 10) (fuel := 33) (by decide)
    [2, 2, 3, 13, 3331, 10723] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_6821172301 : (6821172301 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 7) (fuel := 33) (by decide)
    [2, 2, 3, 5, 5, 1987, 11443] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_7195220441 : (7195220441 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 3) (fuel := 33) (by decide)
    [2, 2, 2, 5, 179880511] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | exact prime_witness_179880511 | norm_num

private theorem prime_witness_7978418837 : (7978418837 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 33) (by decide)
    [2, 2, 197, 599, 16903] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_15848680513 : (15848680513 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 34) (by decide)
    [2, 2, 2, 2, 2, 2, 3, 7, 1103, 10691] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_19325830039 : (19325830039 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 3) (fuel := 35) (by decide)
    [2, 3, 107, 2659, 11321] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_21110970961 : (21110970961 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 7) (fuel := 35) (by decide)
    [2, 2, 2, 2, 3, 3, 5, 2659, 11027] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_38651660077 : (38651660077 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 36) (by decide)
    [2, 2, 3, 107, 2659, 11321] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_53752704757 : (53752704757 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 6) (fuel := 36) (by decide)
    [2, 2, 3, 19, 10891, 21647] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_57561763529 : (57561763529 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 3) (fuel := 36) (by decide)
    [2, 2, 2, 7195220441] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | exact prime_witness_7195220441 | norm_num

private theorem prime_witness_59820986413 : (59820986413 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 36) (by decide)
    [2, 2, 3, 3, 11, 10889, 13873] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_79284051857 : (79284051857 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 3) (fuel := 37) (by decide)
    [2, 2, 2, 2, 179, 27682979] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact prime_witness_27682979 | norm_num

private theorem prime_witness_93001132789 : (93001132789 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 7) (fuel := 37) (by decide)
    [2, 2, 3, 11939, 649141] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | exact prime_witness_649141 | norm_num

private theorem prime_witness_115123527059 : (115123527059 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 37) (by decide)
    [2, 57561763529] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  all_goals first | exact prime_witness_57561763529 | norm_num

private theorem prime_witness_179122019887 : (179122019887 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 3) (fuel := 38) (by decide)
    [2, 3, 3, 8087, 1230521] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | exact prime_witness_1230521 | norm_num

private theorem prime_witness_2507708278417 : (2507708278417 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 42) (by decide)
    [2, 2, 2, 2, 3, 11, 83, 5443, 10513] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_3973252580827 : (3973252580827 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 3) (fuel := 42) (by decide)
    [2, 3, 83, 7978418837] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | exact prime_witness_7978418837 | norm_num

private theorem prime_witness_84165592594561 : (84165592594561 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 19) (fuel := 47) (by decide)
    [2, 2, 2, 2, 2, 2, 2, 3, 5, 1549, 2657, 10651] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_3671285384684149 : (3671285384684149 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 52) (by decide)
    [2, 2, 3, 7, 11, 3973252580827] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact prime_witness_3973252580827 | norm_num

private theorem prime_witness_877384950351349633 : (877384950351349633 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 60) (by decide)
    [2, 2, 2, 2, 2, 2, 2, 3, 89, 223, 115123527059] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact prime_witness_115123527059 | norm_num

private theorem prime_witness_15527809294296725599 : (15527809294296725599 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 3) (fuel := 64) (by decide)
    [2, 3, 19, 101, 263, 569, 1129, 1459, 5471] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime_witness_226195235121159788189 : (226195235121159788189 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 68) (by decide)
    [2, 2, 73, 211, 3671285384684149] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | exact prime_witness_3671285384684149 | norm_num

private theorem prime_witness_29197747262149436573530849 : (29197747262149436573530849 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 7) (fuel := 85) (by decide)
    [2, 2, 2, 2, 2, 3, 3, 6529, 15527809294296725599] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact prime_witness_15527809294296725599 | norm_num

private theorem prime_witness_12092211776488581886906510549389193 : (12092211776488581886906510549389193 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 7) (fuel := 114) (by decide)
    [2, 2, 2, 3, 7243, 79284051857, 877384950351349633] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact prime_witness_79284051857 | exact prime_witness_877384950351349633 | norm_num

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
      | rfl | rfl | rfl | rfl
    · intro hd
      have hp0 := root 6529 29197747262149436573530849 prime_witness_29197747262149436573530849 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      exact impossible hp0 (by decide) (by decide)
    · intro hd
      have hp0 := root 7243 12092211776488581886906510549389193 prime_witness_12092211776488581886906510549389193 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 226195235121159788189 prime_witness_226195235121159788189 (by decide) (by decide) hp0 (by decide)
      exact impossible hp1 (by decide) (by decide)
    · exact forbidResidue 10243 40973 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 10259 27288941 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 10267 1428714653 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 10273 1602589 prime_witness_1602589 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      exact impossible hp0 (by decide) (by decide)
    · exact forbidResidue 10289 3786353 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 10313 330017 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 10321 288989 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 10331 195131929 prime_witness_195131929 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      exact impossible hp0 (by decide) (by decide)
    · exact forbidResidue 10337 7029161 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 10369 1012470637 prime_witness_1012470637 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 1450531 prime_witness_1450531 (by decide) (by decide) hp0 (by decide)
      have hp2 := next 362633 prime_witness_362633 (by decide) (by decide) hp1 (by decide)
      exact impossible hp2 (by decide) (by decide)
    · intro hd
      have hp0 := root 10427 75700021 prime_witness_75700021 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 923171 prime_witness_923171 (by decide) (by decide) hp0 (by decide)
      exact impossible hp1 (by decide) (by decide)
    · exact forbidResidue 10433 333857 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 10457 5395813 prime_witness_5395813 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 11579 (by norm_num) (by decide) (by decide) hp0 (by decide)
      exact impossible hp1 (by decide) (by decide)
    · exact forbidResidue 10459 669377 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 10499 271504141 prime_witness_271504141 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 21011 (by norm_num) (by decide) (by decide) hp0 (by decide)
      exact impossible hp1 (by decide) (by decide)
    · intro hd
      have hp0 := root 10513 2507708278417 prime_witness_2507708278417 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 179122019887 prime_witness_179122019887 (by decide) (by decide) hp0 (by decide)
      have hp2 := next 1599303749 prime_witness_1599303749 (by decide) (by decide) hp1 (by decide)
      exact impossible hp2 (by decide) (by decide)
    · exact forbidResidue 10529 17940578797941373771119941 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 10531 96042721 prime_witness_96042721 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 1655909 prime_witness_1655909 (by decide) (by decide) hp0 (by decide)
      exact impossible hp1 (by decide) (by decide)
    · exact forbidResidue 10601 84809 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 10627 42509 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 10657 3623381 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 10691 15848680513 prime_witness_15848680513 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 728809 prime_witness_728809 (by decide) (by decide) hp0 (by decide)
      exact impossible hp1 (by decide) (by decide)
    · intro hd
      have hp0 := root 10723 5572056829 prime_witness_5572056829 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      exact impossible hp0 (by decide) (by decide)
    · exact forbidResidue 10729 26164468973 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 10739 5884973 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 10753 43013 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 10771 1077101 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 10859 347489 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 10867 2347273 prime_witness_2347273 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 24971 (by norm_num) (by decide) (by decide) hp0 (by decide)
      exact impossible hp1 (by decide) (by decide)
    · exact forbidResidue 10883 217661 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 10889 59820986413 prime_witness_59820986413 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 119033 prime_witness_119033 (by decide) (by decide) hp0 (by decide)
      exact impossible hp1 (by decide) (by decide)
    · intro hd
      have hp0 := root 10891 53752704757 prime_witness_53752704757 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 866979109 prime_witness_866979109 (by decide) (by decide) hp0 (by decide)
      exact impossible hp1 (by decide) (by decide)
    · intro hd
      have hp0 := root 10937 17717941 prime_witness_17717941 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 9049 (by norm_num) (by decide) (by decide) hp0 (by decide)
      exact impossible hp1 (by decide) (by decide)
    · exact forbidResidue 10939 65021417 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 10987 10547521 prime_witness_10547521 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 21011 (by norm_num) (by decide) (by decide) hp0 (by decide)
      exact impossible hp1 (by decide) (by decide)
    · exact forbidResidue 10993 43973 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 11003 4181141 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 11057 1005833177 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 11059 54852641 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 11083 25180577 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 11113 44453 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 11131 20570089 prime_witness_20570089 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      exact impossible hp0 (by decide) (by decide)
    · exact forbidResidue 11161 12902117 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 11171 286871281 prime_witness_286871281 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 143435641 prime_witness_143435641 (by decide) (by decide) hp0 (by decide)
      have hp2 := next 5441 (by norm_num) (by decide) (by decide) hp1 (by decide)
      exact impossible hp2 (by decide) (by decide)
    · exact forbidResidue 11177 89417 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 11243 629609 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 11251 4230377 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 11257 14501312429 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 11273 405829 prime_witness_405829 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      exact impossible hp0 (by decide) (by decide)
    · exact forbidResidue 11299 45197 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 11329 45317 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 11353 45413 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 11369 1940233541 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 11393 17727509 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 11411 3788453 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 11443 6821172301 prime_witness_6821172301 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 55817 prime_witness_55817 (by decide) (by decide) hp0 (by decide)
      exact impossible hp1 (by decide) (by decide)
    · exact forbidResidue 11467 45869 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 11483 67198517 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 11489 158777981 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 11491 87193709 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 11497 45989 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 11579 277897 prime_witness_277897 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 3389 (by norm_num) (by decide) (by decide) hp0 (by decide)
      exact impossible hp1 (by decide) (by decide)
    · exact forbidResidue 11587 46349 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 11593 1993997 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 11617 312264961 prime_witness_312264961 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 149 (by norm_num) (by decide) (by decide) hp0 (by decide)
      exact impossible hp1 (by decide) (by decide)
    · intro hd
      have hp0 := root 11633 229635421 prime_witness_229635421 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 43019 (by norm_num) (by decide) (by decide) hp0 (by decide)
      exact impossible hp1 (by decide) (by decide)
    · intro hd
      have hp0 := root 11657 1398841 prime_witness_1398841 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 9851 (by norm_num) (by decide) (by decide) hp0 (by decide)
      exact impossible hp1 (by decide) (by decide)
    · exact forbidResidue 11681 934481 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 11689 46757 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 11699 3743681 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 11731 140773 prime_witness_140773 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 1193 (by norm_num) (by decide) (by decide) hp0 (by decide)
      exact impossible hp1 (by decide) (by decide)
    · intro hd
      have hp0 := root 11777 14132401 prime_witness_14132401 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 31687 (by norm_num) (by decide) (by decide) hp0 (by decide)
      have hp2 := next 233 (by norm_num) (by decide) (by decide) hp1 (by decide)
      exact impossible hp2 (by decide) (by decide)
    · intro hd
      have hp0 := root 11779 2261569 prime_witness_2261569 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      exact impossible hp0 (by decide) (by decide)
    · exact forbidResidue 11801 974668193 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 11827 47309 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 11833 3204565729 prime_witness_3204565729 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      exact impossible hp0 (by decide) (by decide)
    · intro hd
      have hp0 := root 11867 1851253 prime_witness_1851253 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 13037 (by norm_num) (by decide) (by decide) hp0 (by decide)
      exact impossible hp1 (by decide) (by decide)
    · exact forbidResidue 11897 95177 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 11923 4196897 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 11939 93001132789 prime_witness_93001132789 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      exact impossible hp0 (by decide) (by decide)
    · exact forbidResidue 11953 51111029 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 11987 287689 prime_witness_287689 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      exact impossible hp0 (by decide) (by decide)
    · exact forbidResidue 12011 1681541 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 12041 96329 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 12043 1217578865145459821 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 12049 48197 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 12073 1181029153 prime_witness_1181029153 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 1583149 prime_witness_1583149 (by decide) (by decide) hp0 (by decide)
      exact impossible hp1 (by decide) (by decide)
    · intro hd
      have hp0 := root 12097 1306477 prime_witness_1306477 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 34381 (by norm_num) (by decide) (by decide) hp0 (by decide)
      have hp2 := next 17191 (by norm_num) (by decide) (by decide) hp1 (by decide)
      have hp3 := next 307 (by norm_num) (by decide) (by decide) hp2 (by decide)
      have hp4 := next 11 (by norm_num) (by decide) (by decide) hp3 (by decide)
      exact impossible hp4 (by decide) (by decide)
    · exact forbidResidue 12107 21233492896438382537 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 12113 1114397 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 12161 225746568794702573 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 12163 194609 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 12203 47246087122121 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 12211 199478897 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 12227 66319249 prime_witness_66319249 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      exact impossible hp0 (by decide) (by decide)
    · exact forbidResidue 12241 179844773 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 12251 980081 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 12281 1326349 prime_witness_1326349 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      exact impossible hp0 (by decide) (by decide)
  · simp only [excludedCompositeIndices, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      | rfl | rfl | rfl | rfl | rfl
    · exact forbidResidue 25252523 221152000475261 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 27534281 550685621 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 27823321 1112932841 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 28299707 84165592594561 prime_witness_84165592594561 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 57658487 prime_witness_57658487 (by decide) (by decide) hp0 (by decide)
      exact impossible hp1 (by decide) (by decide)
    · exact forbidResidue 28321009 113284037 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 28334329 31734448481 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 28342219 5895181553 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 29171203 2100326617 prime_witness_2100326617 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 80781793 prime_witness_80781793 (by decide) (by decide) hp0 (by decide)
      have hp2 := next 416401 prime_witness_416401 (by decide) (by decide) hp1 (by decide)
      have hp3 := next 607 (by norm_num) (by decide) (by decide) hp2 (by decide)
      have hp4 := next 19 (by norm_num) (by decide) (by decide) hp3 (by decide)
      exact impossible hp4 (by decide) (by decide)
    · exact forbidResidue 29193161 3386406677 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 29298739 22970211377 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 29320793 21110970961 prime_witness_21110970961 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 13726249 prime_witness_13726249 (by decide) (by decide) hp0 (by decide)
      exact impossible hp1 (by decide) (by decide)
    · exact forbidResidue 29399737 63237893495417 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 30079897 1527336850073 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · intro hd
      have hp0 := root 30102539 38651660077 prime_witness_38651660077 (by decide) (by decide)
        (geometric_dvd (by decide) (by decide)) hd
      have hp1 := next 19325830039 prime_witness_19325830039 (by decide) (by decide) hp0 (by decide)
      exact impossible hp1 (by decide) (by decide)
    · exact forbidResidue 31806947 1399505669 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 31825571 47976920980217 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)
    · exact forbidResidue 31830889 16552062281 (geometric_dvd (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide)

end OMA.Erdos1052H2AdditionalIndexExclusions12288
