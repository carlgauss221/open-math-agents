import Mathlib.Tactic.NormNum.Prime

namespace OMA.Erdos1052Z11FarNineSeedOrderFactors

set_option maxRecDepth 12000

/-- Prime powers covering the common factors of the order product and the odd blocks. -/
def orderFactorPowers : List (ℕ × ℕ) := [
   (3, 93), (5, 34), (7, 18), (11, 16), (13, 8), (17, 2), (19, 3), (23, 3),
   (29, 2), (31, 3), (37, 4), (41, 1), (43, 2), (47, 4), (59, 1), (83, 2),
   (89, 1), (97, 1), (101, 2), (113, 2), (127, 1), (131, 1), (137, 1), (139, 1),
   (149, 1), (157, 1), (163, 1), (173, 1), (181, 2), (199, 1), (227, 1), (251, 1),
   (269, 1), (271, 1), (293, 2), (317, 1), (331, 1), (419, 1), (439, 1), (491, 1),
   (563, 1), (569, 1), (691, 1), (701, 1), (823, 1), (827, 1), (839, 1), (1033, 1),
   (1153, 1), (1367, 1), (1663, 1), (1787, 1), (2617, 1), (2671, 1), (3023, 1), (3793, 1),
   (4139, 1), (4679, 1), (5059, 1), (5077, 1), (5821, 1), (6113, 1), (6569, 1), (7193, 1),
   (9923, 1), (14081, 1), (19031, 1), (24709, 1), (30697, 1), (34511, 1)
]

private theorem prime_3 : Nat.Prime 3 := by norm_num
private theorem prime_5 : Nat.Prime 5 := by norm_num
private theorem prime_7 : Nat.Prime 7 := by norm_num
private theorem prime_11 : Nat.Prime 11 := by norm_num
private theorem prime_13 : Nat.Prime 13 := by norm_num
private theorem prime_17 : Nat.Prime 17 := by norm_num
private theorem prime_19 : Nat.Prime 19 := by norm_num
private theorem prime_23 : Nat.Prime 23 := by norm_num
private theorem prime_29 : Nat.Prime 29 := by norm_num
private theorem prime_31 : Nat.Prime 31 := by norm_num
private theorem prime_37 : Nat.Prime 37 := by norm_num
private theorem prime_41 : Nat.Prime 41 := by norm_num
private theorem prime_43 : Nat.Prime 43 := by norm_num
private theorem prime_47 : Nat.Prime 47 := by norm_num
private theorem prime_59 : Nat.Prime 59 := by norm_num
private theorem prime_83 : Nat.Prime 83 := by norm_num
private theorem prime_89 : Nat.Prime 89 := by norm_num
private theorem prime_97 : Nat.Prime 97 := by norm_num
private theorem prime_101 : Nat.Prime 101 := by norm_num
private theorem prime_113 : Nat.Prime 113 := by norm_num
private theorem prime_127 : Nat.Prime 127 := by norm_num
private theorem prime_131 : Nat.Prime 131 := by norm_num
private theorem prime_137 : Nat.Prime 137 := by norm_num
private theorem prime_139 : Nat.Prime 139 := by norm_num
private theorem prime_149 : Nat.Prime 149 := by norm_num
private theorem prime_157 : Nat.Prime 157 := by norm_num
private theorem prime_163 : Nat.Prime 163 := by norm_num
private theorem prime_173 : Nat.Prime 173 := by norm_num
private theorem prime_181 : Nat.Prime 181 := by norm_num
private theorem prime_199 : Nat.Prime 199 := by norm_num
private theorem prime_227 : Nat.Prime 227 := by norm_num
private theorem prime_251 : Nat.Prime 251 := by norm_num
private theorem prime_269 : Nat.Prime 269 := by norm_num
private theorem prime_271 : Nat.Prime 271 := by norm_num
private theorem prime_293 : Nat.Prime 293 := by norm_num
private theorem prime_317 : Nat.Prime 317 := by norm_num
private theorem prime_331 : Nat.Prime 331 := by norm_num
private theorem prime_419 : Nat.Prime 419 := by norm_num
private theorem prime_439 : Nat.Prime 439 := by norm_num
private theorem prime_491 : Nat.Prime 491 := by norm_num
private theorem prime_563 : Nat.Prime 563 := by norm_num
private theorem prime_569 : Nat.Prime 569 := by norm_num
private theorem prime_691 : Nat.Prime 691 := by norm_num
private theorem prime_701 : Nat.Prime 701 := by norm_num
private theorem prime_823 : Nat.Prime 823 := by norm_num
private theorem prime_827 : Nat.Prime 827 := by norm_num
private theorem prime_839 : Nat.Prime 839 := by norm_num
private theorem prime_1033 : Nat.Prime 1033 := by norm_num
private theorem prime_1153 : Nat.Prime 1153 := by norm_num
private theorem prime_1367 : Nat.Prime 1367 := by norm_num
private theorem prime_1663 : Nat.Prime 1663 := by norm_num
private theorem prime_1787 : Nat.Prime 1787 := by norm_num
private theorem prime_2617 : Nat.Prime 2617 := by norm_num
private theorem prime_2671 : Nat.Prime 2671 := by norm_num
private theorem prime_3023 : Nat.Prime 3023 := by norm_num
private theorem prime_3793 : Nat.Prime 3793 := by norm_num
private theorem prime_4139 : Nat.Prime 4139 := by norm_num
private theorem prime_4679 : Nat.Prime 4679 := by norm_num
private theorem prime_5059 : Nat.Prime 5059 := by norm_num
private theorem prime_5077 : Nat.Prime 5077 := by norm_num
private theorem prime_5821 : Nat.Prime 5821 := by norm_num
private theorem prime_6113 : Nat.Prime 6113 := by norm_num
private theorem prime_6569 : Nat.Prime 6569 := by norm_num
private theorem prime_7193 : Nat.Prime 7193 := by norm_num
private theorem prime_9923 : Nat.Prime 9923 := by norm_num
private theorem prime_14081 : Nat.Prime 14081 := by norm_num
private theorem prime_19031 : Nat.Prime 19031 := by norm_num
private theorem prime_24709 : Nat.Prime 24709 := by norm_num
private theorem prime_30697 : Nat.Prime 30697 := by norm_num
private theorem prime_34511 : Nat.Prime 34511 := by norm_num

theorem prime_of_order_factor_mem {r : ℕ × ℕ} (hr : r ∈ orderFactorPowers) :
    r.1.Prime := by
  simp only [orderFactorPowers, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_3
  · exact prime_5
  · exact prime_7
  · exact prime_11
  · exact prime_13
  · exact prime_17
  · exact prime_19
  · exact prime_23
  · exact prime_29
  · exact prime_31
  · exact prime_37
  · exact prime_41
  · exact prime_43
  · exact prime_47
  · exact prime_59
  · exact prime_83
  · exact prime_89
  · exact prime_97
  · exact prime_101
  · exact prime_113
  · exact prime_127
  · exact prime_131
  · exact prime_137
  · exact prime_139
  · exact prime_149
  · exact prime_157
  · exact prime_163
  · exact prime_173
  · exact prime_181
  · exact prime_199
  · exact prime_227
  · exact prime_251
  · exact prime_269
  · exact prime_271
  · exact prime_293
  · exact prime_317
  · exact prime_331
  · exact prime_419
  · exact prime_439
  · exact prime_491
  · exact prime_563
  · exact prime_569
  · exact prime_691
  · exact prime_701
  · exact prime_823
  · exact prime_827
  · exact prime_839
  · exact prime_1033
  · exact prime_1153
  · exact prime_1367
  · exact prime_1663
  · exact prime_1787
  · exact prime_2617
  · exact prime_2671
  · exact prime_3023
  · exact prime_3793
  · exact prime_4139
  · exact prime_4679
  · exact prime_5059
  · exact prime_5077
  · exact prime_5821
  · exact prime_6113
  · exact prime_6569
  · exact prime_7193
  · exact prime_9923
  · exact prime_14081
  · exact prime_19031
  · exact prime_24709
  · exact prime_30697
  · exact prime_34511

#print axioms prime_of_order_factor_mem

end OMA.Erdos1052Z11FarNineSeedOrderFactors
