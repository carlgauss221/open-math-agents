import Erdos1052Z11ProductTerminalRowCoverage

namespace OMA.Erdos1052Z11ProductTerminalRows3746

open OMA.Erdos1052Z11ProductTerminalChecks (ProductTerminalWeightRow checkProductTerminalRow)

open OMA.Erdos1052Z11ProductTerminalRowCoverage (product_row_covered_of_range)

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 12000

private def rowsK5J2W4598 : List ProductTerminalWeightRow := [
  ⟨4598, 391, 1086, [⟨0, 1081⟩, ⟨1082, 1086⟩]⟩,
  ⟨4599, 391, 1085, [⟨0, 1081⟩, ⟨1082, 1085⟩]⟩,
  ⟨4600, 391, 1084, [⟨0, 1081⟩, ⟨1082, 1084⟩]⟩,
  ⟨4601, 391, 1084, [⟨0, 1081⟩, ⟨1082, 1084⟩]⟩,
  ⟨4602, 392, 1084, [⟨0, 1081⟩, ⟨1082, 1084⟩]⟩,
  ⟨4603, 392, 1083, [⟨0, 1081⟩, ⟨1082, 1083⟩]⟩,
  ⟨4604, 392, 1083, [⟨0, 1081⟩, ⟨1082, 1083⟩]⟩,
  ⟨4605, 393, 1083, [⟨0, 1080⟩, ⟨1081, 1083⟩]⟩,
  ⟨4606, 393, 1081, [⟨0, 1080⟩, ⟨1081, 1081⟩]⟩,
  ⟨4607, 393, 1081, [⟨0, 1080⟩, ⟨1081, 1081⟩]⟩,
  ⟨4608, 393, 1080, [⟨0, 1080⟩]⟩,
  ⟨4609, 394, 1080, [⟨0, 1079⟩, ⟨1080, 1080⟩]⟩,
  ⟨4610, 394, 1079, [⟨0, 1079⟩]⟩,
  ⟨4611, 394, 1078, [⟨0, 1078⟩]⟩,
  ⟨4612, 395, 1078, [⟨0, 1078⟩]⟩,
  ⟨4613, 395, 1078, [⟨0, 1078⟩]⟩,
  ⟨4614, 395, 1077, [⟨0, 1077⟩]⟩,
  ⟨4615, 395, 1076, [⟨0, 1076⟩]⟩,
  ⟨4616, 396, 1076, [⟨0, 1076⟩]⟩,
  ⟨4617, 396, 1075, [⟨0, 1075⟩]⟩,
  ⟨4618, 396, 1074, [⟨0, 1074⟩]⟩,
  ⟨4619, 397, 1073, [⟨0, 1073⟩]⟩,
  ⟨4620, 397, 1073, [⟨0, 1073⟩]⟩,
  ⟨4621, 397, 1072, [⟨0, 1072⟩]⟩,
  ⟨4622, 398, 1072, [⟨0, 1072⟩]⟩,
  ⟨4623, 398, 1071, [⟨0, 1071⟩]⟩,
  ⟨4624, 398, 1071, [⟨0, 1071⟩]⟩,
  ⟨4625, 398, 1070, [⟨0, 1070⟩]⟩,
  ⟨4626, 399, 1070, [⟨0, 1070⟩]⟩,
  ⟨4627, 399, 1069, [⟨0, 1069⟩]⟩,
  ⟨4628, 399, 1069, [⟨0, 1069⟩]⟩,
  ⟨4629, 400, 1068, [⟨0, 1068⟩]⟩,
  ⟨4630, 400, 1068, [⟨0, 1068⟩]⟩,
  ⟨4631, 400, 1068, [⟨0, 1068⟩]⟩,
  ⟨4632, 400, 1066, [⟨0, 1066⟩]⟩,
  ⟨4633, 401, 1066, [⟨0, 1066⟩]⟩
]

private theorem rowsK5J2W4598_checked :
    rowsK5J2W4598.all (checkProductTerminalRow 3746 5 2) = true := by
  decide +kernel

private theorem rowsK5J2W4598_indices :
    rowsK5J2W4598.map ProductTerminalWeightRow.weight = List.range' 4598 36 := by
  decide +kernel

private theorem rows_k5_j2_w4598_covered {w : ℕ} (hwLo : 4598 ≤ w) (hwHi : w < 4634) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 3746 5 2 row = true := by
  exact product_row_covered_of_range rowsK5J2W4598_checked rowsK5J2W4598_indices hwLo hwHi

private def rowsK5J2W4634 : List ProductTerminalWeightRow := [
  ⟨4634, 401, 1066, [⟨0, 1066⟩]⟩,
  ⟨4635, 401, 1065, [⟨0, 1065⟩]⟩,
  ⟨4636, 402, 1064, [⟨0, 1064⟩]⟩,
  ⟨4637, 402, 1064, [⟨0, 1064⟩]⟩,
  ⟨4638, 402, 1063, [⟨0, 1063⟩]⟩,
  ⟨4639, 402, 1062, [⟨0, 1062⟩]⟩,
  ⟨4640, 403, 1062, [⟨0, 1062⟩]⟩,
  ⟨4641, 403, 1062, [⟨0, 1062⟩]⟩,
  ⟨4642, 403, 1060, [⟨0, 1060⟩]⟩,
  ⟨4643, 404, 1060, [⟨0, 1060⟩]⟩,
  ⟨4644, 404, 1060, [⟨0, 1060⟩]⟩,
  ⟨4645, 404, 1059, [⟨0, 1059⟩]⟩,
  ⟨4646, 404, 1058, [⟨0, 1058⟩]⟩,
  ⟨4647, 405, 1057, [⟨0, 1057⟩]⟩,
  ⟨4648, 405, 1057, [⟨0, 1057⟩]⟩,
  ⟨4649, 405, 1057, [⟨0, 1057⟩]⟩,
  ⟨4650, 406, 1056, [⟨0, 1056⟩]⟩,
  ⟨4651, 406, 1056, [⟨0, 1056⟩]⟩,
  ⟨4652, 406, 1056, [⟨0, 1056⟩]⟩,
  ⟨4653, 406, 1054, [⟨0, 1054⟩]⟩,
  ⟨4654, 407, 1053, [⟨0, 1053⟩]⟩,
  ⟨4655, 407, 1053, [⟨0, 1053⟩]⟩,
  ⟨4656, 407, 1052, [⟨0, 1052⟩]⟩,
  ⟨4657, 408, 1051, [⟨0, 1051⟩]⟩,
  ⟨4658, 408, 1051, [⟨0, 1051⟩]⟩,
  ⟨4659, 408, 1050, [⟨0, 1050⟩]⟩,
  ⟨4660, 409, 1050, [⟨0, 1050⟩]⟩,
  ⟨4661, 409, 1049, [⟨0, 1049⟩]⟩,
  ⟨4662, 409, 1049, [⟨0, 1049⟩]⟩,
  ⟨4663, 409, 1048, [⟨0, 1048⟩]⟩,
  ⟨4664, 410, 1048, [⟨0, 1048⟩]⟩,
  ⟨4665, 410, 1047, [⟨0, 1047⟩]⟩,
  ⟨4666, 410, 1046, [⟨0, 1046⟩]⟩,
  ⟨4667, 411, 1046, [⟨0, 1046⟩]⟩,
  ⟨4668, 411, 1046, [⟨0, 1046⟩]⟩,
  ⟨4669, 411, 1045, [⟨0, 1045⟩]⟩
]

private theorem rowsK5J2W4634_checked :
    rowsK5J2W4634.all (checkProductTerminalRow 3746 5 2) = true := by
  decide +kernel

private theorem rowsK5J2W4634_indices :
    rowsK5J2W4634.map ProductTerminalWeightRow.weight = List.range' 4634 36 := by
  decide +kernel

private theorem rows_k5_j2_w4634_covered {w : ℕ} (hwLo : 4634 ≤ w) (hwHi : w < 4670) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 3746 5 2 row = true := by
  exact product_row_covered_of_range rowsK5J2W4634_checked rowsK5J2W4634_indices hwLo hwHi

private def rowsK5J2W4670 : List ProductTerminalWeightRow := [
  ⟨4670, 411, 1044, [⟨0, 1044⟩]⟩,
  ⟨4671, 412, 1044, [⟨0, 1044⟩]⟩,
  ⟨4672, 412, 1044, [⟨0, 1044⟩]⟩,
  ⟨4673, 412, 1043, [⟨0, 1043⟩]⟩,
  ⟨4674, 413, 1043, [⟨0, 1043⟩]⟩,
  ⟨4675, 413, 1041, [⟨0, 1041⟩]⟩,
  ⟨4676, 413, 1041, [⟨0, 1041⟩]⟩,
  ⟨4677, 413, 1040, [⟨0, 1040⟩]⟩,
  ⟨4678, 414, 1040, [⟨0, 1040⟩]⟩,
  ⟨4679, 414, 1039, [⟨0, 1039⟩]⟩,
  ⟨4680, 414, 1038, [⟨0, 1038⟩]⟩,
  ⟨4681, 415, 1038, [⟨0, 1038⟩]⟩,
  ⟨4682, 415, 1037, [⟨0, 1037⟩]⟩,
  ⟨4683, 415, 1037, [⟨0, 1037⟩]⟩,
  ⟨4684, 415, 1036, [⟨0, 1036⟩]⟩,
  ⟨4685, 416, 1036, [⟨0, 1036⟩]⟩,
  ⟨4686, 416, 1035, [⟨0, 1035⟩]⟩,
  ⟨4687, 416, 1034, [⟨0, 1034⟩]⟩,
  ⟨4688, 417, 1034, [⟨0, 1034⟩]⟩,
  ⟨4689, 417, 1033, [⟨0, 1033⟩]⟩,
  ⟨4690, 417, 1033, [⟨0, 1033⟩]⟩,
  ⟨4691, 417, 1033, [⟨0, 1033⟩]⟩,
  ⟨4692, 418, 1032, [⟨0, 1032⟩]⟩,
  ⟨4693, 418, 1032, [⟨0, 1032⟩]⟩,
  ⟨4694, 418, 1030, [⟨0, 1030⟩]⟩,
  ⟨4695, 419, 1030, [⟨0, 1030⟩]⟩,
  ⟨4696, 419, 1030, [⟨0, 1030⟩]⟩,
  ⟨4697, 419, 1029, [⟨0, 1029⟩]⟩,
  ⟨4698, 419, 1029, [⟨0, 1029⟩]⟩,
  ⟨4699, 420, 1029, [⟨0, 1029⟩]⟩,
  ⟨4700, 420, 1027, [⟨0, 1027⟩]⟩,
  ⟨4701, 420, 1027, [⟨0, 1027⟩]⟩,
  ⟨4702, 421, 1026, [⟨0, 1026⟩]⟩,
  ⟨4703, 421, 1025, [⟨0, 1025⟩]⟩,
  ⟨4704, 421, 1025, [⟨0, 1025⟩]⟩,
  ⟨4705, 422, 1024, [⟨0, 1024⟩]⟩
]

private theorem rowsK5J2W4670_checked :
    rowsK5J2W4670.all (checkProductTerminalRow 3746 5 2) = true := by
  decide +kernel

private theorem rowsK5J2W4670_indices :
    rowsK5J2W4670.map ProductTerminalWeightRow.weight = List.range' 4670 36 := by
  decide +kernel

private theorem rows_k5_j2_w4670_covered {w : ℕ} (hwLo : 4670 ≤ w) (hwHi : w < 4706) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 3746 5 2 row = true := by
  exact product_row_covered_of_range rowsK5J2W4670_checked rowsK5J2W4670_indices hwLo hwHi

private def rowsK5J2W4706 : List ProductTerminalWeightRow := [
  ⟨4706, 422, 1024, [⟨0, 1024⟩]⟩,
  ⟨4707, 422, 1023, [⟨0, 1023⟩]⟩,
  ⟨4708, 422, 1022, [⟨0, 1022⟩]⟩,
  ⟨4709, 423, 1022, [⟨0, 1022⟩]⟩,
  ⟨4710, 423, 1021, [⟨0, 1021⟩]⟩,
  ⟨4711, 423, 1021, [⟨0, 1021⟩]⟩,
  ⟨4712, 424, 1020, [⟨0, 1020⟩]⟩,
  ⟨4713, 424, 1019, [⟨0, 1019⟩]⟩,
  ⟨4714, 424, 1019, [⟨0, 1019⟩]⟩,
  ⟨4715, 424, 1018, [⟨0, 1018⟩]⟩,
  ⟨4716, 425, 1017, [⟨0, 1017⟩]⟩,
  ⟨4717, 425, 1017, [⟨0, 1017⟩]⟩,
  ⟨4718, 425, 1017, [⟨0, 1017⟩]⟩,
  ⟨4719, 426, 1016, [⟨0, 1016⟩]⟩,
  ⟨4720, 426, 1016, [⟨0, 1016⟩]⟩,
  ⟨4721, 426, 1016, [⟨0, 1016⟩]⟩,
  ⟨4722, 426, 1014, [⟨0, 1014⟩]⟩,
  ⟨4723, 427, 1013, [⟨0, 1013⟩]⟩,
  ⟨4724, 427, 1013, [⟨0, 1013⟩]⟩,
  ⟨4725, 427, 1012, [⟨0, 1012⟩]⟩,
  ⟨4726, 428, 1012, [⟨0, 1012⟩]⟩,
  ⟨4727, 428, 1011, [⟨0, 1011⟩]⟩,
  ⟨4728, 428, 1011, [⟨0, 1011⟩]⟩,
  ⟨4729, 428, 1010, [⟨0, 1010⟩]⟩,
  ⟨4730, 429, 1010, [⟨0, 1010⟩]⟩,
  ⟨4731, 429, 1009, [⟨0, 1009⟩]⟩,
  ⟨4732, 429, 1008, [⟨0, 1008⟩]⟩,
  ⟨4733, 430, 1008, [⟨0, 1008⟩]⟩,
  ⟨4734, 430, 1007, [⟨0, 1007⟩]⟩,
  ⟨4735, 430, 1006, [⟨0, 1006⟩]⟩,
  ⟨4736, 430, 1006, [⟨0, 1006⟩]⟩,
  ⟨4737, 431, 1005, [⟨0, 1005⟩]⟩,
  ⟨4738, 431, 1005, [⟨0, 1005⟩]⟩,
  ⟨4739, 431, 1004, [⟨0, 1004⟩]⟩,
  ⟨4740, 432, 1004, [⟨0, 1004⟩]⟩,
  ⟨4741, 432, 1003, [⟨0, 1003⟩]⟩
]

private theorem rowsK5J2W4706_checked :
    rowsK5J2W4706.all (checkProductTerminalRow 3746 5 2) = true := by
  decide +kernel

private theorem rowsK5J2W4706_indices :
    rowsK5J2W4706.map ProductTerminalWeightRow.weight = List.range' 4706 36 := by
  decide +kernel

private theorem rows_k5_j2_w4706_covered {w : ℕ} (hwLo : 4706 ≤ w) (hwHi : w < 4742) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 3746 5 2 row = true := by
  exact product_row_covered_of_range rowsK5J2W4706_checked rowsK5J2W4706_indices hwLo hwHi

private def rowsK5J2W4742 : List ProductTerminalWeightRow := [
  ⟨4742, 432, 1002, [⟨0, 1002⟩]⟩,
  ⟨4743, 432, 1002, [⟨0, 1002⟩]⟩,
  ⟨4744, 433, 1001, [⟨0, 1001⟩]⟩,
  ⟨4745, 433, 1001, [⟨0, 1001⟩]⟩,
  ⟨4746, 433, 1000, [⟨0, 1000⟩]⟩,
  ⟨4747, 434, 999, [⟨0, 999⟩]⟩,
  ⟨4748, 434, 999, [⟨0, 999⟩]⟩,
  ⟨4749, 434, 999, [⟨0, 999⟩]⟩,
  ⟨4750, 435, 998, [⟨0, 998⟩]⟩,
  ⟨4751, 435, 997, [⟨0, 997⟩]⟩,
  ⟨4752, 435, 997, [⟨0, 997⟩]⟩,
  ⟨4753, 435, 996, [⟨0, 996⟩]⟩,
  ⟨4754, 436, 995, [⟨0, 995⟩]⟩,
  ⟨4755, 436, 995, [⟨0, 995⟩]⟩,
  ⟨4756, 436, 994, [⟨0, 994⟩]⟩,
  ⟨4757, 437, 994, [⟨0, 994⟩]⟩,
  ⟨4758, 437, 994, [⟨0, 994⟩]⟩,
  ⟨4759, 437, 993, [⟨0, 993⟩]⟩,
  ⟨4760, 437, 993, [⟨0, 993⟩]⟩,
  ⟨4761, 438, 992, [⟨0, 992⟩]⟩,
  ⟨4762, 438, 991, [⟨0, 991⟩]⟩,
  ⟨4763, 438, 991, [⟨0, 991⟩]⟩,
  ⟨4764, 439, 990, [⟨0, 990⟩]⟩,
  ⟨4765, 439, 989, [⟨0, 989⟩]⟩,
  ⟨4766, 439, 989, [⟨0, 989⟩]⟩,
  ⟨4767, 439, 988, [⟨0, 988⟩]⟩,
  ⟨4768, 440, 987, [⟨0, 987⟩]⟩,
  ⟨4769, 440, 987, [⟨0, 987⟩]⟩,
  ⟨4770, 440, 986, [⟨0, 986⟩]⟩,
  ⟨4771, 441, 986, [⟨0, 986⟩]⟩,
  ⟨4772, 441, 985, [⟨0, 985⟩]⟩,
  ⟨4773, 441, 984, [⟨0, 984⟩]⟩,
  ⟨4774, 441, 984, [⟨0, 984⟩]⟩,
  ⟨4775, 442, 984, [⟨0, 984⟩]⟩,
  ⟨4776, 442, 983, [⟨0, 983⟩]⟩,
  ⟨4777, 442, 982, [⟨0, 982⟩]⟩
]

private theorem rowsK5J2W4742_checked :
    rowsK5J2W4742.all (checkProductTerminalRow 3746 5 2) = true := by
  decide +kernel

private theorem rowsK5J2W4742_indices :
    rowsK5J2W4742.map ProductTerminalWeightRow.weight = List.range' 4742 36 := by
  decide +kernel

private theorem rows_k5_j2_w4742_covered {w : ℕ} (hwLo : 4742 ≤ w) (hwHi : w < 4778) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 3746 5 2 row = true := by
  exact product_row_covered_of_range rowsK5J2W4742_checked rowsK5J2W4742_indices hwLo hwHi

private def rowsK5J2W4778 : List ProductTerminalWeightRow := [
  ⟨4778, 443, 982, [⟨0, 982⟩]⟩,
  ⟨4779, 443, 981, [⟨0, 981⟩]⟩,
  ⟨4780, 443, 980, [⟨0, 980⟩]⟩,
  ⟨4781, 443, 980, [⟨0, 980⟩]⟩,
  ⟨4782, 444, 979, [⟨0, 979⟩]⟩,
  ⟨4783, 444, 979, [⟨0, 979⟩]⟩,
  ⟨4784, 444, 978, [⟨0, 978⟩]⟩,
  ⟨4785, 445, 978, [⟨0, 978⟩]⟩,
  ⟨4786, 445, 977, [⟨0, 977⟩]⟩,
  ⟨4787, 445, 977, [⟨0, 977⟩]⟩,
  ⟨4788, 446, 976, [⟨0, 976⟩]⟩,
  ⟨4789, 446, 975, [⟨0, 975⟩]⟩,
  ⟨4790, 446, 975, [⟨0, 975⟩]⟩,
  ⟨4791, 446, 975, [⟨0, 975⟩]⟩,
  ⟨4792, 447, 974, [⟨0, 974⟩]⟩,
  ⟨4793, 447, 974, [⟨0, 974⟩]⟩,
  ⟨4794, 447, 974, [⟨0, 974⟩]⟩,
  ⟨4795, 448, 974, [⟨0, 974⟩]⟩,
  ⟨4796, 448, 971, [⟨0, 971⟩]⟩,
  ⟨4797, 448, 971, [⟨0, 971⟩]⟩,
  ⟨4798, 448, 970, [⟨0, 970⟩]⟩,
  ⟨4799, 449, 969, [⟨0, 969⟩]⟩,
  ⟨4800, 449, 969, [⟨0, 969⟩]⟩,
  ⟨4801, 449, 968, [⟨0, 968⟩]⟩,
  ⟨4802, 450, 968, [⟨0, 968⟩]⟩,
  ⟨4803, 450, 967, [⟨0, 967⟩]⟩,
  ⟨4804, 450, 967, [⟨0, 967⟩]⟩,
  ⟨4805, 450, 966, [⟨0, 966⟩]⟩,
  ⟨4806, 451, 965, [⟨0, 965⟩]⟩,
  ⟨4807, 451, 965, [⟨0, 965⟩]⟩,
  ⟨4808, 451, 964, [⟨0, 964⟩]⟩,
  ⟨4809, 452, 964, [⟨0, 964⟩]⟩,
  ⟨4810, 452, 963, [⟨0, 963⟩]⟩,
  ⟨4811, 452, 963, [⟨0, 963⟩]⟩,
  ⟨4812, 452, 963, [⟨0, 963⟩]⟩,
  ⟨4813, 453, 963, [⟨0, 963⟩]⟩
]

private theorem rowsK5J2W4778_checked :
    rowsK5J2W4778.all (checkProductTerminalRow 3746 5 2) = true := by
  decide +kernel

private theorem rowsK5J2W4778_indices :
    rowsK5J2W4778.map ProductTerminalWeightRow.weight = List.range' 4778 36 := by
  decide +kernel

private theorem rows_k5_j2_w4778_covered {w : ℕ} (hwLo : 4778 ≤ w) (hwHi : w < 4814) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 3746 5 2 row = true := by
  exact product_row_covered_of_range rowsK5J2W4778_checked rowsK5J2W4778_indices hwLo hwHi

private def rowsK5J2W4814 : List ProductTerminalWeightRow := [
  ⟨4814, 453, 962, [⟨0, 962⟩]⟩,
  ⟨4815, 453, 962, [⟨0, 962⟩]⟩,
  ⟨4816, 454, 962, [⟨0, 962⟩]⟩,
  ⟨4817, 454, 959, [⟨0, 959⟩]⟩,
  ⟨4818, 454, 958, [⟨0, 958⟩]⟩,
  ⟨4819, 454, 958, [⟨0, 958⟩]⟩,
  ⟨4820, 455, 957, [⟨0, 957⟩]⟩,
  ⟨4821, 455, 957, [⟨0, 957⟩]⟩,
  ⟨4822, 455, 956, [⟨0, 956⟩]⟩,
  ⟨4823, 456, 956, [⟨0, 956⟩]⟩,
  ⟨4824, 456, 955, [⟨0, 955⟩]⟩,
  ⟨4825, 456, 955, [⟨0, 955⟩]⟩,
  ⟨4826, 456, 955, [⟨0, 955⟩]⟩,
  ⟨4827, 457, 954, [⟨0, 954⟩]⟩,
  ⟨4828, 457, 953, [⟨0, 953⟩]⟩,
  ⟨4829, 457, 952, [⟨0, 952⟩]⟩,
  ⟨4830, 458, 952, [⟨0, 952⟩]⟩,
  ⟨4831, 458, 951, [⟨0, 951⟩]⟩,
  ⟨4832, 458, 951, [⟨0, 951⟩]⟩,
  ⟨4833, 459, 950, [⟨0, 950⟩]⟩,
  ⟨4834, 459, 949, [⟨0, 949⟩]⟩,
  ⟨4835, 459, 949, [⟨0, 949⟩]⟩,
  ⟨4836, 459, 948, [⟨0, 948⟩]⟩,
  ⟨4837, 460, 947, [⟨0, 947⟩]⟩,
  ⟨4838, 460, 947, [⟨0, 947⟩]⟩,
  ⟨4839, 460, 947, [⟨0, 947⟩]⟩,
  ⟨4840, 461, 946, [⟨0, 946⟩]⟩,
  ⟨4841, 461, 946, [⟨0, 946⟩]⟩,
  ⟨4842, 461, 945, [⟨0, 945⟩]⟩,
  ⟨4843, 461, 944, [⟨0, 944⟩]⟩,
  ⟨4844, 462, 943, [⟨0, 943⟩]⟩,
  ⟨4845, 462, 943, [⟨0, 943⟩]⟩,
  ⟨4846, 462, 942, [⟨0, 942⟩]⟩,
  ⟨4847, 463, 942, [⟨0, 942⟩]⟩,
  ⟨4848, 463, 942, [⟨0, 942⟩]⟩,
  ⟨4849, 463, 941, [⟨0, 941⟩]⟩
]

private theorem rowsK5J2W4814_checked :
    rowsK5J2W4814.all (checkProductTerminalRow 3746 5 2) = true := by
  decide +kernel

private theorem rowsK5J2W4814_indices :
    rowsK5J2W4814.map ProductTerminalWeightRow.weight = List.range' 4814 36 := by
  decide +kernel

private theorem rows_k5_j2_w4814_covered {w : ℕ} (hwLo : 4814 ≤ w) (hwHi : w < 4850) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 3746 5 2 row = true := by
  exact product_row_covered_of_range rowsK5J2W4814_checked rowsK5J2W4814_indices hwLo hwHi

private def rowsK5J2W4850 : List ProductTerminalWeightRow := [
  ⟨4850, 463, 940, [⟨0, 940⟩]⟩,
  ⟨4851, 464, 940, [⟨0, 940⟩]⟩,
  ⟨4852, 464, 939, [⟨0, 939⟩]⟩,
  ⟨4853, 464, 939, [⟨0, 939⟩]⟩,
  ⟨4854, 465, 938, [⟨0, 938⟩]⟩,
  ⟨4855, 465, 937, [⟨0, 937⟩]⟩,
  ⟨4856, 465, 937, [⟨0, 937⟩]⟩,
  ⟨4857, 465, 936, [⟨0, 936⟩]⟩,
  ⟨4858, 466, 936, [⟨0, 936⟩]⟩,
  ⟨4859, 466, 935, [⟨0, 935⟩]⟩,
  ⟨4860, 466, 935, [⟨0, 935⟩]⟩,
  ⟨4861, 467, 934, [⟨0, 934⟩]⟩,
  ⟨4862, 467, 933, [⟨0, 933⟩]⟩,
  ⟨4863, 467, 933, [⟨0, 933⟩]⟩,
  ⟨4864, 467, 933, [⟨0, 933⟩]⟩,
  ⟨4865, 468, 932, [⟨0, 932⟩]⟩,
  ⟨4866, 468, 931, [⟨0, 931⟩]⟩,
  ⟨4867, 468, 930, [⟨0, 930⟩]⟩,
  ⟨4868, 469, 930, [⟨0, 930⟩]⟩,
  ⟨4869, 469, 929, [⟨0, 929⟩]⟩,
  ⟨4870, 469, 928, [⟨0, 928⟩]⟩,
  ⟨4871, 469, 928, [⟨0, 928⟩]⟩,
  ⟨4872, 470, 927, [⟨0, 927⟩]⟩,
  ⟨4873, 470, 927, [⟨0, 927⟩]⟩,
  ⟨4874, 470, 926, [⟨0, 926⟩]⟩,
  ⟨4875, 471, 926, [⟨0, 926⟩]⟩,
  ⟨4876, 471, 925, [⟨0, 925⟩]⟩,
  ⟨4877, 471, 924, [⟨0, 924⟩]⟩,
  ⟨4878, 472, 924, [⟨0, 924⟩]⟩,
  ⟨4879, 472, 923, [⟨0, 923⟩]⟩,
  ⟨4880, 472, 923, [⟨0, 923⟩]⟩,
  ⟨4881, 472, 922, [⟨0, 922⟩]⟩,
  ⟨4882, 473, 922, [⟨0, 922⟩]⟩,
  ⟨4883, 473, 922, [⟨0, 922⟩]⟩,
  ⟨4884, 473, 921, [⟨0, 921⟩]⟩,
  ⟨4885, 474, 921, [⟨0, 921⟩]⟩
]

private theorem rowsK5J2W4850_checked :
    rowsK5J2W4850.all (checkProductTerminalRow 3746 5 2) = true := by
  decide +kernel

private theorem rowsK5J2W4850_indices :
    rowsK5J2W4850.map ProductTerminalWeightRow.weight = List.range' 4850 36 := by
  decide +kernel

private theorem rows_k5_j2_w4850_covered {w : ℕ} (hwLo : 4850 ≤ w) (hwHi : w < 4886) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 3746 5 2 row = true := by
  exact product_row_covered_of_range rowsK5J2W4850_checked rowsK5J2W4850_indices hwLo hwHi

private def rowsK5J2W4886 : List ProductTerminalWeightRow := [
  ⟨4886, 474, 919, [⟨0, 919⟩]⟩,
  ⟨4887, 474, 919, [⟨0, 919⟩]⟩,
  ⟨4888, 474, 918, [⟨0, 918⟩]⟩,
  ⟨4889, 475, 917, [⟨0, 917⟩]⟩,
  ⟨4890, 475, 917, [⟨0, 917⟩]⟩,
  ⟨4891, 475, 916, [⟨0, 916⟩]⟩,
  ⟨4892, 476, 916, [⟨0, 916⟩]⟩,
  ⟨4893, 476, 915, [⟨0, 915⟩]⟩,
  ⟨4894, 476, 914, [⟨0, 914⟩]⟩,
  ⟨4895, 476, 914, [⟨0, 914⟩]⟩,
  ⟨4896, 477, 913, [⟨0, 913⟩]⟩,
  ⟨4897, 477, 913, [⟨0, 913⟩]⟩,
  ⟨4898, 477, 912, [⟨0, 912⟩]⟩,
  ⟨4899, 478, 912, [⟨0, 912⟩]⟩,
  ⟨4900, 478, 911, [⟨0, 911⟩]⟩,
  ⟨4901, 478, 911, [⟨0, 911⟩]⟩,
  ⟨4902, 478, 910, [⟨0, 910⟩]⟩,
  ⟨4903, 479, 910, [⟨0, 910⟩]⟩,
  ⟨4904, 479, 909, [⟨0, 909⟩]⟩,
  ⟨4905, 479, 908, [⟨0, 908⟩]⟩,
  ⟨4906, 480, 908, [⟨0, 908⟩]⟩,
  ⟨4907, 480, 907, [⟨0, 907⟩]⟩,
  ⟨4908, 480, 906, [⟨0, 906⟩]⟩,
  ⟨4909, 480, 906, [⟨0, 906⟩]⟩,
  ⟨4910, 481, 905, [⟨0, 905⟩]⟩,
  ⟨4911, 481, 905, [⟨0, 905⟩]⟩,
  ⟨4912, 481, 904, [⟨0, 904⟩]⟩,
  ⟨4913, 482, 904, [⟨0, 904⟩]⟩,
  ⟨4914, 482, 903, [⟨0, 903⟩]⟩,
  ⟨4915, 482, 902, [⟨0, 902⟩]⟩,
  ⟨4916, 483, 902, [⟨0, 902⟩]⟩,
  ⟨4917, 483, 901, [⟨0, 901⟩]⟩,
  ⟨4918, 483, 901, [⟨0, 901⟩]⟩,
  ⟨4919, 483, 901, [⟨0, 901⟩]⟩,
  ⟨4920, 484, 901, [⟨0, 901⟩]⟩,
  ⟨4921, 484, 899, [⟨0, 899⟩]⟩
]

private theorem rowsK5J2W4886_checked :
    rowsK5J2W4886.all (checkProductTerminalRow 3746 5 2) = true := by
  decide +kernel

private theorem rowsK5J2W4886_indices :
    rowsK5J2W4886.map ProductTerminalWeightRow.weight = List.range' 4886 36 := by
  decide +kernel

private theorem rows_k5_j2_w4886_covered {w : ℕ} (hwLo : 4886 ≤ w) (hwHi : w < 4922) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 3746 5 2 row = true := by
  exact product_row_covered_of_range rowsK5J2W4886_checked rowsK5J2W4886_indices hwLo hwHi

private def rowsK5J2W4922 : List ProductTerminalWeightRow := [
  ⟨4922, 484, 899, [⟨0, 899⟩]⟩,
  ⟨4923, 485, 898, [⟨0, 898⟩]⟩,
  ⟨4924, 485, 897, [⟨0, 897⟩]⟩,
  ⟨4925, 485, 897, [⟨0, 897⟩]⟩,
  ⟨4926, 485, 897, [⟨0, 897⟩]⟩,
  ⟨4927, 486, 896, [⟨0, 896⟩]⟩,
  ⟨4928, 486, 895, [⟨0, 895⟩]⟩,
  ⟨4929, 486, 894, [⟨0, 894⟩]⟩,
  ⟨4930, 487, 894, [⟨0, 894⟩]⟩,
  ⟨4931, 487, 893, [⟨0, 893⟩]⟩,
  ⟨4932, 487, 892, [⟨0, 892⟩]⟩,
  ⟨4933, 487, 892, [⟨0, 892⟩]⟩,
  ⟨4934, 487, 891, [⟨0, 891⟩]⟩
]

private theorem rowsK5J2W4922_checked :
    rowsK5J2W4922.all (checkProductTerminalRow 3746 5 2) = true := by
  decide +kernel

private theorem rowsK5J2W4922_indices :
    rowsK5J2W4922.map ProductTerminalWeightRow.weight = List.range' 4922 13 := by
  decide +kernel

private theorem rows_k5_j2_w4922_covered {w : ℕ} (hwLo : 4922 ≤ w) (hwHi : w < 4935) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 3746 5 2 row = true := by
  exact product_row_covered_of_range rowsK5J2W4922_checked rowsK5J2W4922_indices hwLo hwHi

theorem product_rows_k5_j2_covered3746 {w : ℕ} (hwLo : 4598 ≤ w) (hwHi : w < 4935) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 3746 5 2 row = true := by
  by_cases hBefore4634 : w < 4634
  · exact rows_k5_j2_w4598_covered hwLo hBefore4634
  by_cases hBefore4670 : w < 4670
  · exact rows_k5_j2_w4634_covered (Nat.le_of_not_gt hBefore4634) hBefore4670
  by_cases hBefore4706 : w < 4706
  · exact rows_k5_j2_w4670_covered (Nat.le_of_not_gt hBefore4670) hBefore4706
  by_cases hBefore4742 : w < 4742
  · exact rows_k5_j2_w4706_covered (Nat.le_of_not_gt hBefore4706) hBefore4742
  by_cases hBefore4778 : w < 4778
  · exact rows_k5_j2_w4742_covered (Nat.le_of_not_gt hBefore4742) hBefore4778
  by_cases hBefore4814 : w < 4814
  · exact rows_k5_j2_w4778_covered (Nat.le_of_not_gt hBefore4778) hBefore4814
  by_cases hBefore4850 : w < 4850
  · exact rows_k5_j2_w4814_covered (Nat.le_of_not_gt hBefore4814) hBefore4850
  by_cases hBefore4886 : w < 4886
  · exact rows_k5_j2_w4850_covered (Nat.le_of_not_gt hBefore4850) hBefore4886
  by_cases hBefore4922 : w < 4922
  · exact rows_k5_j2_w4886_covered (Nat.le_of_not_gt hBefore4886) hBefore4922
  exact rows_k5_j2_w4922_covered (Nat.le_of_not_gt hBefore4922) hwHi

private def rowsK5J3W4598 : List ProductTerminalWeightRow := [
  ⟨4598, 391, 1086, [⟨0, 1080⟩, ⟨1081, 1086⟩]⟩,
  ⟨4599, 391, 1085, [⟨0, 1080⟩, ⟨1081, 1085⟩]⟩,
  ⟨4600, 391, 1084, [⟨0, 1080⟩, ⟨1081, 1084⟩]⟩,
  ⟨4601, 391, 1084, [⟨0, 1080⟩, ⟨1081, 1084⟩]⟩,
  ⟨4602, 392, 1084, [⟨0, 1080⟩, ⟨1081, 1084⟩]⟩,
  ⟨4603, 392, 1083, [⟨0, 1080⟩, ⟨1081, 1083⟩]⟩,
  ⟨4604, 392, 1083, [⟨0, 1080⟩, ⟨1081, 1083⟩]⟩,
  ⟨4605, 393, 1083, [⟨0, 1079⟩, ⟨1080, 1083⟩]⟩,
  ⟨4606, 393, 1081, [⟨0, 1079⟩, ⟨1080, 1081⟩]⟩,
  ⟨4607, 393, 1081, [⟨0, 1079⟩, ⟨1080, 1081⟩]⟩,
  ⟨4608, 393, 1080, [⟨0, 1079⟩, ⟨1080, 1080⟩]⟩,
  ⟨4609, 394, 1080, [⟨0, 1078⟩, ⟨1079, 1080⟩]⟩,
  ⟨4610, 394, 1079, [⟨0, 1078⟩, ⟨1079, 1079⟩]⟩,
  ⟨4611, 394, 1078, [⟨0, 1078⟩]⟩,
  ⟨4612, 395, 1078, [⟨0, 1078⟩]⟩,
  ⟨4613, 395, 1078, [⟨0, 1078⟩]⟩,
  ⟨4614, 395, 1077, [⟨0, 1077⟩]⟩,
  ⟨4615, 395, 1076, [⟨0, 1076⟩]⟩,
  ⟨4616, 396, 1076, [⟨0, 1076⟩]⟩,
  ⟨4617, 396, 1075, [⟨0, 1075⟩]⟩,
  ⟨4618, 396, 1074, [⟨0, 1074⟩]⟩,
  ⟨4619, 397, 1073, [⟨0, 1073⟩]⟩,
  ⟨4620, 397, 1073, [⟨0, 1073⟩]⟩,
  ⟨4621, 397, 1072, [⟨0, 1072⟩]⟩,
  ⟨4622, 398, 1072, [⟨0, 1072⟩]⟩,
  ⟨4623, 398, 1071, [⟨0, 1071⟩]⟩,
  ⟨4624, 398, 1071, [⟨0, 1071⟩]⟩,
  ⟨4625, 398, 1070, [⟨0, 1070⟩]⟩,
  ⟨4626, 399, 1070, [⟨0, 1070⟩]⟩,
  ⟨4627, 399, 1069, [⟨0, 1069⟩]⟩,
  ⟨4628, 399, 1069, [⟨0, 1069⟩]⟩,
  ⟨4629, 400, 1068, [⟨0, 1068⟩]⟩,
  ⟨4630, 400, 1068, [⟨0, 1068⟩]⟩,
  ⟨4631, 400, 1068, [⟨0, 1068⟩]⟩,
  ⟨4632, 400, 1066, [⟨0, 1066⟩]⟩,
  ⟨4633, 401, 1066, [⟨0, 1066⟩]⟩
]

private theorem rowsK5J3W4598_checked :
    rowsK5J3W4598.all (checkProductTerminalRow 3746 5 3) = true := by
  decide +kernel

private theorem rowsK5J3W4598_indices :
    rowsK5J3W4598.map ProductTerminalWeightRow.weight = List.range' 4598 36 := by
  decide +kernel

private theorem rows_k5_j3_w4598_covered {w : ℕ} (hwLo : 4598 ≤ w) (hwHi : w < 4634) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 3746 5 3 row = true := by
  exact product_row_covered_of_range rowsK5J3W4598_checked rowsK5J3W4598_indices hwLo hwHi

private def rowsK5J3W4634 : List ProductTerminalWeightRow := [
  ⟨4634, 401, 1066, [⟨0, 1066⟩]⟩,
  ⟨4635, 401, 1065, [⟨0, 1065⟩]⟩,
  ⟨4636, 402, 1064, [⟨0, 1064⟩]⟩,
  ⟨4637, 402, 1064, [⟨0, 1064⟩]⟩,
  ⟨4638, 402, 1063, [⟨0, 1063⟩]⟩,
  ⟨4639, 402, 1062, [⟨0, 1062⟩]⟩,
  ⟨4640, 403, 1062, [⟨0, 1062⟩]⟩,
  ⟨4641, 403, 1062, [⟨0, 1062⟩]⟩,
  ⟨4642, 403, 1060, [⟨0, 1060⟩]⟩,
  ⟨4643, 404, 1060, [⟨0, 1060⟩]⟩,
  ⟨4644, 404, 1060, [⟨0, 1060⟩]⟩,
  ⟨4645, 404, 1059, [⟨0, 1059⟩]⟩,
  ⟨4646, 404, 1058, [⟨0, 1058⟩]⟩,
  ⟨4647, 405, 1057, [⟨0, 1057⟩]⟩,
  ⟨4648, 405, 1057, [⟨0, 1057⟩]⟩,
  ⟨4649, 405, 1057, [⟨0, 1057⟩]⟩,
  ⟨4650, 406, 1056, [⟨0, 1056⟩]⟩,
  ⟨4651, 406, 1056, [⟨0, 1056⟩]⟩,
  ⟨4652, 406, 1056, [⟨0, 1056⟩]⟩,
  ⟨4653, 406, 1054, [⟨0, 1054⟩]⟩,
  ⟨4654, 407, 1053, [⟨0, 1053⟩]⟩,
  ⟨4655, 407, 1053, [⟨0, 1053⟩]⟩,
  ⟨4656, 407, 1052, [⟨0, 1052⟩]⟩,
  ⟨4657, 408, 1051, [⟨0, 1051⟩]⟩,
  ⟨4658, 408, 1051, [⟨0, 1051⟩]⟩,
  ⟨4659, 408, 1050, [⟨0, 1050⟩]⟩,
  ⟨4660, 409, 1050, [⟨0, 1050⟩]⟩,
  ⟨4661, 409, 1049, [⟨0, 1049⟩]⟩,
  ⟨4662, 409, 1049, [⟨0, 1049⟩]⟩,
  ⟨4663, 409, 1048, [⟨0, 1048⟩]⟩,
  ⟨4664, 410, 1048, [⟨0, 1048⟩]⟩,
  ⟨4665, 410, 1047, [⟨0, 1047⟩]⟩,
  ⟨4666, 410, 1046, [⟨0, 1046⟩]⟩,
  ⟨4667, 411, 1046, [⟨0, 1046⟩]⟩,
  ⟨4668, 411, 1046, [⟨0, 1046⟩]⟩,
  ⟨4669, 411, 1045, [⟨0, 1045⟩]⟩
]

private theorem rowsK5J3W4634_checked :
    rowsK5J3W4634.all (checkProductTerminalRow 3746 5 3) = true := by
  decide +kernel

private theorem rowsK5J3W4634_indices :
    rowsK5J3W4634.map ProductTerminalWeightRow.weight = List.range' 4634 36 := by
  decide +kernel

private theorem rows_k5_j3_w4634_covered {w : ℕ} (hwLo : 4634 ≤ w) (hwHi : w < 4670) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 3746 5 3 row = true := by
  exact product_row_covered_of_range rowsK5J3W4634_checked rowsK5J3W4634_indices hwLo hwHi

private def rowsK5J3W4670 : List ProductTerminalWeightRow := [
  ⟨4670, 411, 1044, [⟨0, 1044⟩]⟩,
  ⟨4671, 412, 1044, [⟨0, 1044⟩]⟩,
  ⟨4672, 412, 1044, [⟨0, 1044⟩]⟩,
  ⟨4673, 412, 1043, [⟨0, 1043⟩]⟩,
  ⟨4674, 413, 1043, [⟨0, 1043⟩]⟩,
  ⟨4675, 413, 1041, [⟨0, 1041⟩]⟩,
  ⟨4676, 413, 1041, [⟨0, 1041⟩]⟩,
  ⟨4677, 413, 1040, [⟨0, 1040⟩]⟩,
  ⟨4678, 414, 1040, [⟨0, 1040⟩]⟩,
  ⟨4679, 414, 1039, [⟨0, 1039⟩]⟩,
  ⟨4680, 414, 1038, [⟨0, 1038⟩]⟩,
  ⟨4681, 415, 1038, [⟨0, 1038⟩]⟩,
  ⟨4682, 415, 1037, [⟨0, 1037⟩]⟩,
  ⟨4683, 415, 1037, [⟨0, 1037⟩]⟩,
  ⟨4684, 415, 1036, [⟨0, 1036⟩]⟩,
  ⟨4685, 416, 1036, [⟨0, 1036⟩]⟩,
  ⟨4686, 416, 1035, [⟨0, 1035⟩]⟩,
  ⟨4687, 416, 1034, [⟨0, 1034⟩]⟩,
  ⟨4688, 417, 1034, [⟨0, 1034⟩]⟩,
  ⟨4689, 417, 1033, [⟨0, 1033⟩]⟩,
  ⟨4690, 417, 1033, [⟨0, 1033⟩]⟩,
  ⟨4691, 417, 1033, [⟨0, 1033⟩]⟩,
  ⟨4692, 418, 1032, [⟨0, 1032⟩]⟩,
  ⟨4693, 418, 1032, [⟨0, 1032⟩]⟩,
  ⟨4694, 418, 1030, [⟨0, 1030⟩]⟩,
  ⟨4695, 419, 1030, [⟨0, 1030⟩]⟩,
  ⟨4696, 419, 1030, [⟨0, 1030⟩]⟩,
  ⟨4697, 419, 1029, [⟨0, 1029⟩]⟩,
  ⟨4698, 419, 1029, [⟨0, 1029⟩]⟩,
  ⟨4699, 420, 1029, [⟨0, 1029⟩]⟩,
  ⟨4700, 420, 1027, [⟨0, 1027⟩]⟩,
  ⟨4701, 420, 1027, [⟨0, 1027⟩]⟩,
  ⟨4702, 421, 1026, [⟨0, 1026⟩]⟩,
  ⟨4703, 421, 1025, [⟨0, 1025⟩]⟩,
  ⟨4704, 421, 1025, [⟨0, 1025⟩]⟩,
  ⟨4705, 422, 1024, [⟨0, 1024⟩]⟩
]

private theorem rowsK5J3W4670_checked :
    rowsK5J3W4670.all (checkProductTerminalRow 3746 5 3) = true := by
  decide +kernel

private theorem rowsK5J3W4670_indices :
    rowsK5J3W4670.map ProductTerminalWeightRow.weight = List.range' 4670 36 := by
  decide +kernel

private theorem rows_k5_j3_w4670_covered {w : ℕ} (hwLo : 4670 ≤ w) (hwHi : w < 4706) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 3746 5 3 row = true := by
  exact product_row_covered_of_range rowsK5J3W4670_checked rowsK5J3W4670_indices hwLo hwHi

private def rowsK5J3W4706 : List ProductTerminalWeightRow := [
  ⟨4706, 422, 1024, [⟨0, 1024⟩]⟩,
  ⟨4707, 422, 1023, [⟨0, 1023⟩]⟩,
  ⟨4708, 422, 1022, [⟨0, 1022⟩]⟩,
  ⟨4709, 423, 1022, [⟨0, 1022⟩]⟩,
  ⟨4710, 423, 1021, [⟨0, 1021⟩]⟩,
  ⟨4711, 423, 1021, [⟨0, 1021⟩]⟩,
  ⟨4712, 424, 1020, [⟨0, 1020⟩]⟩,
  ⟨4713, 424, 1019, [⟨0, 1019⟩]⟩,
  ⟨4714, 424, 1019, [⟨0, 1019⟩]⟩,
  ⟨4715, 424, 1018, [⟨0, 1018⟩]⟩,
  ⟨4716, 425, 1017, [⟨0, 1017⟩]⟩,
  ⟨4717, 425, 1017, [⟨0, 1017⟩]⟩,
  ⟨4718, 425, 1017, [⟨0, 1017⟩]⟩,
  ⟨4719, 426, 1016, [⟨0, 1016⟩]⟩,
  ⟨4720, 426, 1016, [⟨0, 1016⟩]⟩,
  ⟨4721, 426, 1016, [⟨0, 1016⟩]⟩,
  ⟨4722, 426, 1014, [⟨0, 1014⟩]⟩,
  ⟨4723, 427, 1013, [⟨0, 1013⟩]⟩,
  ⟨4724, 427, 1013, [⟨0, 1013⟩]⟩,
  ⟨4725, 427, 1012, [⟨0, 1012⟩]⟩,
  ⟨4726, 428, 1012, [⟨0, 1012⟩]⟩,
  ⟨4727, 428, 1011, [⟨0, 1011⟩]⟩,
  ⟨4728, 428, 1011, [⟨0, 1011⟩]⟩,
  ⟨4729, 428, 1010, [⟨0, 1010⟩]⟩,
  ⟨4730, 429, 1010, [⟨0, 1010⟩]⟩,
  ⟨4731, 429, 1009, [⟨0, 1009⟩]⟩,
  ⟨4732, 429, 1008, [⟨0, 1008⟩]⟩,
  ⟨4733, 430, 1008, [⟨0, 1008⟩]⟩,
  ⟨4734, 430, 1007, [⟨0, 1007⟩]⟩,
  ⟨4735, 430, 1006, [⟨0, 1006⟩]⟩,
  ⟨4736, 430, 1006, [⟨0, 1006⟩]⟩,
  ⟨4737, 431, 1005, [⟨0, 1005⟩]⟩,
  ⟨4738, 431, 1005, [⟨0, 1005⟩]⟩,
  ⟨4739, 431, 1004, [⟨0, 1004⟩]⟩,
  ⟨4740, 432, 1004, [⟨0, 1004⟩]⟩,
  ⟨4741, 432, 1003, [⟨0, 1003⟩]⟩
]

private theorem rowsK5J3W4706_checked :
    rowsK5J3W4706.all (checkProductTerminalRow 3746 5 3) = true := by
  decide +kernel

private theorem rowsK5J3W4706_indices :
    rowsK5J3W4706.map ProductTerminalWeightRow.weight = List.range' 4706 36 := by
  decide +kernel

private theorem rows_k5_j3_w4706_covered {w : ℕ} (hwLo : 4706 ≤ w) (hwHi : w < 4742) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 3746 5 3 row = true := by
  exact product_row_covered_of_range rowsK5J3W4706_checked rowsK5J3W4706_indices hwLo hwHi

private def rowsK5J3W4742 : List ProductTerminalWeightRow := [
  ⟨4742, 432, 1002, [⟨0, 1002⟩]⟩,
  ⟨4743, 432, 1002, [⟨0, 1002⟩]⟩,
  ⟨4744, 433, 1001, [⟨0, 1001⟩]⟩,
  ⟨4745, 433, 1001, [⟨0, 1001⟩]⟩,
  ⟨4746, 433, 1000, [⟨0, 1000⟩]⟩,
  ⟨4747, 434, 999, [⟨0, 999⟩]⟩,
  ⟨4748, 434, 999, [⟨0, 999⟩]⟩,
  ⟨4749, 434, 999, [⟨0, 999⟩]⟩,
  ⟨4750, 435, 998, [⟨0, 998⟩]⟩,
  ⟨4751, 435, 997, [⟨0, 997⟩]⟩,
  ⟨4752, 435, 997, [⟨0, 997⟩]⟩,
  ⟨4753, 435, 996, [⟨0, 996⟩]⟩,
  ⟨4754, 436, 995, [⟨0, 995⟩]⟩,
  ⟨4755, 436, 995, [⟨0, 995⟩]⟩,
  ⟨4756, 436, 994, [⟨0, 994⟩]⟩,
  ⟨4757, 437, 994, [⟨0, 994⟩]⟩,
  ⟨4758, 437, 994, [⟨0, 994⟩]⟩,
  ⟨4759, 437, 993, [⟨0, 993⟩]⟩,
  ⟨4760, 437, 993, [⟨0, 993⟩]⟩,
  ⟨4761, 438, 992, [⟨0, 992⟩]⟩,
  ⟨4762, 438, 991, [⟨0, 991⟩]⟩,
  ⟨4763, 438, 991, [⟨0, 991⟩]⟩,
  ⟨4764, 439, 990, [⟨0, 990⟩]⟩,
  ⟨4765, 439, 989, [⟨0, 989⟩]⟩,
  ⟨4766, 439, 989, [⟨0, 989⟩]⟩,
  ⟨4767, 439, 988, [⟨0, 988⟩]⟩,
  ⟨4768, 440, 987, [⟨0, 987⟩]⟩,
  ⟨4769, 440, 987, [⟨0, 987⟩]⟩,
  ⟨4770, 440, 986, [⟨0, 986⟩]⟩,
  ⟨4771, 441, 986, [⟨0, 986⟩]⟩,
  ⟨4772, 441, 985, [⟨0, 985⟩]⟩,
  ⟨4773, 441, 984, [⟨0, 984⟩]⟩,
  ⟨4774, 441, 984, [⟨0, 984⟩]⟩,
  ⟨4775, 442, 984, [⟨0, 984⟩]⟩,
  ⟨4776, 442, 983, [⟨0, 983⟩]⟩,
  ⟨4777, 442, 982, [⟨0, 982⟩]⟩
]

private theorem rowsK5J3W4742_checked :
    rowsK5J3W4742.all (checkProductTerminalRow 3746 5 3) = true := by
  decide +kernel

private theorem rowsK5J3W4742_indices :
    rowsK5J3W4742.map ProductTerminalWeightRow.weight = List.range' 4742 36 := by
  decide +kernel

private theorem rows_k5_j3_w4742_covered {w : ℕ} (hwLo : 4742 ≤ w) (hwHi : w < 4778) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 3746 5 3 row = true := by
  exact product_row_covered_of_range rowsK5J3W4742_checked rowsK5J3W4742_indices hwLo hwHi

private def rowsK5J3W4778 : List ProductTerminalWeightRow := [
  ⟨4778, 443, 982, [⟨0, 982⟩]⟩,
  ⟨4779, 443, 981, [⟨0, 981⟩]⟩,
  ⟨4780, 443, 980, [⟨0, 980⟩]⟩,
  ⟨4781, 443, 980, [⟨0, 980⟩]⟩,
  ⟨4782, 444, 979, [⟨0, 979⟩]⟩,
  ⟨4783, 444, 979, [⟨0, 979⟩]⟩,
  ⟨4784, 444, 978, [⟨0, 978⟩]⟩,
  ⟨4785, 445, 978, [⟨0, 978⟩]⟩,
  ⟨4786, 445, 977, [⟨0, 977⟩]⟩,
  ⟨4787, 445, 977, [⟨0, 977⟩]⟩,
  ⟨4788, 446, 976, [⟨0, 976⟩]⟩,
  ⟨4789, 446, 975, [⟨0, 975⟩]⟩,
  ⟨4790, 446, 975, [⟨0, 975⟩]⟩,
  ⟨4791, 446, 975, [⟨0, 975⟩]⟩,
  ⟨4792, 447, 974, [⟨0, 974⟩]⟩,
  ⟨4793, 447, 974, [⟨0, 974⟩]⟩,
  ⟨4794, 447, 974, [⟨0, 974⟩]⟩,
  ⟨4795, 448, 974, [⟨0, 974⟩]⟩,
  ⟨4796, 448, 971, [⟨0, 971⟩]⟩,
  ⟨4797, 448, 971, [⟨0, 971⟩]⟩,
  ⟨4798, 448, 970, [⟨0, 970⟩]⟩,
  ⟨4799, 449, 969, [⟨0, 969⟩]⟩,
  ⟨4800, 449, 969, [⟨0, 969⟩]⟩,
  ⟨4801, 449, 968, [⟨0, 968⟩]⟩,
  ⟨4802, 450, 968, [⟨0, 968⟩]⟩,
  ⟨4803, 450, 967, [⟨0, 967⟩]⟩,
  ⟨4804, 450, 967, [⟨0, 967⟩]⟩,
  ⟨4805, 450, 966, [⟨0, 966⟩]⟩,
  ⟨4806, 451, 965, [⟨0, 965⟩]⟩,
  ⟨4807, 451, 965, [⟨0, 965⟩]⟩,
  ⟨4808, 451, 964, [⟨0, 964⟩]⟩,
  ⟨4809, 452, 964, [⟨0, 964⟩]⟩,
  ⟨4810, 452, 963, [⟨0, 963⟩]⟩,
  ⟨4811, 452, 963, [⟨0, 963⟩]⟩,
  ⟨4812, 452, 963, [⟨0, 963⟩]⟩,
  ⟨4813, 453, 963, [⟨0, 963⟩]⟩
]

private theorem rowsK5J3W4778_checked :
    rowsK5J3W4778.all (checkProductTerminalRow 3746 5 3) = true := by
  decide +kernel

private theorem rowsK5J3W4778_indices :
    rowsK5J3W4778.map ProductTerminalWeightRow.weight = List.range' 4778 36 := by
  decide +kernel

private theorem rows_k5_j3_w4778_covered {w : ℕ} (hwLo : 4778 ≤ w) (hwHi : w < 4814) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 3746 5 3 row = true := by
  exact product_row_covered_of_range rowsK5J3W4778_checked rowsK5J3W4778_indices hwLo hwHi

private def rowsK5J3W4814 : List ProductTerminalWeightRow := [
  ⟨4814, 453, 962, [⟨0, 962⟩]⟩,
  ⟨4815, 453, 962, [⟨0, 962⟩]⟩,
  ⟨4816, 454, 962, [⟨0, 962⟩]⟩,
  ⟨4817, 454, 959, [⟨0, 959⟩]⟩,
  ⟨4818, 454, 958, [⟨0, 958⟩]⟩,
  ⟨4819, 454, 958, [⟨0, 958⟩]⟩,
  ⟨4820, 455, 957, [⟨0, 957⟩]⟩,
  ⟨4821, 455, 957, [⟨0, 957⟩]⟩,
  ⟨4822, 455, 956, [⟨0, 956⟩]⟩,
  ⟨4823, 456, 956, [⟨0, 956⟩]⟩,
  ⟨4824, 456, 955, [⟨0, 955⟩]⟩,
  ⟨4825, 456, 955, [⟨0, 955⟩]⟩,
  ⟨4826, 456, 955, [⟨0, 955⟩]⟩,
  ⟨4827, 457, 954, [⟨0, 954⟩]⟩,
  ⟨4828, 457, 953, [⟨0, 953⟩]⟩,
  ⟨4829, 457, 952, [⟨0, 952⟩]⟩,
  ⟨4830, 458, 952, [⟨0, 952⟩]⟩,
  ⟨4831, 458, 951, [⟨0, 951⟩]⟩,
  ⟨4832, 458, 951, [⟨0, 951⟩]⟩,
  ⟨4833, 459, 950, [⟨0, 950⟩]⟩,
  ⟨4834, 459, 949, [⟨0, 949⟩]⟩,
  ⟨4835, 459, 949, [⟨0, 949⟩]⟩,
  ⟨4836, 459, 948, [⟨0, 948⟩]⟩,
  ⟨4837, 460, 947, [⟨0, 947⟩]⟩,
  ⟨4838, 460, 947, [⟨0, 947⟩]⟩,
  ⟨4839, 460, 947, [⟨0, 947⟩]⟩,
  ⟨4840, 461, 946, [⟨0, 946⟩]⟩,
  ⟨4841, 461, 946, [⟨0, 946⟩]⟩,
  ⟨4842, 461, 945, [⟨0, 945⟩]⟩,
  ⟨4843, 461, 944, [⟨0, 944⟩]⟩,
  ⟨4844, 462, 943, [⟨0, 943⟩]⟩,
  ⟨4845, 462, 943, [⟨0, 943⟩]⟩,
  ⟨4846, 462, 942, [⟨0, 942⟩]⟩,
  ⟨4847, 463, 942, [⟨0, 942⟩]⟩,
  ⟨4848, 463, 942, [⟨0, 942⟩]⟩,
  ⟨4849, 463, 941, [⟨0, 941⟩]⟩
]

private theorem rowsK5J3W4814_checked :
    rowsK5J3W4814.all (checkProductTerminalRow 3746 5 3) = true := by
  decide +kernel

private theorem rowsK5J3W4814_indices :
    rowsK5J3W4814.map ProductTerminalWeightRow.weight = List.range' 4814 36 := by
  decide +kernel

private theorem rows_k5_j3_w4814_covered {w : ℕ} (hwLo : 4814 ≤ w) (hwHi : w < 4850) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 3746 5 3 row = true := by
  exact product_row_covered_of_range rowsK5J3W4814_checked rowsK5J3W4814_indices hwLo hwHi

private def rowsK5J3W4850 : List ProductTerminalWeightRow := [
  ⟨4850, 463, 940, [⟨0, 940⟩]⟩,
  ⟨4851, 464, 940, [⟨0, 940⟩]⟩,
  ⟨4852, 464, 939, [⟨0, 939⟩]⟩,
  ⟨4853, 464, 939, [⟨0, 939⟩]⟩,
  ⟨4854, 465, 938, [⟨0, 938⟩]⟩,
  ⟨4855, 465, 937, [⟨0, 937⟩]⟩,
  ⟨4856, 465, 937, [⟨0, 937⟩]⟩,
  ⟨4857, 465, 936, [⟨0, 936⟩]⟩,
  ⟨4858, 466, 936, [⟨0, 936⟩]⟩,
  ⟨4859, 466, 935, [⟨0, 935⟩]⟩,
  ⟨4860, 466, 935, [⟨0, 935⟩]⟩,
  ⟨4861, 467, 934, [⟨0, 934⟩]⟩,
  ⟨4862, 467, 933, [⟨0, 933⟩]⟩,
  ⟨4863, 467, 933, [⟨0, 933⟩]⟩,
  ⟨4864, 467, 933, [⟨0, 933⟩]⟩,
  ⟨4865, 468, 932, [⟨0, 932⟩]⟩,
  ⟨4866, 468, 931, [⟨0, 931⟩]⟩,
  ⟨4867, 468, 930, [⟨0, 930⟩]⟩,
  ⟨4868, 469, 930, [⟨0, 930⟩]⟩,
  ⟨4869, 469, 929, [⟨0, 929⟩]⟩,
  ⟨4870, 469, 928, [⟨0, 928⟩]⟩,
  ⟨4871, 469, 928, [⟨0, 928⟩]⟩,
  ⟨4872, 470, 927, [⟨0, 927⟩]⟩,
  ⟨4873, 470, 927, [⟨0, 927⟩]⟩,
  ⟨4874, 470, 926, [⟨0, 926⟩]⟩,
  ⟨4875, 471, 926, [⟨0, 926⟩]⟩,
  ⟨4876, 471, 925, [⟨0, 925⟩]⟩,
  ⟨4877, 471, 924, [⟨0, 924⟩]⟩,
  ⟨4878, 472, 924, [⟨0, 924⟩]⟩,
  ⟨4879, 472, 923, [⟨0, 923⟩]⟩,
  ⟨4880, 472, 923, [⟨0, 923⟩]⟩,
  ⟨4881, 472, 922, [⟨0, 922⟩]⟩,
  ⟨4882, 473, 922, [⟨0, 922⟩]⟩,
  ⟨4883, 473, 922, [⟨0, 922⟩]⟩,
  ⟨4884, 473, 921, [⟨0, 921⟩]⟩,
  ⟨4885, 474, 921, [⟨0, 921⟩]⟩
]

private theorem rowsK5J3W4850_checked :
    rowsK5J3W4850.all (checkProductTerminalRow 3746 5 3) = true := by
  decide +kernel

private theorem rowsK5J3W4850_indices :
    rowsK5J3W4850.map ProductTerminalWeightRow.weight = List.range' 4850 36 := by
  decide +kernel

private theorem rows_k5_j3_w4850_covered {w : ℕ} (hwLo : 4850 ≤ w) (hwHi : w < 4886) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 3746 5 3 row = true := by
  exact product_row_covered_of_range rowsK5J3W4850_checked rowsK5J3W4850_indices hwLo hwHi

private def rowsK5J3W4886 : List ProductTerminalWeightRow := [
  ⟨4886, 474, 919, [⟨0, 919⟩]⟩,
  ⟨4887, 474, 919, [⟨0, 919⟩]⟩,
  ⟨4888, 474, 918, [⟨0, 918⟩]⟩,
  ⟨4889, 475, 917, [⟨0, 917⟩]⟩,
  ⟨4890, 475, 917, [⟨0, 917⟩]⟩,
  ⟨4891, 475, 916, [⟨0, 916⟩]⟩,
  ⟨4892, 476, 916, [⟨0, 916⟩]⟩,
  ⟨4893, 476, 915, [⟨0, 915⟩]⟩,
  ⟨4894, 476, 914, [⟨0, 914⟩]⟩,
  ⟨4895, 476, 914, [⟨0, 914⟩]⟩,
  ⟨4896, 477, 913, [⟨0, 913⟩]⟩,
  ⟨4897, 477, 913, [⟨0, 913⟩]⟩,
  ⟨4898, 477, 912, [⟨0, 912⟩]⟩,
  ⟨4899, 478, 912, [⟨0, 912⟩]⟩,
  ⟨4900, 478, 911, [⟨0, 911⟩]⟩,
  ⟨4901, 478, 911, [⟨0, 911⟩]⟩,
  ⟨4902, 478, 910, [⟨0, 910⟩]⟩,
  ⟨4903, 479, 910, [⟨0, 910⟩]⟩,
  ⟨4904, 479, 909, [⟨0, 909⟩]⟩,
  ⟨4905, 479, 908, [⟨0, 908⟩]⟩,
  ⟨4906, 480, 908, [⟨0, 908⟩]⟩,
  ⟨4907, 480, 907, [⟨0, 907⟩]⟩,
  ⟨4908, 480, 906, [⟨0, 906⟩]⟩,
  ⟨4909, 480, 906, [⟨0, 906⟩]⟩,
  ⟨4910, 481, 905, [⟨0, 905⟩]⟩,
  ⟨4911, 481, 905, [⟨0, 905⟩]⟩,
  ⟨4912, 481, 904, [⟨0, 904⟩]⟩,
  ⟨4913, 482, 904, [⟨0, 904⟩]⟩,
  ⟨4914, 482, 903, [⟨0, 903⟩]⟩,
  ⟨4915, 482, 902, [⟨0, 902⟩]⟩,
  ⟨4916, 483, 902, [⟨0, 902⟩]⟩,
  ⟨4917, 483, 901, [⟨0, 901⟩]⟩,
  ⟨4918, 483, 901, [⟨0, 901⟩]⟩,
  ⟨4919, 483, 901, [⟨0, 901⟩]⟩,
  ⟨4920, 484, 901, [⟨0, 901⟩]⟩,
  ⟨4921, 484, 899, [⟨0, 899⟩]⟩
]

private theorem rowsK5J3W4886_checked :
    rowsK5J3W4886.all (checkProductTerminalRow 3746 5 3) = true := by
  decide +kernel

private theorem rowsK5J3W4886_indices :
    rowsK5J3W4886.map ProductTerminalWeightRow.weight = List.range' 4886 36 := by
  decide +kernel

private theorem rows_k5_j3_w4886_covered {w : ℕ} (hwLo : 4886 ≤ w) (hwHi : w < 4922) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 3746 5 3 row = true := by
  exact product_row_covered_of_range rowsK5J3W4886_checked rowsK5J3W4886_indices hwLo hwHi

private def rowsK5J3W4922 : List ProductTerminalWeightRow := [
  ⟨4922, 484, 899, [⟨0, 899⟩]⟩,
  ⟨4923, 485, 898, [⟨0, 898⟩]⟩,
  ⟨4924, 485, 897, [⟨0, 897⟩]⟩,
  ⟨4925, 485, 897, [⟨0, 897⟩]⟩,
  ⟨4926, 485, 897, [⟨0, 897⟩]⟩,
  ⟨4927, 486, 896, [⟨0, 896⟩]⟩,
  ⟨4928, 486, 895, [⟨0, 895⟩]⟩,
  ⟨4929, 486, 894, [⟨0, 894⟩]⟩,
  ⟨4930, 487, 894, [⟨0, 894⟩]⟩,
  ⟨4931, 487, 893, [⟨0, 893⟩]⟩,
  ⟨4932, 487, 892, [⟨0, 892⟩]⟩,
  ⟨4933, 487, 892, [⟨0, 892⟩]⟩,
  ⟨4934, 487, 891, [⟨0, 891⟩]⟩
]

private theorem rowsK5J3W4922_checked :
    rowsK5J3W4922.all (checkProductTerminalRow 3746 5 3) = true := by
  decide +kernel

private theorem rowsK5J3W4922_indices :
    rowsK5J3W4922.map ProductTerminalWeightRow.weight = List.range' 4922 13 := by
  decide +kernel

private theorem rows_k5_j3_w4922_covered {w : ℕ} (hwLo : 4922 ≤ w) (hwHi : w < 4935) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 3746 5 3 row = true := by
  exact product_row_covered_of_range rowsK5J3W4922_checked rowsK5J3W4922_indices hwLo hwHi

theorem product_rows_k5_j3_covered3746 {w : ℕ} (hwLo : 4598 ≤ w) (hwHi : w < 4935) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 3746 5 3 row = true := by
  by_cases hBefore4634 : w < 4634
  · exact rows_k5_j3_w4598_covered hwLo hBefore4634
  by_cases hBefore4670 : w < 4670
  · exact rows_k5_j3_w4634_covered (Nat.le_of_not_gt hBefore4634) hBefore4670
  by_cases hBefore4706 : w < 4706
  · exact rows_k5_j3_w4670_covered (Nat.le_of_not_gt hBefore4670) hBefore4706
  by_cases hBefore4742 : w < 4742
  · exact rows_k5_j3_w4706_covered (Nat.le_of_not_gt hBefore4706) hBefore4742
  by_cases hBefore4778 : w < 4778
  · exact rows_k5_j3_w4742_covered (Nat.le_of_not_gt hBefore4742) hBefore4778
  by_cases hBefore4814 : w < 4814
  · exact rows_k5_j3_w4778_covered (Nat.le_of_not_gt hBefore4778) hBefore4814
  by_cases hBefore4850 : w < 4850
  · exact rows_k5_j3_w4814_covered (Nat.le_of_not_gt hBefore4814) hBefore4850
  by_cases hBefore4886 : w < 4886
  · exact rows_k5_j3_w4850_covered (Nat.le_of_not_gt hBefore4850) hBefore4886
  by_cases hBefore4922 : w < 4922
  · exact rows_k5_j3_w4886_covered (Nat.le_of_not_gt hBefore4886) hBefore4922
  exact rows_k5_j3_w4922_covered (Nat.le_of_not_gt hBefore4922) hwHi

private def rowsK5J4W4598 : List ProductTerminalWeightRow := [
  ⟨4598, 391, 1086, [⟨0, 1086⟩]⟩,
  ⟨4599, 391, 1085, [⟨0, 1085⟩]⟩,
  ⟨4600, 391, 1084, [⟨0, 1084⟩]⟩,
  ⟨4601, 391, 1084, [⟨0, 1084⟩]⟩,
  ⟨4602, 392, 1084, [⟨0, 1084⟩]⟩,
  ⟨4603, 392, 1083, [⟨0, 1083⟩]⟩,
  ⟨4604, 392, 1083, [⟨0, 1083⟩]⟩,
  ⟨4605, 393, 1083, [⟨0, 1083⟩]⟩,
  ⟨4606, 393, 1081, [⟨0, 1081⟩]⟩,
  ⟨4607, 393, 1081, [⟨0, 1081⟩]⟩,
  ⟨4608, 393, 1080, [⟨0, 1080⟩]⟩,
  ⟨4609, 394, 1080, [⟨0, 1080⟩]⟩,
  ⟨4610, 394, 1079, [⟨0, 1079⟩]⟩,
  ⟨4611, 394, 1078, [⟨0, 1078⟩]⟩,
  ⟨4612, 395, 1078, [⟨0, 1078⟩]⟩,
  ⟨4613, 395, 1078, [⟨0, 1078⟩]⟩,
  ⟨4614, 395, 1077, [⟨0, 1077⟩]⟩,
  ⟨4615, 395, 1076, [⟨0, 1076⟩]⟩,
  ⟨4616, 396, 1076, [⟨0, 1076⟩]⟩,
  ⟨4617, 396, 1075, [⟨0, 1075⟩]⟩,
  ⟨4618, 396, 1074, [⟨0, 1074⟩]⟩,
  ⟨4619, 397, 1073, [⟨0, 1073⟩]⟩,
  ⟨4620, 397, 1073, [⟨0, 1073⟩]⟩,
  ⟨4621, 397, 1072, [⟨0, 1072⟩]⟩,
  ⟨4622, 398, 1072, [⟨0, 1072⟩]⟩,
  ⟨4623, 398, 1071, [⟨0, 1071⟩]⟩,
  ⟨4624, 398, 1071, [⟨0, 1071⟩]⟩,
  ⟨4625, 398, 1070, [⟨0, 1070⟩]⟩,
  ⟨4626, 399, 1070, [⟨0, 1070⟩]⟩,
  ⟨4627, 399, 1069, [⟨0, 1069⟩]⟩,
  ⟨4628, 399, 1069, [⟨0, 1069⟩]⟩,
  ⟨4629, 400, 1068, [⟨0, 1068⟩]⟩,
  ⟨4630, 400, 1068, [⟨0, 1068⟩]⟩,
  ⟨4631, 400, 1068, [⟨0, 1068⟩]⟩,
  ⟨4632, 400, 1066, [⟨0, 1066⟩]⟩,
  ⟨4633, 401, 1066, [⟨0, 1066⟩]⟩
]

private theorem rowsK5J4W4598_checked :
    rowsK5J4W4598.all (checkProductTerminalRow 3746 5 4) = true := by
  decide +kernel

private theorem rowsK5J4W4598_indices :
    rowsK5J4W4598.map ProductTerminalWeightRow.weight = List.range' 4598 36 := by
  decide +kernel

private theorem rows_k5_j4_w4598_covered {w : ℕ} (hwLo : 4598 ≤ w) (hwHi : w < 4634) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 3746 5 4 row = true := by
  exact product_row_covered_of_range rowsK5J4W4598_checked rowsK5J4W4598_indices hwLo hwHi

private def rowsK5J4W4634 : List ProductTerminalWeightRow := [
  ⟨4634, 401, 1066, [⟨0, 1066⟩]⟩,
  ⟨4635, 401, 1065, [⟨0, 1065⟩]⟩,
  ⟨4636, 402, 1064, [⟨0, 1064⟩]⟩,
  ⟨4637, 402, 1064, [⟨0, 1064⟩]⟩,
  ⟨4638, 402, 1063, [⟨0, 1063⟩]⟩,
  ⟨4639, 402, 1062, [⟨0, 1062⟩]⟩,
  ⟨4640, 403, 1062, [⟨0, 1062⟩]⟩,
  ⟨4641, 403, 1062, [⟨0, 1062⟩]⟩,
  ⟨4642, 403, 1060, [⟨0, 1060⟩]⟩,
  ⟨4643, 404, 1060, [⟨0, 1060⟩]⟩,
  ⟨4644, 404, 1060, [⟨0, 1060⟩]⟩,
  ⟨4645, 404, 1059, [⟨0, 1059⟩]⟩,
  ⟨4646, 404, 1058, [⟨0, 1058⟩]⟩,
  ⟨4647, 405, 1057, [⟨0, 1057⟩]⟩,
  ⟨4648, 405, 1057, [⟨0, 1057⟩]⟩,
  ⟨4649, 405, 1057, [⟨0, 1057⟩]⟩,
  ⟨4650, 406, 1056, [⟨0, 1056⟩]⟩,
  ⟨4651, 406, 1056, [⟨0, 1056⟩]⟩,
  ⟨4652, 406, 1056, [⟨0, 1056⟩]⟩,
  ⟨4653, 406, 1054, [⟨0, 1054⟩]⟩,
  ⟨4654, 407, 1053, [⟨0, 1053⟩]⟩,
  ⟨4655, 407, 1053, [⟨0, 1053⟩]⟩,
  ⟨4656, 407, 1052, [⟨0, 1052⟩]⟩,
  ⟨4657, 408, 1051, [⟨0, 1051⟩]⟩,
  ⟨4658, 408, 1051, [⟨0, 1051⟩]⟩,
  ⟨4659, 408, 1050, [⟨0, 1050⟩]⟩,
  ⟨4660, 409, 1050, [⟨0, 1050⟩]⟩,
  ⟨4661, 409, 1049, [⟨0, 1049⟩]⟩,
  ⟨4662, 409, 1049, [⟨0, 1049⟩]⟩,
  ⟨4663, 409, 1048, [⟨0, 1048⟩]⟩,
  ⟨4664, 410, 1048, [⟨0, 1048⟩]⟩,
  ⟨4665, 410, 1047, [⟨0, 1047⟩]⟩,
  ⟨4666, 410, 1046, [⟨0, 1046⟩]⟩,
  ⟨4667, 411, 1046, [⟨0, 1046⟩]⟩,
  ⟨4668, 411, 1046, [⟨0, 1046⟩]⟩,
  ⟨4669, 411, 1045, [⟨0, 1045⟩]⟩
]

private theorem rowsK5J4W4634_checked :
    rowsK5J4W4634.all (checkProductTerminalRow 3746 5 4) = true := by
  decide +kernel

private theorem rowsK5J4W4634_indices :
    rowsK5J4W4634.map ProductTerminalWeightRow.weight = List.range' 4634 36 := by
  decide +kernel

private theorem rows_k5_j4_w4634_covered {w : ℕ} (hwLo : 4634 ≤ w) (hwHi : w < 4670) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 3746 5 4 row = true := by
  exact product_row_covered_of_range rowsK5J4W4634_checked rowsK5J4W4634_indices hwLo hwHi

private def rowsK5J4W4670 : List ProductTerminalWeightRow := [
  ⟨4670, 411, 1044, [⟨0, 1044⟩]⟩,
  ⟨4671, 412, 1044, [⟨0, 1044⟩]⟩,
  ⟨4672, 412, 1044, [⟨0, 1044⟩]⟩,
  ⟨4673, 412, 1043, [⟨0, 1043⟩]⟩,
  ⟨4674, 413, 1043, [⟨0, 1043⟩]⟩,
  ⟨4675, 413, 1041, [⟨0, 1041⟩]⟩,
  ⟨4676, 413, 1041, [⟨0, 1041⟩]⟩,
  ⟨4677, 413, 1040, [⟨0, 1040⟩]⟩,
  ⟨4678, 414, 1040, [⟨0, 1040⟩]⟩,
  ⟨4679, 414, 1039, [⟨0, 1039⟩]⟩,
  ⟨4680, 414, 1038, [⟨0, 1038⟩]⟩,
  ⟨4681, 415, 1038, [⟨0, 1038⟩]⟩,
  ⟨4682, 415, 1037, [⟨0, 1037⟩]⟩,
  ⟨4683, 415, 1037, [⟨0, 1037⟩]⟩,
  ⟨4684, 415, 1036, [⟨0, 1036⟩]⟩,
  ⟨4685, 416, 1036, [⟨0, 1036⟩]⟩,
  ⟨4686, 416, 1035, [⟨0, 1035⟩]⟩,
  ⟨4687, 416, 1034, [⟨0, 1034⟩]⟩,
  ⟨4688, 417, 1034, [⟨0, 1034⟩]⟩,
  ⟨4689, 417, 1033, [⟨0, 1033⟩]⟩,
  ⟨4690, 417, 1033, [⟨0, 1033⟩]⟩,
  ⟨4691, 417, 1033, [⟨0, 1033⟩]⟩,
  ⟨4692, 418, 1032, [⟨0, 1032⟩]⟩,
  ⟨4693, 418, 1032, [⟨0, 1032⟩]⟩,
  ⟨4694, 418, 1030, [⟨0, 1030⟩]⟩,
  ⟨4695, 419, 1030, [⟨0, 1030⟩]⟩,
  ⟨4696, 419, 1030, [⟨0, 1030⟩]⟩,
  ⟨4697, 419, 1029, [⟨0, 1029⟩]⟩,
  ⟨4698, 419, 1029, [⟨0, 1029⟩]⟩,
  ⟨4699, 420, 1029, [⟨0, 1029⟩]⟩,
  ⟨4700, 420, 1027, [⟨0, 1027⟩]⟩,
  ⟨4701, 420, 1027, [⟨0, 1027⟩]⟩,
  ⟨4702, 421, 1026, [⟨0, 1026⟩]⟩,
  ⟨4703, 421, 1025, [⟨0, 1025⟩]⟩,
  ⟨4704, 421, 1025, [⟨0, 1025⟩]⟩,
  ⟨4705, 422, 1024, [⟨0, 1024⟩]⟩
]

private theorem rowsK5J4W4670_checked :
    rowsK5J4W4670.all (checkProductTerminalRow 3746 5 4) = true := by
  decide +kernel

private theorem rowsK5J4W4670_indices :
    rowsK5J4W4670.map ProductTerminalWeightRow.weight = List.range' 4670 36 := by
  decide +kernel

private theorem rows_k5_j4_w4670_covered {w : ℕ} (hwLo : 4670 ≤ w) (hwHi : w < 4706) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 3746 5 4 row = true := by
  exact product_row_covered_of_range rowsK5J4W4670_checked rowsK5J4W4670_indices hwLo hwHi

private def rowsK5J4W4706 : List ProductTerminalWeightRow := [
  ⟨4706, 422, 1024, [⟨0, 1024⟩]⟩,
  ⟨4707, 422, 1023, [⟨0, 1023⟩]⟩,
  ⟨4708, 422, 1022, [⟨0, 1022⟩]⟩,
  ⟨4709, 423, 1022, [⟨0, 1022⟩]⟩,
  ⟨4710, 423, 1021, [⟨0, 1021⟩]⟩,
  ⟨4711, 423, 1021, [⟨0, 1021⟩]⟩,
  ⟨4712, 424, 1020, [⟨0, 1020⟩]⟩,
  ⟨4713, 424, 1019, [⟨0, 1019⟩]⟩,
  ⟨4714, 424, 1019, [⟨0, 1019⟩]⟩,
  ⟨4715, 424, 1018, [⟨0, 1018⟩]⟩,
  ⟨4716, 425, 1017, [⟨0, 1017⟩]⟩,
  ⟨4717, 425, 1017, [⟨0, 1017⟩]⟩,
  ⟨4718, 425, 1017, [⟨0, 1017⟩]⟩,
  ⟨4719, 426, 1016, [⟨0, 1016⟩]⟩,
  ⟨4720, 426, 1016, [⟨0, 1016⟩]⟩,
  ⟨4721, 426, 1016, [⟨0, 1016⟩]⟩,
  ⟨4722, 426, 1014, [⟨0, 1014⟩]⟩,
  ⟨4723, 427, 1013, [⟨0, 1013⟩]⟩,
  ⟨4724, 427, 1013, [⟨0, 1013⟩]⟩,
  ⟨4725, 427, 1012, [⟨0, 1012⟩]⟩,
  ⟨4726, 428, 1012, [⟨0, 1012⟩]⟩,
  ⟨4727, 428, 1011, [⟨0, 1011⟩]⟩,
  ⟨4728, 428, 1011, [⟨0, 1011⟩]⟩,
  ⟨4729, 428, 1010, [⟨0, 1010⟩]⟩,
  ⟨4730, 429, 1010, [⟨0, 1010⟩]⟩,
  ⟨4731, 429, 1009, [⟨0, 1009⟩]⟩,
  ⟨4732, 429, 1008, [⟨0, 1008⟩]⟩,
  ⟨4733, 430, 1008, [⟨0, 1008⟩]⟩,
  ⟨4734, 430, 1007, [⟨0, 1007⟩]⟩,
  ⟨4735, 430, 1006, [⟨0, 1006⟩]⟩,
  ⟨4736, 430, 1006, [⟨0, 1006⟩]⟩,
  ⟨4737, 431, 1005, [⟨0, 1005⟩]⟩,
  ⟨4738, 431, 1005, [⟨0, 1005⟩]⟩,
  ⟨4739, 431, 1004, [⟨0, 1004⟩]⟩,
  ⟨4740, 432, 1004, [⟨0, 1004⟩]⟩,
  ⟨4741, 432, 1003, [⟨0, 1003⟩]⟩
]

private theorem rowsK5J4W4706_checked :
    rowsK5J4W4706.all (checkProductTerminalRow 3746 5 4) = true := by
  decide +kernel

private theorem rowsK5J4W4706_indices :
    rowsK5J4W4706.map ProductTerminalWeightRow.weight = List.range' 4706 36 := by
  decide +kernel

private theorem rows_k5_j4_w4706_covered {w : ℕ} (hwLo : 4706 ≤ w) (hwHi : w < 4742) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 3746 5 4 row = true := by
  exact product_row_covered_of_range rowsK5J4W4706_checked rowsK5J4W4706_indices hwLo hwHi

private def rowsK5J4W4742 : List ProductTerminalWeightRow := [
  ⟨4742, 432, 1002, [⟨0, 1002⟩]⟩,
  ⟨4743, 432, 1002, [⟨0, 1002⟩]⟩,
  ⟨4744, 433, 1001, [⟨0, 1001⟩]⟩,
  ⟨4745, 433, 1001, [⟨0, 1001⟩]⟩,
  ⟨4746, 433, 1000, [⟨0, 1000⟩]⟩,
  ⟨4747, 434, 999, [⟨0, 999⟩]⟩,
  ⟨4748, 434, 999, [⟨0, 999⟩]⟩,
  ⟨4749, 434, 999, [⟨0, 999⟩]⟩,
  ⟨4750, 435, 998, [⟨0, 998⟩]⟩,
  ⟨4751, 435, 997, [⟨0, 997⟩]⟩,
  ⟨4752, 435, 997, [⟨0, 997⟩]⟩,
  ⟨4753, 435, 996, [⟨0, 996⟩]⟩,
  ⟨4754, 436, 995, [⟨0, 995⟩]⟩,
  ⟨4755, 436, 995, [⟨0, 995⟩]⟩,
  ⟨4756, 436, 994, [⟨0, 994⟩]⟩,
  ⟨4757, 437, 994, [⟨0, 994⟩]⟩,
  ⟨4758, 437, 994, [⟨0, 994⟩]⟩,
  ⟨4759, 437, 993, [⟨0, 993⟩]⟩,
  ⟨4760, 437, 993, [⟨0, 993⟩]⟩,
  ⟨4761, 438, 992, [⟨0, 992⟩]⟩,
  ⟨4762, 438, 991, [⟨0, 991⟩]⟩,
  ⟨4763, 438, 991, [⟨0, 991⟩]⟩,
  ⟨4764, 439, 990, [⟨0, 990⟩]⟩,
  ⟨4765, 439, 989, [⟨0, 989⟩]⟩,
  ⟨4766, 439, 989, [⟨0, 989⟩]⟩,
  ⟨4767, 439, 988, [⟨0, 988⟩]⟩,
  ⟨4768, 440, 987, [⟨0, 987⟩]⟩,
  ⟨4769, 440, 987, [⟨0, 987⟩]⟩,
  ⟨4770, 440, 986, [⟨0, 986⟩]⟩,
  ⟨4771, 441, 986, [⟨0, 986⟩]⟩,
  ⟨4772, 441, 985, [⟨0, 985⟩]⟩,
  ⟨4773, 441, 984, [⟨0, 984⟩]⟩,
  ⟨4774, 441, 984, [⟨0, 984⟩]⟩,
  ⟨4775, 442, 984, [⟨0, 984⟩]⟩,
  ⟨4776, 442, 983, [⟨0, 983⟩]⟩,
  ⟨4777, 442, 982, [⟨0, 982⟩]⟩
]

private theorem rowsK5J4W4742_checked :
    rowsK5J4W4742.all (checkProductTerminalRow 3746 5 4) = true := by
  decide +kernel

private theorem rowsK5J4W4742_indices :
    rowsK5J4W4742.map ProductTerminalWeightRow.weight = List.range' 4742 36 := by
  decide +kernel

private theorem rows_k5_j4_w4742_covered {w : ℕ} (hwLo : 4742 ≤ w) (hwHi : w < 4778) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 3746 5 4 row = true := by
  exact product_row_covered_of_range rowsK5J4W4742_checked rowsK5J4W4742_indices hwLo hwHi

private def rowsK5J4W4778 : List ProductTerminalWeightRow := [
  ⟨4778, 443, 982, [⟨0, 982⟩]⟩,
  ⟨4779, 443, 981, [⟨0, 981⟩]⟩,
  ⟨4780, 443, 980, [⟨0, 980⟩]⟩,
  ⟨4781, 443, 980, [⟨0, 980⟩]⟩,
  ⟨4782, 444, 979, [⟨0, 979⟩]⟩,
  ⟨4783, 444, 979, [⟨0, 979⟩]⟩,
  ⟨4784, 444, 978, [⟨0, 978⟩]⟩,
  ⟨4785, 445, 978, [⟨0, 978⟩]⟩,
  ⟨4786, 445, 977, [⟨0, 977⟩]⟩,
  ⟨4787, 445, 977, [⟨0, 977⟩]⟩,
  ⟨4788, 446, 976, [⟨0, 976⟩]⟩,
  ⟨4789, 446, 975, [⟨0, 975⟩]⟩,
  ⟨4790, 446, 975, [⟨0, 975⟩]⟩,
  ⟨4791, 446, 975, [⟨0, 975⟩]⟩,
  ⟨4792, 447, 974, [⟨0, 974⟩]⟩,
  ⟨4793, 447, 974, [⟨0, 974⟩]⟩,
  ⟨4794, 447, 974, [⟨0, 974⟩]⟩,
  ⟨4795, 448, 974, [⟨0, 974⟩]⟩,
  ⟨4796, 448, 971, [⟨0, 971⟩]⟩,
  ⟨4797, 448, 971, [⟨0, 971⟩]⟩,
  ⟨4798, 448, 970, [⟨0, 970⟩]⟩,
  ⟨4799, 449, 969, [⟨0, 969⟩]⟩,
  ⟨4800, 449, 969, [⟨0, 969⟩]⟩,
  ⟨4801, 449, 968, [⟨0, 968⟩]⟩,
  ⟨4802, 450, 968, [⟨0, 968⟩]⟩,
  ⟨4803, 450, 967, [⟨0, 967⟩]⟩,
  ⟨4804, 450, 967, [⟨0, 967⟩]⟩,
  ⟨4805, 450, 966, [⟨0, 966⟩]⟩,
  ⟨4806, 451, 965, [⟨0, 965⟩]⟩,
  ⟨4807, 451, 965, [⟨0, 965⟩]⟩,
  ⟨4808, 451, 964, [⟨0, 964⟩]⟩,
  ⟨4809, 452, 964, [⟨0, 964⟩]⟩,
  ⟨4810, 452, 963, [⟨0, 963⟩]⟩,
  ⟨4811, 452, 963, [⟨0, 963⟩]⟩,
  ⟨4812, 452, 963, [⟨0, 963⟩]⟩,
  ⟨4813, 453, 963, [⟨0, 963⟩]⟩
]

private theorem rowsK5J4W4778_checked :
    rowsK5J4W4778.all (checkProductTerminalRow 3746 5 4) = true := by
  decide +kernel

private theorem rowsK5J4W4778_indices :
    rowsK5J4W4778.map ProductTerminalWeightRow.weight = List.range' 4778 36 := by
  decide +kernel

private theorem rows_k5_j4_w4778_covered {w : ℕ} (hwLo : 4778 ≤ w) (hwHi : w < 4814) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 3746 5 4 row = true := by
  exact product_row_covered_of_range rowsK5J4W4778_checked rowsK5J4W4778_indices hwLo hwHi

private def rowsK5J4W4814 : List ProductTerminalWeightRow := [
  ⟨4814, 453, 962, [⟨0, 962⟩]⟩,
  ⟨4815, 453, 962, [⟨0, 962⟩]⟩,
  ⟨4816, 454, 962, [⟨0, 962⟩]⟩,
  ⟨4817, 454, 959, [⟨0, 959⟩]⟩,
  ⟨4818, 454, 958, [⟨0, 958⟩]⟩,
  ⟨4819, 454, 958, [⟨0, 958⟩]⟩,
  ⟨4820, 455, 957, [⟨0, 957⟩]⟩,
  ⟨4821, 455, 957, [⟨0, 957⟩]⟩,
  ⟨4822, 455, 956, [⟨0, 956⟩]⟩,
  ⟨4823, 456, 956, [⟨0, 956⟩]⟩,
  ⟨4824, 456, 955, [⟨0, 955⟩]⟩,
  ⟨4825, 456, 955, [⟨0, 955⟩]⟩,
  ⟨4826, 456, 955, [⟨0, 955⟩]⟩,
  ⟨4827, 457, 954, [⟨0, 954⟩]⟩,
  ⟨4828, 457, 953, [⟨0, 953⟩]⟩,
  ⟨4829, 457, 952, [⟨0, 952⟩]⟩,
  ⟨4830, 458, 952, [⟨0, 952⟩]⟩,
  ⟨4831, 458, 951, [⟨0, 951⟩]⟩,
  ⟨4832, 458, 951, [⟨0, 951⟩]⟩,
  ⟨4833, 459, 950, [⟨0, 950⟩]⟩,
  ⟨4834, 459, 949, [⟨0, 949⟩]⟩,
  ⟨4835, 459, 949, [⟨0, 949⟩]⟩,
  ⟨4836, 459, 948, [⟨0, 948⟩]⟩,
  ⟨4837, 460, 947, [⟨0, 947⟩]⟩,
  ⟨4838, 460, 947, [⟨0, 947⟩]⟩,
  ⟨4839, 460, 947, [⟨0, 947⟩]⟩,
  ⟨4840, 461, 946, [⟨0, 946⟩]⟩,
  ⟨4841, 461, 946, [⟨0, 946⟩]⟩,
  ⟨4842, 461, 945, [⟨0, 945⟩]⟩,
  ⟨4843, 461, 944, [⟨0, 944⟩]⟩,
  ⟨4844, 462, 943, [⟨0, 943⟩]⟩,
  ⟨4845, 462, 943, [⟨0, 943⟩]⟩,
  ⟨4846, 462, 942, [⟨0, 942⟩]⟩,
  ⟨4847, 463, 942, [⟨0, 942⟩]⟩,
  ⟨4848, 463, 942, [⟨0, 942⟩]⟩,
  ⟨4849, 463, 941, [⟨0, 941⟩]⟩
]

private theorem rowsK5J4W4814_checked :
    rowsK5J4W4814.all (checkProductTerminalRow 3746 5 4) = true := by
  decide +kernel

private theorem rowsK5J4W4814_indices :
    rowsK5J4W4814.map ProductTerminalWeightRow.weight = List.range' 4814 36 := by
  decide +kernel

private theorem rows_k5_j4_w4814_covered {w : ℕ} (hwLo : 4814 ≤ w) (hwHi : w < 4850) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 3746 5 4 row = true := by
  exact product_row_covered_of_range rowsK5J4W4814_checked rowsK5J4W4814_indices hwLo hwHi

private def rowsK5J4W4850 : List ProductTerminalWeightRow := [
  ⟨4850, 463, 940, [⟨0, 940⟩]⟩,
  ⟨4851, 464, 940, [⟨0, 940⟩]⟩,
  ⟨4852, 464, 939, [⟨0, 939⟩]⟩,
  ⟨4853, 464, 939, [⟨0, 939⟩]⟩,
  ⟨4854, 465, 938, [⟨0, 938⟩]⟩,
  ⟨4855, 465, 937, [⟨0, 937⟩]⟩,
  ⟨4856, 465, 937, [⟨0, 937⟩]⟩,
  ⟨4857, 465, 936, [⟨0, 936⟩]⟩,
  ⟨4858, 466, 936, [⟨0, 936⟩]⟩,
  ⟨4859, 466, 935, [⟨0, 935⟩]⟩,
  ⟨4860, 466, 935, [⟨0, 935⟩]⟩,
  ⟨4861, 467, 934, [⟨0, 934⟩]⟩,
  ⟨4862, 467, 933, [⟨0, 933⟩]⟩,
  ⟨4863, 467, 933, [⟨0, 933⟩]⟩,
  ⟨4864, 467, 933, [⟨0, 933⟩]⟩,
  ⟨4865, 468, 932, [⟨0, 932⟩]⟩,
  ⟨4866, 468, 931, [⟨0, 931⟩]⟩,
  ⟨4867, 468, 930, [⟨0, 930⟩]⟩,
  ⟨4868, 469, 930, [⟨0, 930⟩]⟩,
  ⟨4869, 469, 929, [⟨0, 929⟩]⟩,
  ⟨4870, 469, 928, [⟨0, 928⟩]⟩,
  ⟨4871, 469, 928, [⟨0, 928⟩]⟩,
  ⟨4872, 470, 927, [⟨0, 927⟩]⟩,
  ⟨4873, 470, 927, [⟨0, 927⟩]⟩,
  ⟨4874, 470, 926, [⟨0, 926⟩]⟩,
  ⟨4875, 471, 926, [⟨0, 926⟩]⟩,
  ⟨4876, 471, 925, [⟨0, 925⟩]⟩,
  ⟨4877, 471, 924, [⟨0, 924⟩]⟩,
  ⟨4878, 472, 924, [⟨0, 924⟩]⟩,
  ⟨4879, 472, 923, [⟨0, 923⟩]⟩,
  ⟨4880, 472, 923, [⟨0, 923⟩]⟩,
  ⟨4881, 472, 922, [⟨0, 922⟩]⟩,
  ⟨4882, 473, 922, [⟨0, 922⟩]⟩,
  ⟨4883, 473, 922, [⟨0, 922⟩]⟩,
  ⟨4884, 473, 921, [⟨0, 921⟩]⟩,
  ⟨4885, 474, 921, [⟨0, 921⟩]⟩
]

private theorem rowsK5J4W4850_checked :
    rowsK5J4W4850.all (checkProductTerminalRow 3746 5 4) = true := by
  decide +kernel

private theorem rowsK5J4W4850_indices :
    rowsK5J4W4850.map ProductTerminalWeightRow.weight = List.range' 4850 36 := by
  decide +kernel

private theorem rows_k5_j4_w4850_covered {w : ℕ} (hwLo : 4850 ≤ w) (hwHi : w < 4886) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 3746 5 4 row = true := by
  exact product_row_covered_of_range rowsK5J4W4850_checked rowsK5J4W4850_indices hwLo hwHi

private def rowsK5J4W4886 : List ProductTerminalWeightRow := [
  ⟨4886, 474, 919, [⟨0, 919⟩]⟩,
  ⟨4887, 474, 919, [⟨0, 919⟩]⟩,
  ⟨4888, 474, 918, [⟨0, 918⟩]⟩,
  ⟨4889, 475, 917, [⟨0, 917⟩]⟩,
  ⟨4890, 475, 917, [⟨0, 917⟩]⟩,
  ⟨4891, 475, 916, [⟨0, 916⟩]⟩,
  ⟨4892, 476, 916, [⟨0, 916⟩]⟩,
  ⟨4893, 476, 915, [⟨0, 915⟩]⟩,
  ⟨4894, 476, 914, [⟨0, 914⟩]⟩,
  ⟨4895, 476, 914, [⟨0, 914⟩]⟩,
  ⟨4896, 477, 913, [⟨0, 913⟩]⟩,
  ⟨4897, 477, 913, [⟨0, 913⟩]⟩,
  ⟨4898, 477, 912, [⟨0, 912⟩]⟩,
  ⟨4899, 478, 912, [⟨0, 912⟩]⟩,
  ⟨4900, 478, 911, [⟨0, 911⟩]⟩,
  ⟨4901, 478, 911, [⟨0, 911⟩]⟩,
  ⟨4902, 478, 910, [⟨0, 910⟩]⟩,
  ⟨4903, 479, 910, [⟨0, 910⟩]⟩,
  ⟨4904, 479, 909, [⟨0, 909⟩]⟩,
  ⟨4905, 479, 908, [⟨0, 908⟩]⟩,
  ⟨4906, 480, 908, [⟨0, 908⟩]⟩,
  ⟨4907, 480, 907, [⟨0, 907⟩]⟩,
  ⟨4908, 480, 906, [⟨0, 906⟩]⟩,
  ⟨4909, 480, 906, [⟨0, 906⟩]⟩,
  ⟨4910, 481, 905, [⟨0, 905⟩]⟩,
  ⟨4911, 481, 905, [⟨0, 905⟩]⟩,
  ⟨4912, 481, 904, [⟨0, 904⟩]⟩,
  ⟨4913, 482, 904, [⟨0, 904⟩]⟩,
  ⟨4914, 482, 903, [⟨0, 903⟩]⟩,
  ⟨4915, 482, 902, [⟨0, 902⟩]⟩,
  ⟨4916, 483, 902, [⟨0, 902⟩]⟩,
  ⟨4917, 483, 901, [⟨0, 901⟩]⟩,
  ⟨4918, 483, 901, [⟨0, 901⟩]⟩,
  ⟨4919, 483, 901, [⟨0, 901⟩]⟩,
  ⟨4920, 484, 901, [⟨0, 901⟩]⟩,
  ⟨4921, 484, 899, [⟨0, 899⟩]⟩
]

private theorem rowsK5J4W4886_checked :
    rowsK5J4W4886.all (checkProductTerminalRow 3746 5 4) = true := by
  decide +kernel

private theorem rowsK5J4W4886_indices :
    rowsK5J4W4886.map ProductTerminalWeightRow.weight = List.range' 4886 36 := by
  decide +kernel

private theorem rows_k5_j4_w4886_covered {w : ℕ} (hwLo : 4886 ≤ w) (hwHi : w < 4922) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 3746 5 4 row = true := by
  exact product_row_covered_of_range rowsK5J4W4886_checked rowsK5J4W4886_indices hwLo hwHi

private def rowsK5J4W4922 : List ProductTerminalWeightRow := [
  ⟨4922, 484, 899, [⟨0, 899⟩]⟩,
  ⟨4923, 485, 898, [⟨0, 898⟩]⟩,
  ⟨4924, 485, 897, [⟨0, 897⟩]⟩,
  ⟨4925, 485, 897, [⟨0, 897⟩]⟩,
  ⟨4926, 485, 897, [⟨0, 897⟩]⟩,
  ⟨4927, 486, 896, [⟨0, 896⟩]⟩,
  ⟨4928, 486, 895, [⟨0, 895⟩]⟩,
  ⟨4929, 486, 894, [⟨0, 894⟩]⟩,
  ⟨4930, 487, 894, [⟨0, 894⟩]⟩,
  ⟨4931, 487, 893, [⟨0, 893⟩]⟩,
  ⟨4932, 487, 892, [⟨0, 892⟩]⟩,
  ⟨4933, 487, 892, [⟨0, 892⟩]⟩,
  ⟨4934, 487, 891, [⟨0, 891⟩]⟩
]

private theorem rowsK5J4W4922_checked :
    rowsK5J4W4922.all (checkProductTerminalRow 3746 5 4) = true := by
  decide +kernel

private theorem rowsK5J4W4922_indices :
    rowsK5J4W4922.map ProductTerminalWeightRow.weight = List.range' 4922 13 := by
  decide +kernel

private theorem rows_k5_j4_w4922_covered {w : ℕ} (hwLo : 4922 ≤ w) (hwHi : w < 4935) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 3746 5 4 row = true := by
  exact product_row_covered_of_range rowsK5J4W4922_checked rowsK5J4W4922_indices hwLo hwHi

theorem product_rows_k5_j4_covered3746 {w : ℕ} (hwLo : 4598 ≤ w) (hwHi : w < 4935) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 3746 5 4 row = true := by
  by_cases hBefore4634 : w < 4634
  · exact rows_k5_j4_w4598_covered hwLo hBefore4634
  by_cases hBefore4670 : w < 4670
  · exact rows_k5_j4_w4634_covered (Nat.le_of_not_gt hBefore4634) hBefore4670
  by_cases hBefore4706 : w < 4706
  · exact rows_k5_j4_w4670_covered (Nat.le_of_not_gt hBefore4670) hBefore4706
  by_cases hBefore4742 : w < 4742
  · exact rows_k5_j4_w4706_covered (Nat.le_of_not_gt hBefore4706) hBefore4742
  by_cases hBefore4778 : w < 4778
  · exact rows_k5_j4_w4742_covered (Nat.le_of_not_gt hBefore4742) hBefore4778
  by_cases hBefore4814 : w < 4814
  · exact rows_k5_j4_w4778_covered (Nat.le_of_not_gt hBefore4778) hBefore4814
  by_cases hBefore4850 : w < 4850
  · exact rows_k5_j4_w4814_covered (Nat.le_of_not_gt hBefore4814) hBefore4850
  by_cases hBefore4886 : w < 4886
  · exact rows_k5_j4_w4850_covered (Nat.le_of_not_gt hBefore4850) hBefore4886
  by_cases hBefore4922 : w < 4922
  · exact rows_k5_j4_w4886_covered (Nat.le_of_not_gt hBefore4886) hBefore4922
  exact rows_k5_j4_w4922_covered (Nat.le_of_not_gt hBefore4922) hwHi

end OMA.Erdos1052Z11ProductTerminalRows3746
