import Erdos1052Z11ProductTerminalRowCoverage

namespace OMA.Erdos1052Z11ProductTerminalRows3722

open OMA.Erdos1052Z11ProductTerminalChecks (ProductTerminalWeightRow checkProductTerminalRow)

open OMA.Erdos1052Z11ProductTerminalRowCoverage (product_row_covered_of_range)

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 12000

private def rowsK5J2W4598 : List ProductTerminalWeightRow := [
  ⟨4598, 391, 1062, [⟨0, 1062⟩]⟩,
  ⟨4599, 391, 1061, [⟨0, 1061⟩]⟩,
  ⟨4600, 391, 1061, [⟨0, 1061⟩]⟩,
  ⟨4601, 391, 1060, [⟨0, 1060⟩]⟩,
  ⟨4602, 392, 1060, [⟨0, 1060⟩]⟩,
  ⟨4603, 392, 1059, [⟨0, 1059⟩]⟩,
  ⟨4604, 392, 1058, [⟨0, 1058⟩]⟩,
  ⟨4605, 393, 1058, [⟨0, 1058⟩]⟩,
  ⟨4606, 393, 1057, [⟨0, 1057⟩]⟩,
  ⟨4607, 393, 1056, [⟨0, 1056⟩]⟩,
  ⟨4608, 393, 1056, [⟨0, 1056⟩]⟩,
  ⟨4609, 394, 1056, [⟨0, 1056⟩]⟩,
  ⟨4610, 394, 1055, [⟨0, 1055⟩]⟩,
  ⟨4611, 394, 1054, [⟨0, 1054⟩]⟩,
  ⟨4612, 395, 1054, [⟨0, 1054⟩]⟩,
  ⟨4613, 395, 1054, [⟨0, 1054⟩]⟩,
  ⟨4614, 395, 1053, [⟨0, 1053⟩]⟩,
  ⟨4615, 395, 1052, [⟨0, 1052⟩]⟩,
  ⟨4616, 396, 1051, [⟨0, 1051⟩]⟩,
  ⟨4617, 396, 1051, [⟨0, 1051⟩]⟩,
  ⟨4618, 396, 1051, [⟨0, 1051⟩]⟩,
  ⟨4619, 397, 1050, [⟨0, 1050⟩]⟩,
  ⟨4620, 397, 1050, [⟨0, 1050⟩]⟩,
  ⟨4621, 397, 1049, [⟨0, 1049⟩]⟩,
  ⟨4622, 398, 1048, [⟨0, 1048⟩]⟩,
  ⟨4623, 398, 1047, [⟨0, 1047⟩]⟩,
  ⟨4624, 398, 1047, [⟨0, 1047⟩]⟩,
  ⟨4625, 398, 1046, [⟨0, 1046⟩]⟩,
  ⟨4626, 399, 1046, [⟨0, 1046⟩]⟩,
  ⟨4627, 399, 1045, [⟨0, 1045⟩]⟩,
  ⟨4628, 399, 1045, [⟨0, 1045⟩]⟩,
  ⟨4629, 400, 1044, [⟨0, 1044⟩]⟩,
  ⟨4630, 400, 1044, [⟨0, 1044⟩]⟩,
  ⟨4631, 400, 1043, [⟨0, 1043⟩]⟩,
  ⟨4632, 400, 1042, [⟨0, 1042⟩]⟩,
  ⟨4633, 401, 1041, [⟨0, 1041⟩]⟩
]

private theorem rowsK5J2W4598_checked :
    rowsK5J2W4598.all (checkProductTerminalRow 3722 5 2) = true := by
  decide +kernel

private theorem rowsK5J2W4598_indices :
    rowsK5J2W4598.map ProductTerminalWeightRow.weight = List.range' 4598 36 := by
  decide +kernel

private theorem rows_k5_j2_w4598_covered {w : ℕ} (hwLo : 4598 ≤ w) (hwHi : w < 4634) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 3722 5 2 row = true := by
  exact product_row_covered_of_range rowsK5J2W4598_checked rowsK5J2W4598_indices hwLo hwHi

private def rowsK5J2W4634 : List ProductTerminalWeightRow := [
  ⟨4634, 401, 1041, [⟨0, 1041⟩]⟩,
  ⟨4635, 401, 1040, [⟨0, 1040⟩]⟩,
  ⟨4636, 402, 1040, [⟨0, 1040⟩]⟩,
  ⟨4637, 402, 1039, [⟨0, 1039⟩]⟩,
  ⟨4638, 402, 1039, [⟨0, 1039⟩]⟩,
  ⟨4639, 402, 1038, [⟨0, 1038⟩]⟩,
  ⟨4640, 403, 1038, [⟨0, 1038⟩]⟩,
  ⟨4641, 403, 1037, [⟨0, 1037⟩]⟩,
  ⟨4642, 403, 1036, [⟨0, 1036⟩]⟩,
  ⟨4643, 404, 1036, [⟨0, 1036⟩]⟩,
  ⟨4644, 404, 1035, [⟨0, 1035⟩]⟩,
  ⟨4645, 404, 1034, [⟨0, 1034⟩]⟩,
  ⟨4646, 404, 1034, [⟨0, 1034⟩]⟩,
  ⟨4647, 405, 1034, [⟨0, 1034⟩]⟩,
  ⟨4648, 405, 1033, [⟨0, 1033⟩]⟩,
  ⟨4649, 405, 1033, [⟨0, 1033⟩]⟩,
  ⟨4650, 406, 1032, [⟨0, 1032⟩]⟩,
  ⟨4651, 406, 1032, [⟨0, 1032⟩]⟩,
  ⟨4652, 406, 1032, [⟨0, 1032⟩]⟩,
  ⟨4653, 406, 1031, [⟨0, 1031⟩]⟩,
  ⟨4654, 407, 1029, [⟨0, 1029⟩]⟩,
  ⟨4655, 407, 1029, [⟨0, 1029⟩]⟩,
  ⟨4656, 407, 1028, [⟨0, 1028⟩]⟩,
  ⟨4657, 408, 1028, [⟨0, 1028⟩]⟩,
  ⟨4658, 408, 1028, [⟨0, 1028⟩]⟩,
  ⟨4659, 408, 1027, [⟨0, 1027⟩]⟩,
  ⟨4660, 409, 1026, [⟨0, 1026⟩]⟩,
  ⟨4661, 409, 1025, [⟨0, 1025⟩]⟩,
  ⟨4662, 409, 1025, [⟨0, 1025⟩]⟩,
  ⟨4663, 409, 1024, [⟨0, 1024⟩]⟩,
  ⟨4664, 410, 1023, [⟨0, 1023⟩]⟩,
  ⟨4665, 410, 1023, [⟨0, 1023⟩]⟩,
  ⟨4666, 410, 1023, [⟨0, 1023⟩]⟩,
  ⟨4667, 411, 1023, [⟨0, 1023⟩]⟩,
  ⟨4668, 411, 1022, [⟨0, 1022⟩]⟩,
  ⟨4669, 411, 1022, [⟨0, 1022⟩]⟩
]

private theorem rowsK5J2W4634_checked :
    rowsK5J2W4634.all (checkProductTerminalRow 3722 5 2) = true := by
  decide +kernel

private theorem rowsK5J2W4634_indices :
    rowsK5J2W4634.map ProductTerminalWeightRow.weight = List.range' 4634 36 := by
  decide +kernel

private theorem rows_k5_j2_w4634_covered {w : ℕ} (hwLo : 4634 ≤ w) (hwHi : w < 4670) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 3722 5 2 row = true := by
  exact product_row_covered_of_range rowsK5J2W4634_checked rowsK5J2W4634_indices hwLo hwHi

private def rowsK5J2W4670 : List ProductTerminalWeightRow := [
  ⟨4670, 411, 1020, [⟨0, 1020⟩]⟩,
  ⟨4671, 412, 1020, [⟨0, 1020⟩]⟩,
  ⟨4672, 412, 1020, [⟨0, 1020⟩]⟩,
  ⟨4673, 412, 1018, [⟨0, 1018⟩]⟩,
  ⟨4674, 413, 1018, [⟨0, 1018⟩]⟩,
  ⟨4675, 413, 1018, [⟨0, 1018⟩]⟩,
  ⟨4676, 413, 1017, [⟨0, 1017⟩]⟩,
  ⟨4677, 413, 1016, [⟨0, 1016⟩]⟩,
  ⟨4678, 414, 1016, [⟨0, 1016⟩]⟩,
  ⟨4679, 414, 1015, [⟨0, 1015⟩]⟩,
  ⟨4680, 414, 1015, [⟨0, 1015⟩]⟩,
  ⟨4681, 415, 1015, [⟨0, 1015⟩]⟩,
  ⟨4682, 415, 1015, [⟨0, 1015⟩]⟩,
  ⟨4683, 415, 1014, [⟨0, 1014⟩]⟩,
  ⟨4684, 415, 1012, [⟨0, 1012⟩]⟩,
  ⟨4685, 416, 1012, [⟨0, 1012⟩]⟩,
  ⟨4686, 416, 1011, [⟨0, 1011⟩]⟩,
  ⟨4687, 416, 1010, [⟨0, 1010⟩]⟩,
  ⟨4688, 417, 1010, [⟨0, 1010⟩]⟩,
  ⟨4689, 417, 1010, [⟨0, 1010⟩]⟩,
  ⟨4690, 417, 1009, [⟨0, 1009⟩]⟩,
  ⟨4691, 417, 1008, [⟨0, 1008⟩]⟩,
  ⟨4692, 418, 1007, [⟨0, 1007⟩]⟩,
  ⟨4693, 418, 1007, [⟨0, 1007⟩]⟩,
  ⟨4694, 418, 1006, [⟨0, 1006⟩]⟩,
  ⟨4695, 419, 1006, [⟨0, 1006⟩]⟩,
  ⟨4696, 419, 1005, [⟨0, 1005⟩]⟩,
  ⟨4697, 419, 1004, [⟨0, 1004⟩]⟩,
  ⟨4698, 419, 1004, [⟨0, 1004⟩]⟩,
  ⟨4699, 420, 1003, [⟨0, 1003⟩]⟩,
  ⟨4700, 420, 1003, [⟨0, 1003⟩]⟩,
  ⟨4701, 420, 1003, [⟨0, 1003⟩]⟩,
  ⟨4702, 421, 1002, [⟨0, 1002⟩]⟩,
  ⟨4703, 421, 1001, [⟨0, 1001⟩]⟩,
  ⟨4704, 421, 1000, [⟨0, 1000⟩]⟩,
  ⟨4705, 422, 1000, [⟨0, 1000⟩]⟩
]

private theorem rowsK5J2W4670_checked :
    rowsK5J2W4670.all (checkProductTerminalRow 3722 5 2) = true := by
  decide +kernel

private theorem rowsK5J2W4670_indices :
    rowsK5J2W4670.map ProductTerminalWeightRow.weight = List.range' 4670 36 := by
  decide +kernel

private theorem rows_k5_j2_w4670_covered {w : ℕ} (hwLo : 4670 ≤ w) (hwHi : w < 4706) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 3722 5 2 row = true := by
  exact product_row_covered_of_range rowsK5J2W4670_checked rowsK5J2W4670_indices hwLo hwHi

private def rowsK5J2W4706 : List ProductTerminalWeightRow := [
  ⟨4706, 422, 1000, [⟨0, 1000⟩]⟩,
  ⟨4707, 422, 999, [⟨0, 999⟩]⟩,
  ⟨4708, 422, 998, [⟨0, 998⟩]⟩,
  ⟨4709, 423, 998, [⟨0, 998⟩]⟩,
  ⟨4710, 423, 998, [⟨0, 998⟩]⟩,
  ⟨4711, 423, 998, [⟨0, 998⟩]⟩,
  ⟨4712, 424, 996, [⟨0, 996⟩]⟩,
  ⟨4713, 424, 996, [⟨0, 996⟩]⟩,
  ⟨4714, 424, 995, [⟨0, 995⟩]⟩,
  ⟨4715, 424, 995, [⟨0, 995⟩]⟩,
  ⟨4716, 425, 995, [⟨0, 995⟩]⟩,
  ⟨4717, 425, 994, [⟨0, 994⟩]⟩,
  ⟨4718, 425, 994, [⟨0, 994⟩]⟩,
  ⟨4719, 426, 992, [⟨0, 992⟩]⟩,
  ⟨4720, 426, 991, [⟨0, 991⟩]⟩,
  ⟨4721, 426, 991, [⟨0, 991⟩]⟩,
  ⟨4722, 426, 991, [⟨0, 991⟩]⟩,
  ⟨4723, 427, 990, [⟨0, 990⟩]⟩,
  ⟨4724, 427, 990, [⟨0, 990⟩]⟩,
  ⟨4725, 427, 988, [⟨0, 988⟩]⟩,
  ⟨4726, 428, 988, [⟨0, 988⟩]⟩,
  ⟨4727, 428, 987, [⟨0, 987⟩]⟩,
  ⟨4728, 428, 987, [⟨0, 987⟩]⟩,
  ⟨4729, 428, 986, [⟨0, 986⟩]⟩,
  ⟨4730, 429, 986, [⟨0, 986⟩]⟩,
  ⟨4731, 429, 985, [⟨0, 985⟩]⟩,
  ⟨4732, 429, 985, [⟨0, 985⟩]⟩,
  ⟨4733, 430, 984, [⟨0, 984⟩]⟩,
  ⟨4734, 430, 983, [⟨0, 983⟩]⟩,
  ⟨4735, 430, 983, [⟨0, 983⟩]⟩,
  ⟨4736, 430, 983, [⟨0, 983⟩]⟩,
  ⟨4737, 431, 982, [⟨0, 982⟩]⟩,
  ⟨4738, 431, 982, [⟨0, 982⟩]⟩,
  ⟨4739, 431, 980, [⟨0, 980⟩]⟩,
  ⟨4740, 432, 980, [⟨0, 980⟩]⟩,
  ⟨4741, 432, 980, [⟨0, 980⟩]⟩
]

private theorem rowsK5J2W4706_checked :
    rowsK5J2W4706.all (checkProductTerminalRow 3722 5 2) = true := by
  decide +kernel

private theorem rowsK5J2W4706_indices :
    rowsK5J2W4706.map ProductTerminalWeightRow.weight = List.range' 4706 36 := by
  decide +kernel

private theorem rows_k5_j2_w4706_covered {w : ℕ} (hwLo : 4706 ≤ w) (hwHi : w < 4742) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 3722 5 2 row = true := by
  exact product_row_covered_of_range rowsK5J2W4706_checked rowsK5J2W4706_indices hwLo hwHi

private def rowsK5J2W4742 : List ProductTerminalWeightRow := [
  ⟨4742, 432, 979, [⟨0, 979⟩]⟩,
  ⟨4743, 432, 978, [⟨0, 978⟩]⟩,
  ⟨4744, 433, 978, [⟨0, 978⟩]⟩,
  ⟨4745, 433, 977, [⟨0, 977⟩]⟩,
  ⟨4746, 433, 977, [⟨0, 977⟩]⟩,
  ⟨4747, 434, 976, [⟨0, 976⟩]⟩,
  ⟨4748, 434, 975, [⟨0, 975⟩]⟩,
  ⟨4749, 434, 975, [⟨0, 975⟩]⟩,
  ⟨4750, 435, 974, [⟨0, 974⟩]⟩,
  ⟨4751, 435, 973, [⟨0, 973⟩]⟩,
  ⟨4752, 435, 973, [⟨0, 973⟩]⟩,
  ⟨4753, 435, 972, [⟨0, 972⟩]⟩,
  ⟨4754, 436, 971, [⟨0, 971⟩]⟩,
  ⟨4755, 436, 971, [⟨0, 971⟩]⟩,
  ⟨4756, 436, 971, [⟨0, 971⟩]⟩,
  ⟨4757, 437, 971, [⟨0, 971⟩]⟩,
  ⟨4758, 437, 970, [⟨0, 970⟩]⟩,
  ⟨4759, 437, 970, [⟨0, 970⟩]⟩,
  ⟨4760, 437, 968, [⟨0, 968⟩]⟩,
  ⟨4761, 438, 967, [⟨0, 967⟩]⟩,
  ⟨4762, 438, 967, [⟨0, 967⟩]⟩,
  ⟨4763, 438, 966, [⟨0, 966⟩]⟩,
  ⟨4764, 439, 966, [⟨0, 966⟩]⟩,
  ⟨4765, 439, 965, [⟨0, 965⟩]⟩,
  ⟨4766, 439, 965, [⟨0, 965⟩]⟩,
  ⟨4767, 439, 964, [⟨0, 964⟩]⟩,
  ⟨4768, 440, 964, [⟨0, 964⟩]⟩,
  ⟨4769, 440, 964, [⟨0, 964⟩]⟩,
  ⟨4770, 440, 963, [⟨0, 963⟩]⟩,
  ⟨4771, 441, 962, [⟨0, 962⟩]⟩,
  ⟨4772, 441, 962, [⟨0, 962⟩]⟩,
  ⟨4773, 441, 961, [⟨0, 961⟩]⟩,
  ⟨4774, 441, 960, [⟨0, 960⟩]⟩,
  ⟨4775, 442, 960, [⟨0, 960⟩]⟩,
  ⟨4776, 442, 959, [⟨0, 959⟩]⟩,
  ⟨4777, 442, 958, [⟨0, 958⟩]⟩
]

private theorem rowsK5J2W4742_checked :
    rowsK5J2W4742.all (checkProductTerminalRow 3722 5 2) = true := by
  decide +kernel

private theorem rowsK5J2W4742_indices :
    rowsK5J2W4742.map ProductTerminalWeightRow.weight = List.range' 4742 36 := by
  decide +kernel

private theorem rows_k5_j2_w4742_covered {w : ℕ} (hwLo : 4742 ≤ w) (hwHi : w < 4778) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 3722 5 2 row = true := by
  exact product_row_covered_of_range rowsK5J2W4742_checked rowsK5J2W4742_indices hwLo hwHi

private def rowsK5J2W4778 : List ProductTerminalWeightRow := [
  ⟨4778, 443, 958, [⟨0, 958⟩]⟩,
  ⟨4779, 443, 957, [⟨0, 957⟩]⟩,
  ⟨4780, 443, 956, [⟨0, 956⟩]⟩,
  ⟨4781, 443, 956, [⟨0, 956⟩]⟩,
  ⟨4782, 444, 956, [⟨0, 956⟩]⟩,
  ⟨4783, 444, 956, [⟨0, 956⟩]⟩,
  ⟨4784, 444, 954, [⟨0, 954⟩]⟩,
  ⟨4785, 445, 954, [⟨0, 954⟩]⟩,
  ⟨4786, 445, 953, [⟨0, 953⟩]⟩,
  ⟨4787, 445, 953, [⟨0, 953⟩]⟩,
  ⟨4788, 446, 952, [⟨0, 952⟩]⟩,
  ⟨4789, 446, 951, [⟨0, 951⟩]⟩,
  ⟨4790, 446, 951, [⟨0, 951⟩]⟩,
  ⟨4791, 446, 950, [⟨0, 950⟩]⟩,
  ⟨4792, 447, 949, [⟨0, 949⟩]⟩,
  ⟨4793, 447, 949, [⟨0, 949⟩]⟩,
  ⟨4794, 447, 949, [⟨0, 949⟩]⟩,
  ⟨4795, 448, 948, [⟨0, 948⟩]⟩,
  ⟨4796, 448, 947, [⟨0, 947⟩]⟩,
  ⟨4797, 448, 947, [⟨0, 947⟩]⟩,
  ⟨4798, 448, 946, [⟨0, 946⟩]⟩,
  ⟨4799, 449, 946, [⟨0, 946⟩]⟩,
  ⟨4800, 449, 946, [⟨0, 946⟩]⟩,
  ⟨4801, 449, 945, [⟨0, 945⟩]⟩,
  ⟨4802, 450, 944, [⟨0, 944⟩]⟩,
  ⟨4803, 450, 943, [⟨0, 943⟩]⟩,
  ⟨4804, 450, 943, [⟨0, 943⟩]⟩,
  ⟨4805, 450, 943, [⟨0, 943⟩]⟩,
  ⟨4806, 451, 942, [⟨0, 942⟩]⟩,
  ⟨4807, 451, 941, [⟨0, 941⟩]⟩,
  ⟨4808, 451, 940, [⟨0, 940⟩]⟩,
  ⟨4809, 452, 940, [⟨0, 940⟩]⟩,
  ⟨4810, 452, 939, [⟨0, 939⟩]⟩,
  ⟨4811, 452, 939, [⟨0, 939⟩]⟩,
  ⟨4812, 452, 938, [⟨0, 938⟩]⟩,
  ⟨4813, 453, 938, [⟨0, 938⟩]⟩
]

private theorem rowsK5J2W4778_checked :
    rowsK5J2W4778.all (checkProductTerminalRow 3722 5 2) = true := by
  decide +kernel

private theorem rowsK5J2W4778_indices :
    rowsK5J2W4778.map ProductTerminalWeightRow.weight = List.range' 4778 36 := by
  decide +kernel

private theorem rows_k5_j2_w4778_covered {w : ℕ} (hwLo : 4778 ≤ w) (hwHi : w < 4814) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 3722 5 2 row = true := by
  exact product_row_covered_of_range rowsK5J2W4778_checked rowsK5J2W4778_indices hwLo hwHi

private def rowsK5J2W4814 : List ProductTerminalWeightRow := [
  ⟨4814, 453, 937, [⟨0, 937⟩]⟩,
  ⟨4815, 453, 937, [⟨0, 937⟩]⟩,
  ⟨4816, 454, 936, [⟨0, 936⟩]⟩,
  ⟨4817, 454, 935, [⟨0, 935⟩]⟩,
  ⟨4818, 454, 935, [⟨0, 935⟩]⟩,
  ⟨4819, 454, 934, [⟨0, 934⟩]⟩,
  ⟨4820, 455, 933, [⟨0, 933⟩]⟩,
  ⟨4821, 455, 933, [⟨0, 933⟩]⟩,
  ⟨4822, 455, 932, [⟨0, 932⟩]⟩,
  ⟨4823, 456, 931, [⟨0, 931⟩]⟩,
  ⟨4824, 456, 931, [⟨0, 931⟩]⟩,
  ⟨4825, 456, 931, [⟨0, 931⟩]⟩,
  ⟨4826, 456, 931, [⟨0, 931⟩]⟩,
  ⟨4827, 457, 930, [⟨0, 930⟩]⟩,
  ⟨4828, 457, 929, [⟨0, 929⟩]⟩,
  ⟨4829, 457, 929, [⟨0, 929⟩]⟩,
  ⟨4830, 458, 928, [⟨0, 928⟩]⟩,
  ⟨4831, 458, 927, [⟨0, 927⟩]⟩,
  ⟨4832, 458, 926, [⟨0, 926⟩]⟩,
  ⟨4833, 459, 926, [⟨0, 926⟩]⟩,
  ⟨4834, 459, 925, [⟨0, 925⟩]⟩,
  ⟨4835, 459, 925, [⟨0, 925⟩]⟩,
  ⟨4836, 459, 924, [⟨0, 924⟩]⟩,
  ⟨4837, 460, 924, [⟨0, 924⟩]⟩,
  ⟨4838, 460, 923, [⟨0, 923⟩]⟩,
  ⟨4839, 460, 923, [⟨0, 923⟩]⟩,
  ⟨4840, 461, 922, [⟨0, 922⟩]⟩,
  ⟨4841, 461, 921, [⟨0, 921⟩]⟩,
  ⟨4842, 461, 921, [⟨0, 921⟩]⟩,
  ⟨4843, 461, 921, [⟨0, 921⟩]⟩,
  ⟨4844, 462, 920, [⟨0, 920⟩]⟩,
  ⟨4845, 462, 919, [⟨0, 919⟩]⟩,
  ⟨4846, 462, 918, [⟨0, 918⟩]⟩,
  ⟨4847, 463, 918, [⟨0, 918⟩]⟩,
  ⟨4848, 463, 918, [⟨0, 918⟩]⟩,
  ⟨4849, 463, 917, [⟨0, 917⟩]⟩
]

private theorem rowsK5J2W4814_checked :
    rowsK5J2W4814.all (checkProductTerminalRow 3722 5 2) = true := by
  decide +kernel

private theorem rowsK5J2W4814_indices :
    rowsK5J2W4814.map ProductTerminalWeightRow.weight = List.range' 4814 36 := by
  decide +kernel

private theorem rows_k5_j2_w4814_covered {w : ℕ} (hwLo : 4814 ≤ w) (hwHi : w < 4850) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 3722 5 2 row = true := by
  exact product_row_covered_of_range rowsK5J2W4814_checked rowsK5J2W4814_indices hwLo hwHi

private def rowsK5J2W4850 : List ProductTerminalWeightRow := [
  ⟨4850, 463, 917, [⟨0, 917⟩]⟩,
  ⟨4851, 464, 917, [⟨0, 917⟩]⟩,
  ⟨4852, 464, 917, [⟨0, 917⟩]⟩,
  ⟨4853, 464, 914, [⟨0, 914⟩]⟩,
  ⟨4854, 465, 914, [⟨0, 914⟩]⟩,
  ⟨4855, 465, 913, [⟨0, 913⟩]⟩,
  ⟨4856, 465, 912, [⟨0, 912⟩]⟩,
  ⟨4857, 465, 912, [⟨0, 912⟩]⟩,
  ⟨4858, 466, 912, [⟨0, 912⟩]⟩,
  ⟨4859, 466, 912, [⟨0, 912⟩]⟩,
  ⟨4860, 466, 910, [⟨0, 910⟩]⟩,
  ⟨4861, 467, 910, [⟨0, 910⟩]⟩,
  ⟨4862, 467, 909, [⟨0, 909⟩]⟩,
  ⟨4863, 467, 909, [⟨0, 909⟩]⟩,
  ⟨4864, 467, 908, [⟨0, 908⟩]⟩,
  ⟨4865, 468, 907, [⟨0, 907⟩]⟩,
  ⟨4866, 468, 907, [⟨0, 907⟩]⟩,
  ⟨4867, 468, 907, [⟨0, 907⟩]⟩,
  ⟨4868, 469, 907, [⟨0, 907⟩]⟩,
  ⟨4869, 469, 905, [⟨0, 905⟩]⟩,
  ⟨4870, 469, 905, [⟨0, 905⟩]⟩,
  ⟨4871, 469, 905, [⟨0, 905⟩]⟩,
  ⟨4872, 470, 903, [⟨0, 903⟩]⟩,
  ⟨4873, 470, 903, [⟨0, 903⟩]⟩,
  ⟨4874, 470, 903, [⟨0, 903⟩]⟩,
  ⟨4875, 471, 902, [⟨0, 902⟩]⟩,
  ⟨4876, 471, 901, [⟨0, 901⟩]⟩,
  ⟨4877, 471, 901, [⟨0, 901⟩]⟩,
  ⟨4878, 472, 900, [⟨0, 900⟩]⟩,
  ⟨4879, 472, 900, [⟨0, 900⟩]⟩,
  ⟨4880, 472, 899, [⟨0, 899⟩]⟩,
  ⟨4881, 472, 899, [⟨0, 899⟩]⟩,
  ⟨4882, 473, 898, [⟨0, 898⟩]⟩,
  ⟨4883, 473, 897, [⟨0, 897⟩]⟩,
  ⟨4884, 473, 897, [⟨0, 897⟩]⟩,
  ⟨4885, 474, 896, [⟨0, 896⟩]⟩
]

private theorem rowsK5J2W4850_checked :
    rowsK5J2W4850.all (checkProductTerminalRow 3722 5 2) = true := by
  decide +kernel

private theorem rowsK5J2W4850_indices :
    rowsK5J2W4850.map ProductTerminalWeightRow.weight = List.range' 4850 36 := by
  decide +kernel

private theorem rows_k5_j2_w4850_covered {w : ℕ} (hwLo : 4850 ≤ w) (hwHi : w < 4886) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 3722 5 2 row = true := by
  exact product_row_covered_of_range rowsK5J2W4850_checked rowsK5J2W4850_indices hwLo hwHi

private def rowsK5J2W4886 : List ProductTerminalWeightRow := [
  ⟨4886, 474, 896, [⟨0, 896⟩]⟩,
  ⟨4887, 474, 895, [⟨0, 895⟩]⟩,
  ⟨4888, 474, 895, [⟨0, 895⟩]⟩,
  ⟨4889, 475, 894, [⟨0, 894⟩]⟩,
  ⟨4890, 475, 893, [⟨0, 893⟩]⟩,
  ⟨4891, 475, 893, [⟨0, 893⟩]⟩,
  ⟨4892, 476, 893, [⟨0, 893⟩]⟩,
  ⟨4893, 476, 891, [⟨0, 891⟩]⟩,
  ⟨4894, 476, 891, [⟨0, 891⟩]⟩,
  ⟨4895, 476, 891, [⟨0, 891⟩]⟩,
  ⟨4896, 477, 890, [⟨0, 890⟩]⟩,
  ⟨4897, 477, 889, [⟨0, 889⟩]⟩,
  ⟨4898, 477, 888, [⟨0, 888⟩]⟩,
  ⟨4899, 478, 888, [⟨0, 888⟩]⟩,
  ⟨4900, 478, 888, [⟨0, 888⟩]⟩,
  ⟨4901, 478, 887, [⟨0, 887⟩]⟩,
  ⟨4902, 478, 886, [⟨0, 886⟩]⟩,
  ⟨4903, 479, 886, [⟨0, 886⟩]⟩,
  ⟨4904, 479, 885, [⟨0, 885⟩]⟩,
  ⟨4905, 479, 885, [⟨0, 885⟩]⟩,
  ⟨4906, 480, 884, [⟨0, 884⟩]⟩,
  ⟨4907, 480, 884, [⟨0, 884⟩]⟩,
  ⟨4908, 480, 883, [⟨0, 883⟩]⟩,
  ⟨4909, 480, 882, [⟨0, 882⟩]⟩,
  ⟨4910, 481, 882, [⟨0, 882⟩]⟩,
  ⟨4911, 481, 882, [⟨0, 882⟩]⟩,
  ⟨4912, 481, 881, [⟨0, 881⟩]⟩,
  ⟨4913, 482, 881, [⟨0, 881⟩]⟩,
  ⟨4914, 482, 879, [⟨0, 879⟩]⟩,
  ⟨4915, 482, 879, [⟨0, 879⟩]⟩,
  ⟨4916, 483, 878, [⟨0, 878⟩]⟩,
  ⟨4917, 483, 878, [⟨0, 878⟩]⟩,
  ⟨4918, 483, 877, [⟨0, 877⟩]⟩,
  ⟨4919, 483, 876, [⟨0, 876⟩]⟩,
  ⟨4920, 484, 875, [⟨0, 875⟩]⟩,
  ⟨4921, 484, 875, [⟨0, 875⟩]⟩
]

private theorem rowsK5J2W4886_checked :
    rowsK5J2W4886.all (checkProductTerminalRow 3722 5 2) = true := by
  decide +kernel

private theorem rowsK5J2W4886_indices :
    rowsK5J2W4886.map ProductTerminalWeightRow.weight = List.range' 4886 36 := by
  decide +kernel

private theorem rows_k5_j2_w4886_covered {w : ℕ} (hwLo : 4886 ≤ w) (hwHi : w < 4922) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 3722 5 2 row = true := by
  exact product_row_covered_of_range rowsK5J2W4886_checked rowsK5J2W4886_indices hwLo hwHi

private def rowsK5J2W4922 : List ProductTerminalWeightRow := [
  ⟨4922, 484, 874, [⟨0, 874⟩]⟩,
  ⟨4923, 485, 874, [⟨0, 874⟩]⟩,
  ⟨4924, 485, 873, [⟨0, 873⟩]⟩,
  ⟨4925, 485, 873, [⟨0, 873⟩]⟩,
  ⟨4926, 485, 872, [⟨0, 872⟩]⟩,
  ⟨4927, 486, 871, [⟨0, 871⟩]⟩,
  ⟨4928, 486, 871, [⟨0, 871⟩]⟩,
  ⟨4929, 486, 870, [⟨0, 870⟩]⟩,
  ⟨4930, 487, 870, [⟨0, 870⟩]⟩,
  ⟨4931, 487, 869, [⟨0, 869⟩]⟩,
  ⟨4932, 487, 869, [⟨0, 869⟩]⟩,
  ⟨4933, 487, 869, [⟨0, 869⟩]⟩,
  ⟨4934, 487, 868, [⟨0, 868⟩]⟩
]

private theorem rowsK5J2W4922_checked :
    rowsK5J2W4922.all (checkProductTerminalRow 3722 5 2) = true := by
  decide +kernel

private theorem rowsK5J2W4922_indices :
    rowsK5J2W4922.map ProductTerminalWeightRow.weight = List.range' 4922 13 := by
  decide +kernel

private theorem rows_k5_j2_w4922_covered {w : ℕ} (hwLo : 4922 ≤ w) (hwHi : w < 4935) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 3722 5 2 row = true := by
  exact product_row_covered_of_range rowsK5J2W4922_checked rowsK5J2W4922_indices hwLo hwHi

theorem product_rows_k5_j2_covered3722 {w : ℕ} (hwLo : 4598 ≤ w) (hwHi : w < 4935) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 3722 5 2 row = true := by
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
  ⟨4598, 391, 1062, [⟨0, 1062⟩]⟩,
  ⟨4599, 391, 1061, [⟨0, 1061⟩]⟩,
  ⟨4600, 391, 1061, [⟨0, 1061⟩]⟩,
  ⟨4601, 391, 1060, [⟨0, 1060⟩]⟩,
  ⟨4602, 392, 1060, [⟨0, 1060⟩]⟩,
  ⟨4603, 392, 1059, [⟨0, 1059⟩]⟩,
  ⟨4604, 392, 1058, [⟨0, 1058⟩]⟩,
  ⟨4605, 393, 1058, [⟨0, 1058⟩]⟩,
  ⟨4606, 393, 1057, [⟨0, 1057⟩]⟩,
  ⟨4607, 393, 1056, [⟨0, 1056⟩]⟩,
  ⟨4608, 393, 1056, [⟨0, 1056⟩]⟩,
  ⟨4609, 394, 1056, [⟨0, 1056⟩]⟩,
  ⟨4610, 394, 1055, [⟨0, 1055⟩]⟩,
  ⟨4611, 394, 1054, [⟨0, 1054⟩]⟩,
  ⟨4612, 395, 1054, [⟨0, 1054⟩]⟩,
  ⟨4613, 395, 1054, [⟨0, 1054⟩]⟩,
  ⟨4614, 395, 1053, [⟨0, 1053⟩]⟩,
  ⟨4615, 395, 1052, [⟨0, 1052⟩]⟩,
  ⟨4616, 396, 1051, [⟨0, 1051⟩]⟩,
  ⟨4617, 396, 1051, [⟨0, 1051⟩]⟩,
  ⟨4618, 396, 1051, [⟨0, 1051⟩]⟩,
  ⟨4619, 397, 1050, [⟨0, 1050⟩]⟩,
  ⟨4620, 397, 1050, [⟨0, 1050⟩]⟩,
  ⟨4621, 397, 1049, [⟨0, 1049⟩]⟩,
  ⟨4622, 398, 1048, [⟨0, 1048⟩]⟩,
  ⟨4623, 398, 1047, [⟨0, 1047⟩]⟩,
  ⟨4624, 398, 1047, [⟨0, 1047⟩]⟩,
  ⟨4625, 398, 1046, [⟨0, 1046⟩]⟩,
  ⟨4626, 399, 1046, [⟨0, 1046⟩]⟩,
  ⟨4627, 399, 1045, [⟨0, 1045⟩]⟩,
  ⟨4628, 399, 1045, [⟨0, 1045⟩]⟩,
  ⟨4629, 400, 1044, [⟨0, 1044⟩]⟩,
  ⟨4630, 400, 1044, [⟨0, 1044⟩]⟩,
  ⟨4631, 400, 1043, [⟨0, 1043⟩]⟩,
  ⟨4632, 400, 1042, [⟨0, 1042⟩]⟩,
  ⟨4633, 401, 1041, [⟨0, 1041⟩]⟩
]

private theorem rowsK5J3W4598_checked :
    rowsK5J3W4598.all (checkProductTerminalRow 3722 5 3) = true := by
  decide +kernel

private theorem rowsK5J3W4598_indices :
    rowsK5J3W4598.map ProductTerminalWeightRow.weight = List.range' 4598 36 := by
  decide +kernel

private theorem rows_k5_j3_w4598_covered {w : ℕ} (hwLo : 4598 ≤ w) (hwHi : w < 4634) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 3722 5 3 row = true := by
  exact product_row_covered_of_range rowsK5J3W4598_checked rowsK5J3W4598_indices hwLo hwHi

private def rowsK5J3W4634 : List ProductTerminalWeightRow := [
  ⟨4634, 401, 1041, [⟨0, 1041⟩]⟩,
  ⟨4635, 401, 1040, [⟨0, 1040⟩]⟩,
  ⟨4636, 402, 1040, [⟨0, 1040⟩]⟩,
  ⟨4637, 402, 1039, [⟨0, 1039⟩]⟩,
  ⟨4638, 402, 1039, [⟨0, 1039⟩]⟩,
  ⟨4639, 402, 1038, [⟨0, 1038⟩]⟩,
  ⟨4640, 403, 1038, [⟨0, 1038⟩]⟩,
  ⟨4641, 403, 1037, [⟨0, 1037⟩]⟩,
  ⟨4642, 403, 1036, [⟨0, 1036⟩]⟩,
  ⟨4643, 404, 1036, [⟨0, 1036⟩]⟩,
  ⟨4644, 404, 1035, [⟨0, 1035⟩]⟩,
  ⟨4645, 404, 1034, [⟨0, 1034⟩]⟩,
  ⟨4646, 404, 1034, [⟨0, 1034⟩]⟩,
  ⟨4647, 405, 1034, [⟨0, 1034⟩]⟩,
  ⟨4648, 405, 1033, [⟨0, 1033⟩]⟩,
  ⟨4649, 405, 1033, [⟨0, 1033⟩]⟩,
  ⟨4650, 406, 1032, [⟨0, 1032⟩]⟩,
  ⟨4651, 406, 1032, [⟨0, 1032⟩]⟩,
  ⟨4652, 406, 1032, [⟨0, 1032⟩]⟩,
  ⟨4653, 406, 1031, [⟨0, 1031⟩]⟩,
  ⟨4654, 407, 1029, [⟨0, 1029⟩]⟩,
  ⟨4655, 407, 1029, [⟨0, 1029⟩]⟩,
  ⟨4656, 407, 1028, [⟨0, 1028⟩]⟩,
  ⟨4657, 408, 1028, [⟨0, 1028⟩]⟩,
  ⟨4658, 408, 1028, [⟨0, 1028⟩]⟩,
  ⟨4659, 408, 1027, [⟨0, 1027⟩]⟩,
  ⟨4660, 409, 1026, [⟨0, 1026⟩]⟩,
  ⟨4661, 409, 1025, [⟨0, 1025⟩]⟩,
  ⟨4662, 409, 1025, [⟨0, 1025⟩]⟩,
  ⟨4663, 409, 1024, [⟨0, 1024⟩]⟩,
  ⟨4664, 410, 1023, [⟨0, 1023⟩]⟩,
  ⟨4665, 410, 1023, [⟨0, 1023⟩]⟩,
  ⟨4666, 410, 1023, [⟨0, 1023⟩]⟩,
  ⟨4667, 411, 1023, [⟨0, 1023⟩]⟩,
  ⟨4668, 411, 1022, [⟨0, 1022⟩]⟩,
  ⟨4669, 411, 1022, [⟨0, 1022⟩]⟩
]

private theorem rowsK5J3W4634_checked :
    rowsK5J3W4634.all (checkProductTerminalRow 3722 5 3) = true := by
  decide +kernel

private theorem rowsK5J3W4634_indices :
    rowsK5J3W4634.map ProductTerminalWeightRow.weight = List.range' 4634 36 := by
  decide +kernel

private theorem rows_k5_j3_w4634_covered {w : ℕ} (hwLo : 4634 ≤ w) (hwHi : w < 4670) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 3722 5 3 row = true := by
  exact product_row_covered_of_range rowsK5J3W4634_checked rowsK5J3W4634_indices hwLo hwHi

private def rowsK5J3W4670 : List ProductTerminalWeightRow := [
  ⟨4670, 411, 1020, [⟨0, 1020⟩]⟩,
  ⟨4671, 412, 1020, [⟨0, 1020⟩]⟩,
  ⟨4672, 412, 1020, [⟨0, 1020⟩]⟩,
  ⟨4673, 412, 1018, [⟨0, 1018⟩]⟩,
  ⟨4674, 413, 1018, [⟨0, 1018⟩]⟩,
  ⟨4675, 413, 1018, [⟨0, 1018⟩]⟩,
  ⟨4676, 413, 1017, [⟨0, 1017⟩]⟩,
  ⟨4677, 413, 1016, [⟨0, 1016⟩]⟩,
  ⟨4678, 414, 1016, [⟨0, 1016⟩]⟩,
  ⟨4679, 414, 1015, [⟨0, 1015⟩]⟩,
  ⟨4680, 414, 1015, [⟨0, 1015⟩]⟩,
  ⟨4681, 415, 1015, [⟨0, 1015⟩]⟩,
  ⟨4682, 415, 1015, [⟨0, 1015⟩]⟩,
  ⟨4683, 415, 1014, [⟨0, 1014⟩]⟩,
  ⟨4684, 415, 1012, [⟨0, 1012⟩]⟩,
  ⟨4685, 416, 1012, [⟨0, 1012⟩]⟩,
  ⟨4686, 416, 1011, [⟨0, 1011⟩]⟩,
  ⟨4687, 416, 1010, [⟨0, 1010⟩]⟩,
  ⟨4688, 417, 1010, [⟨0, 1010⟩]⟩,
  ⟨4689, 417, 1010, [⟨0, 1010⟩]⟩,
  ⟨4690, 417, 1009, [⟨0, 1009⟩]⟩,
  ⟨4691, 417, 1008, [⟨0, 1008⟩]⟩,
  ⟨4692, 418, 1007, [⟨0, 1007⟩]⟩,
  ⟨4693, 418, 1007, [⟨0, 1007⟩]⟩,
  ⟨4694, 418, 1006, [⟨0, 1006⟩]⟩,
  ⟨4695, 419, 1006, [⟨0, 1006⟩]⟩,
  ⟨4696, 419, 1005, [⟨0, 1005⟩]⟩,
  ⟨4697, 419, 1004, [⟨0, 1004⟩]⟩,
  ⟨4698, 419, 1004, [⟨0, 1004⟩]⟩,
  ⟨4699, 420, 1003, [⟨0, 1003⟩]⟩,
  ⟨4700, 420, 1003, [⟨0, 1003⟩]⟩,
  ⟨4701, 420, 1003, [⟨0, 1003⟩]⟩,
  ⟨4702, 421, 1002, [⟨0, 1002⟩]⟩,
  ⟨4703, 421, 1001, [⟨0, 1001⟩]⟩,
  ⟨4704, 421, 1000, [⟨0, 1000⟩]⟩,
  ⟨4705, 422, 1000, [⟨0, 1000⟩]⟩
]

private theorem rowsK5J3W4670_checked :
    rowsK5J3W4670.all (checkProductTerminalRow 3722 5 3) = true := by
  decide +kernel

private theorem rowsK5J3W4670_indices :
    rowsK5J3W4670.map ProductTerminalWeightRow.weight = List.range' 4670 36 := by
  decide +kernel

private theorem rows_k5_j3_w4670_covered {w : ℕ} (hwLo : 4670 ≤ w) (hwHi : w < 4706) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 3722 5 3 row = true := by
  exact product_row_covered_of_range rowsK5J3W4670_checked rowsK5J3W4670_indices hwLo hwHi

private def rowsK5J3W4706 : List ProductTerminalWeightRow := [
  ⟨4706, 422, 1000, [⟨0, 1000⟩]⟩,
  ⟨4707, 422, 999, [⟨0, 999⟩]⟩,
  ⟨4708, 422, 998, [⟨0, 998⟩]⟩,
  ⟨4709, 423, 998, [⟨0, 998⟩]⟩,
  ⟨4710, 423, 998, [⟨0, 998⟩]⟩,
  ⟨4711, 423, 998, [⟨0, 998⟩]⟩,
  ⟨4712, 424, 996, [⟨0, 996⟩]⟩,
  ⟨4713, 424, 996, [⟨0, 996⟩]⟩,
  ⟨4714, 424, 995, [⟨0, 995⟩]⟩,
  ⟨4715, 424, 995, [⟨0, 995⟩]⟩,
  ⟨4716, 425, 995, [⟨0, 995⟩]⟩,
  ⟨4717, 425, 994, [⟨0, 994⟩]⟩,
  ⟨4718, 425, 994, [⟨0, 994⟩]⟩,
  ⟨4719, 426, 992, [⟨0, 992⟩]⟩,
  ⟨4720, 426, 991, [⟨0, 991⟩]⟩,
  ⟨4721, 426, 991, [⟨0, 991⟩]⟩,
  ⟨4722, 426, 991, [⟨0, 991⟩]⟩,
  ⟨4723, 427, 990, [⟨0, 990⟩]⟩,
  ⟨4724, 427, 990, [⟨0, 990⟩]⟩,
  ⟨4725, 427, 988, [⟨0, 988⟩]⟩,
  ⟨4726, 428, 988, [⟨0, 988⟩]⟩,
  ⟨4727, 428, 987, [⟨0, 987⟩]⟩,
  ⟨4728, 428, 987, [⟨0, 987⟩]⟩,
  ⟨4729, 428, 986, [⟨0, 986⟩]⟩,
  ⟨4730, 429, 986, [⟨0, 986⟩]⟩,
  ⟨4731, 429, 985, [⟨0, 985⟩]⟩,
  ⟨4732, 429, 985, [⟨0, 985⟩]⟩,
  ⟨4733, 430, 984, [⟨0, 984⟩]⟩,
  ⟨4734, 430, 983, [⟨0, 983⟩]⟩,
  ⟨4735, 430, 983, [⟨0, 983⟩]⟩,
  ⟨4736, 430, 983, [⟨0, 983⟩]⟩,
  ⟨4737, 431, 982, [⟨0, 982⟩]⟩,
  ⟨4738, 431, 982, [⟨0, 982⟩]⟩,
  ⟨4739, 431, 980, [⟨0, 980⟩]⟩,
  ⟨4740, 432, 980, [⟨0, 980⟩]⟩,
  ⟨4741, 432, 980, [⟨0, 980⟩]⟩
]

private theorem rowsK5J3W4706_checked :
    rowsK5J3W4706.all (checkProductTerminalRow 3722 5 3) = true := by
  decide +kernel

private theorem rowsK5J3W4706_indices :
    rowsK5J3W4706.map ProductTerminalWeightRow.weight = List.range' 4706 36 := by
  decide +kernel

private theorem rows_k5_j3_w4706_covered {w : ℕ} (hwLo : 4706 ≤ w) (hwHi : w < 4742) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 3722 5 3 row = true := by
  exact product_row_covered_of_range rowsK5J3W4706_checked rowsK5J3W4706_indices hwLo hwHi

private def rowsK5J3W4742 : List ProductTerminalWeightRow := [
  ⟨4742, 432, 979, [⟨0, 979⟩]⟩,
  ⟨4743, 432, 978, [⟨0, 978⟩]⟩,
  ⟨4744, 433, 978, [⟨0, 978⟩]⟩,
  ⟨4745, 433, 977, [⟨0, 977⟩]⟩,
  ⟨4746, 433, 977, [⟨0, 977⟩]⟩,
  ⟨4747, 434, 976, [⟨0, 976⟩]⟩,
  ⟨4748, 434, 975, [⟨0, 975⟩]⟩,
  ⟨4749, 434, 975, [⟨0, 975⟩]⟩,
  ⟨4750, 435, 974, [⟨0, 974⟩]⟩,
  ⟨4751, 435, 973, [⟨0, 973⟩]⟩,
  ⟨4752, 435, 973, [⟨0, 973⟩]⟩,
  ⟨4753, 435, 972, [⟨0, 972⟩]⟩,
  ⟨4754, 436, 971, [⟨0, 971⟩]⟩,
  ⟨4755, 436, 971, [⟨0, 971⟩]⟩,
  ⟨4756, 436, 971, [⟨0, 971⟩]⟩,
  ⟨4757, 437, 971, [⟨0, 971⟩]⟩,
  ⟨4758, 437, 970, [⟨0, 970⟩]⟩,
  ⟨4759, 437, 970, [⟨0, 970⟩]⟩,
  ⟨4760, 437, 968, [⟨0, 968⟩]⟩,
  ⟨4761, 438, 967, [⟨0, 967⟩]⟩,
  ⟨4762, 438, 967, [⟨0, 967⟩]⟩,
  ⟨4763, 438, 966, [⟨0, 966⟩]⟩,
  ⟨4764, 439, 966, [⟨0, 966⟩]⟩,
  ⟨4765, 439, 965, [⟨0, 965⟩]⟩,
  ⟨4766, 439, 965, [⟨0, 965⟩]⟩,
  ⟨4767, 439, 964, [⟨0, 964⟩]⟩,
  ⟨4768, 440, 964, [⟨0, 964⟩]⟩,
  ⟨4769, 440, 964, [⟨0, 964⟩]⟩,
  ⟨4770, 440, 963, [⟨0, 963⟩]⟩,
  ⟨4771, 441, 962, [⟨0, 962⟩]⟩,
  ⟨4772, 441, 962, [⟨0, 962⟩]⟩,
  ⟨4773, 441, 961, [⟨0, 961⟩]⟩,
  ⟨4774, 441, 960, [⟨0, 960⟩]⟩,
  ⟨4775, 442, 960, [⟨0, 960⟩]⟩,
  ⟨4776, 442, 959, [⟨0, 959⟩]⟩,
  ⟨4777, 442, 958, [⟨0, 958⟩]⟩
]

private theorem rowsK5J3W4742_checked :
    rowsK5J3W4742.all (checkProductTerminalRow 3722 5 3) = true := by
  decide +kernel

private theorem rowsK5J3W4742_indices :
    rowsK5J3W4742.map ProductTerminalWeightRow.weight = List.range' 4742 36 := by
  decide +kernel

private theorem rows_k5_j3_w4742_covered {w : ℕ} (hwLo : 4742 ≤ w) (hwHi : w < 4778) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 3722 5 3 row = true := by
  exact product_row_covered_of_range rowsK5J3W4742_checked rowsK5J3W4742_indices hwLo hwHi

private def rowsK5J3W4778 : List ProductTerminalWeightRow := [
  ⟨4778, 443, 958, [⟨0, 958⟩]⟩,
  ⟨4779, 443, 957, [⟨0, 957⟩]⟩,
  ⟨4780, 443, 956, [⟨0, 956⟩]⟩,
  ⟨4781, 443, 956, [⟨0, 956⟩]⟩,
  ⟨4782, 444, 956, [⟨0, 956⟩]⟩,
  ⟨4783, 444, 956, [⟨0, 956⟩]⟩,
  ⟨4784, 444, 954, [⟨0, 954⟩]⟩,
  ⟨4785, 445, 954, [⟨0, 954⟩]⟩,
  ⟨4786, 445, 953, [⟨0, 953⟩]⟩,
  ⟨4787, 445, 953, [⟨0, 953⟩]⟩,
  ⟨4788, 446, 952, [⟨0, 952⟩]⟩,
  ⟨4789, 446, 951, [⟨0, 951⟩]⟩,
  ⟨4790, 446, 951, [⟨0, 951⟩]⟩,
  ⟨4791, 446, 950, [⟨0, 950⟩]⟩,
  ⟨4792, 447, 949, [⟨0, 949⟩]⟩,
  ⟨4793, 447, 949, [⟨0, 949⟩]⟩,
  ⟨4794, 447, 949, [⟨0, 949⟩]⟩,
  ⟨4795, 448, 948, [⟨0, 948⟩]⟩,
  ⟨4796, 448, 947, [⟨0, 947⟩]⟩,
  ⟨4797, 448, 947, [⟨0, 947⟩]⟩,
  ⟨4798, 448, 946, [⟨0, 946⟩]⟩,
  ⟨4799, 449, 946, [⟨0, 946⟩]⟩,
  ⟨4800, 449, 946, [⟨0, 946⟩]⟩,
  ⟨4801, 449, 945, [⟨0, 945⟩]⟩,
  ⟨4802, 450, 944, [⟨0, 944⟩]⟩,
  ⟨4803, 450, 943, [⟨0, 943⟩]⟩,
  ⟨4804, 450, 943, [⟨0, 943⟩]⟩,
  ⟨4805, 450, 943, [⟨0, 943⟩]⟩,
  ⟨4806, 451, 942, [⟨0, 942⟩]⟩,
  ⟨4807, 451, 941, [⟨0, 941⟩]⟩,
  ⟨4808, 451, 940, [⟨0, 940⟩]⟩,
  ⟨4809, 452, 940, [⟨0, 940⟩]⟩,
  ⟨4810, 452, 939, [⟨0, 939⟩]⟩,
  ⟨4811, 452, 939, [⟨0, 939⟩]⟩,
  ⟨4812, 452, 938, [⟨0, 938⟩]⟩,
  ⟨4813, 453, 938, [⟨0, 938⟩]⟩
]

private theorem rowsK5J3W4778_checked :
    rowsK5J3W4778.all (checkProductTerminalRow 3722 5 3) = true := by
  decide +kernel

private theorem rowsK5J3W4778_indices :
    rowsK5J3W4778.map ProductTerminalWeightRow.weight = List.range' 4778 36 := by
  decide +kernel

private theorem rows_k5_j3_w4778_covered {w : ℕ} (hwLo : 4778 ≤ w) (hwHi : w < 4814) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 3722 5 3 row = true := by
  exact product_row_covered_of_range rowsK5J3W4778_checked rowsK5J3W4778_indices hwLo hwHi

private def rowsK5J3W4814 : List ProductTerminalWeightRow := [
  ⟨4814, 453, 937, [⟨0, 937⟩]⟩,
  ⟨4815, 453, 937, [⟨0, 937⟩]⟩,
  ⟨4816, 454, 936, [⟨0, 936⟩]⟩,
  ⟨4817, 454, 935, [⟨0, 935⟩]⟩,
  ⟨4818, 454, 935, [⟨0, 935⟩]⟩,
  ⟨4819, 454, 934, [⟨0, 934⟩]⟩,
  ⟨4820, 455, 933, [⟨0, 933⟩]⟩,
  ⟨4821, 455, 933, [⟨0, 933⟩]⟩,
  ⟨4822, 455, 932, [⟨0, 932⟩]⟩,
  ⟨4823, 456, 931, [⟨0, 931⟩]⟩,
  ⟨4824, 456, 931, [⟨0, 931⟩]⟩,
  ⟨4825, 456, 931, [⟨0, 931⟩]⟩,
  ⟨4826, 456, 931, [⟨0, 931⟩]⟩,
  ⟨4827, 457, 930, [⟨0, 930⟩]⟩,
  ⟨4828, 457, 929, [⟨0, 929⟩]⟩,
  ⟨4829, 457, 929, [⟨0, 929⟩]⟩,
  ⟨4830, 458, 928, [⟨0, 928⟩]⟩,
  ⟨4831, 458, 927, [⟨0, 927⟩]⟩,
  ⟨4832, 458, 926, [⟨0, 926⟩]⟩,
  ⟨4833, 459, 926, [⟨0, 926⟩]⟩,
  ⟨4834, 459, 925, [⟨0, 925⟩]⟩,
  ⟨4835, 459, 925, [⟨0, 925⟩]⟩,
  ⟨4836, 459, 924, [⟨0, 924⟩]⟩,
  ⟨4837, 460, 924, [⟨0, 924⟩]⟩,
  ⟨4838, 460, 923, [⟨0, 923⟩]⟩,
  ⟨4839, 460, 923, [⟨0, 923⟩]⟩,
  ⟨4840, 461, 922, [⟨0, 922⟩]⟩,
  ⟨4841, 461, 921, [⟨0, 921⟩]⟩,
  ⟨4842, 461, 921, [⟨0, 921⟩]⟩,
  ⟨4843, 461, 921, [⟨0, 921⟩]⟩,
  ⟨4844, 462, 920, [⟨0, 920⟩]⟩,
  ⟨4845, 462, 919, [⟨0, 919⟩]⟩,
  ⟨4846, 462, 918, [⟨0, 918⟩]⟩,
  ⟨4847, 463, 918, [⟨0, 918⟩]⟩,
  ⟨4848, 463, 918, [⟨0, 918⟩]⟩,
  ⟨4849, 463, 917, [⟨0, 917⟩]⟩
]

private theorem rowsK5J3W4814_checked :
    rowsK5J3W4814.all (checkProductTerminalRow 3722 5 3) = true := by
  decide +kernel

private theorem rowsK5J3W4814_indices :
    rowsK5J3W4814.map ProductTerminalWeightRow.weight = List.range' 4814 36 := by
  decide +kernel

private theorem rows_k5_j3_w4814_covered {w : ℕ} (hwLo : 4814 ≤ w) (hwHi : w < 4850) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 3722 5 3 row = true := by
  exact product_row_covered_of_range rowsK5J3W4814_checked rowsK5J3W4814_indices hwLo hwHi

private def rowsK5J3W4850 : List ProductTerminalWeightRow := [
  ⟨4850, 463, 917, [⟨0, 917⟩]⟩,
  ⟨4851, 464, 917, [⟨0, 917⟩]⟩,
  ⟨4852, 464, 917, [⟨0, 917⟩]⟩,
  ⟨4853, 464, 914, [⟨0, 914⟩]⟩,
  ⟨4854, 465, 914, [⟨0, 914⟩]⟩,
  ⟨4855, 465, 913, [⟨0, 913⟩]⟩,
  ⟨4856, 465, 912, [⟨0, 912⟩]⟩,
  ⟨4857, 465, 912, [⟨0, 912⟩]⟩,
  ⟨4858, 466, 912, [⟨0, 912⟩]⟩,
  ⟨4859, 466, 912, [⟨0, 912⟩]⟩,
  ⟨4860, 466, 910, [⟨0, 910⟩]⟩,
  ⟨4861, 467, 910, [⟨0, 910⟩]⟩,
  ⟨4862, 467, 909, [⟨0, 909⟩]⟩,
  ⟨4863, 467, 909, [⟨0, 909⟩]⟩,
  ⟨4864, 467, 908, [⟨0, 908⟩]⟩,
  ⟨4865, 468, 907, [⟨0, 907⟩]⟩,
  ⟨4866, 468, 907, [⟨0, 907⟩]⟩,
  ⟨4867, 468, 907, [⟨0, 907⟩]⟩,
  ⟨4868, 469, 907, [⟨0, 907⟩]⟩,
  ⟨4869, 469, 905, [⟨0, 905⟩]⟩,
  ⟨4870, 469, 905, [⟨0, 905⟩]⟩,
  ⟨4871, 469, 905, [⟨0, 905⟩]⟩,
  ⟨4872, 470, 903, [⟨0, 903⟩]⟩,
  ⟨4873, 470, 903, [⟨0, 903⟩]⟩,
  ⟨4874, 470, 903, [⟨0, 903⟩]⟩,
  ⟨4875, 471, 902, [⟨0, 902⟩]⟩,
  ⟨4876, 471, 901, [⟨0, 901⟩]⟩,
  ⟨4877, 471, 901, [⟨0, 901⟩]⟩,
  ⟨4878, 472, 900, [⟨0, 900⟩]⟩,
  ⟨4879, 472, 900, [⟨0, 900⟩]⟩,
  ⟨4880, 472, 899, [⟨0, 899⟩]⟩,
  ⟨4881, 472, 899, [⟨0, 899⟩]⟩,
  ⟨4882, 473, 898, [⟨0, 898⟩]⟩,
  ⟨4883, 473, 897, [⟨0, 897⟩]⟩,
  ⟨4884, 473, 897, [⟨0, 897⟩]⟩,
  ⟨4885, 474, 896, [⟨0, 896⟩]⟩
]

private theorem rowsK5J3W4850_checked :
    rowsK5J3W4850.all (checkProductTerminalRow 3722 5 3) = true := by
  decide +kernel

private theorem rowsK5J3W4850_indices :
    rowsK5J3W4850.map ProductTerminalWeightRow.weight = List.range' 4850 36 := by
  decide +kernel

private theorem rows_k5_j3_w4850_covered {w : ℕ} (hwLo : 4850 ≤ w) (hwHi : w < 4886) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 3722 5 3 row = true := by
  exact product_row_covered_of_range rowsK5J3W4850_checked rowsK5J3W4850_indices hwLo hwHi

private def rowsK5J3W4886 : List ProductTerminalWeightRow := [
  ⟨4886, 474, 896, [⟨0, 896⟩]⟩,
  ⟨4887, 474, 895, [⟨0, 895⟩]⟩,
  ⟨4888, 474, 895, [⟨0, 895⟩]⟩,
  ⟨4889, 475, 894, [⟨0, 894⟩]⟩,
  ⟨4890, 475, 893, [⟨0, 893⟩]⟩,
  ⟨4891, 475, 893, [⟨0, 893⟩]⟩,
  ⟨4892, 476, 893, [⟨0, 893⟩]⟩,
  ⟨4893, 476, 891, [⟨0, 891⟩]⟩,
  ⟨4894, 476, 891, [⟨0, 891⟩]⟩,
  ⟨4895, 476, 891, [⟨0, 891⟩]⟩,
  ⟨4896, 477, 890, [⟨0, 890⟩]⟩,
  ⟨4897, 477, 889, [⟨0, 889⟩]⟩,
  ⟨4898, 477, 888, [⟨0, 888⟩]⟩,
  ⟨4899, 478, 888, [⟨0, 888⟩]⟩,
  ⟨4900, 478, 888, [⟨0, 888⟩]⟩,
  ⟨4901, 478, 887, [⟨0, 887⟩]⟩,
  ⟨4902, 478, 886, [⟨0, 886⟩]⟩,
  ⟨4903, 479, 886, [⟨0, 886⟩]⟩,
  ⟨4904, 479, 885, [⟨0, 885⟩]⟩,
  ⟨4905, 479, 885, [⟨0, 885⟩]⟩,
  ⟨4906, 480, 884, [⟨0, 884⟩]⟩,
  ⟨4907, 480, 884, [⟨0, 884⟩]⟩,
  ⟨4908, 480, 883, [⟨0, 883⟩]⟩,
  ⟨4909, 480, 882, [⟨0, 882⟩]⟩,
  ⟨4910, 481, 882, [⟨0, 882⟩]⟩,
  ⟨4911, 481, 882, [⟨0, 882⟩]⟩,
  ⟨4912, 481, 881, [⟨0, 881⟩]⟩,
  ⟨4913, 482, 881, [⟨0, 881⟩]⟩,
  ⟨4914, 482, 879, [⟨0, 879⟩]⟩,
  ⟨4915, 482, 879, [⟨0, 879⟩]⟩,
  ⟨4916, 483, 878, [⟨0, 878⟩]⟩,
  ⟨4917, 483, 878, [⟨0, 878⟩]⟩,
  ⟨4918, 483, 877, [⟨0, 877⟩]⟩,
  ⟨4919, 483, 876, [⟨0, 876⟩]⟩,
  ⟨4920, 484, 875, [⟨0, 875⟩]⟩,
  ⟨4921, 484, 875, [⟨0, 875⟩]⟩
]

private theorem rowsK5J3W4886_checked :
    rowsK5J3W4886.all (checkProductTerminalRow 3722 5 3) = true := by
  decide +kernel

private theorem rowsK5J3W4886_indices :
    rowsK5J3W4886.map ProductTerminalWeightRow.weight = List.range' 4886 36 := by
  decide +kernel

private theorem rows_k5_j3_w4886_covered {w : ℕ} (hwLo : 4886 ≤ w) (hwHi : w < 4922) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 3722 5 3 row = true := by
  exact product_row_covered_of_range rowsK5J3W4886_checked rowsK5J3W4886_indices hwLo hwHi

private def rowsK5J3W4922 : List ProductTerminalWeightRow := [
  ⟨4922, 484, 874, [⟨0, 874⟩]⟩,
  ⟨4923, 485, 874, [⟨0, 874⟩]⟩,
  ⟨4924, 485, 873, [⟨0, 873⟩]⟩,
  ⟨4925, 485, 873, [⟨0, 873⟩]⟩,
  ⟨4926, 485, 872, [⟨0, 872⟩]⟩,
  ⟨4927, 486, 871, [⟨0, 871⟩]⟩,
  ⟨4928, 486, 871, [⟨0, 871⟩]⟩,
  ⟨4929, 486, 870, [⟨0, 870⟩]⟩,
  ⟨4930, 487, 870, [⟨0, 870⟩]⟩,
  ⟨4931, 487, 869, [⟨0, 869⟩]⟩,
  ⟨4932, 487, 869, [⟨0, 869⟩]⟩,
  ⟨4933, 487, 869, [⟨0, 869⟩]⟩,
  ⟨4934, 487, 868, [⟨0, 868⟩]⟩
]

private theorem rowsK5J3W4922_checked :
    rowsK5J3W4922.all (checkProductTerminalRow 3722 5 3) = true := by
  decide +kernel

private theorem rowsK5J3W4922_indices :
    rowsK5J3W4922.map ProductTerminalWeightRow.weight = List.range' 4922 13 := by
  decide +kernel

private theorem rows_k5_j3_w4922_covered {w : ℕ} (hwLo : 4922 ≤ w) (hwHi : w < 4935) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 3722 5 3 row = true := by
  exact product_row_covered_of_range rowsK5J3W4922_checked rowsK5J3W4922_indices hwLo hwHi

theorem product_rows_k5_j3_covered3722 {w : ℕ} (hwLo : 4598 ≤ w) (hwHi : w < 4935) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 3722 5 3 row = true := by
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
  ⟨4598, 391, 1062, [⟨0, 1062⟩]⟩,
  ⟨4599, 391, 1061, [⟨0, 1061⟩]⟩,
  ⟨4600, 391, 1061, [⟨0, 1061⟩]⟩,
  ⟨4601, 391, 1060, [⟨0, 1060⟩]⟩,
  ⟨4602, 392, 1060, [⟨0, 1060⟩]⟩,
  ⟨4603, 392, 1059, [⟨0, 1059⟩]⟩,
  ⟨4604, 392, 1058, [⟨0, 1058⟩]⟩,
  ⟨4605, 393, 1058, [⟨0, 1058⟩]⟩,
  ⟨4606, 393, 1057, [⟨0, 1057⟩]⟩,
  ⟨4607, 393, 1056, [⟨0, 1056⟩]⟩,
  ⟨4608, 393, 1056, [⟨0, 1056⟩]⟩,
  ⟨4609, 394, 1056, [⟨0, 1056⟩]⟩,
  ⟨4610, 394, 1055, [⟨0, 1055⟩]⟩,
  ⟨4611, 394, 1054, [⟨0, 1054⟩]⟩,
  ⟨4612, 395, 1054, [⟨0, 1054⟩]⟩,
  ⟨4613, 395, 1054, [⟨0, 1054⟩]⟩,
  ⟨4614, 395, 1053, [⟨0, 1053⟩]⟩,
  ⟨4615, 395, 1052, [⟨0, 1052⟩]⟩,
  ⟨4616, 396, 1051, [⟨0, 1051⟩]⟩,
  ⟨4617, 396, 1051, [⟨0, 1051⟩]⟩,
  ⟨4618, 396, 1051, [⟨0, 1051⟩]⟩,
  ⟨4619, 397, 1050, [⟨0, 1050⟩]⟩,
  ⟨4620, 397, 1050, [⟨0, 1050⟩]⟩,
  ⟨4621, 397, 1049, [⟨0, 1049⟩]⟩,
  ⟨4622, 398, 1048, [⟨0, 1048⟩]⟩,
  ⟨4623, 398, 1047, [⟨0, 1047⟩]⟩,
  ⟨4624, 398, 1047, [⟨0, 1047⟩]⟩,
  ⟨4625, 398, 1046, [⟨0, 1046⟩]⟩,
  ⟨4626, 399, 1046, [⟨0, 1046⟩]⟩,
  ⟨4627, 399, 1045, [⟨0, 1045⟩]⟩,
  ⟨4628, 399, 1045, [⟨0, 1045⟩]⟩,
  ⟨4629, 400, 1044, [⟨0, 1044⟩]⟩,
  ⟨4630, 400, 1044, [⟨0, 1044⟩]⟩,
  ⟨4631, 400, 1043, [⟨0, 1043⟩]⟩,
  ⟨4632, 400, 1042, [⟨0, 1042⟩]⟩,
  ⟨4633, 401, 1041, [⟨0, 1041⟩]⟩
]

private theorem rowsK5J4W4598_checked :
    rowsK5J4W4598.all (checkProductTerminalRow 3722 5 4) = true := by
  decide +kernel

private theorem rowsK5J4W4598_indices :
    rowsK5J4W4598.map ProductTerminalWeightRow.weight = List.range' 4598 36 := by
  decide +kernel

private theorem rows_k5_j4_w4598_covered {w : ℕ} (hwLo : 4598 ≤ w) (hwHi : w < 4634) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 3722 5 4 row = true := by
  exact product_row_covered_of_range rowsK5J4W4598_checked rowsK5J4W4598_indices hwLo hwHi

private def rowsK5J4W4634 : List ProductTerminalWeightRow := [
  ⟨4634, 401, 1041, [⟨0, 1041⟩]⟩,
  ⟨4635, 401, 1040, [⟨0, 1040⟩]⟩,
  ⟨4636, 402, 1040, [⟨0, 1040⟩]⟩,
  ⟨4637, 402, 1039, [⟨0, 1039⟩]⟩,
  ⟨4638, 402, 1039, [⟨0, 1039⟩]⟩,
  ⟨4639, 402, 1038, [⟨0, 1038⟩]⟩,
  ⟨4640, 403, 1038, [⟨0, 1038⟩]⟩,
  ⟨4641, 403, 1037, [⟨0, 1037⟩]⟩,
  ⟨4642, 403, 1036, [⟨0, 1036⟩]⟩,
  ⟨4643, 404, 1036, [⟨0, 1036⟩]⟩,
  ⟨4644, 404, 1035, [⟨0, 1035⟩]⟩,
  ⟨4645, 404, 1034, [⟨0, 1034⟩]⟩,
  ⟨4646, 404, 1034, [⟨0, 1034⟩]⟩,
  ⟨4647, 405, 1034, [⟨0, 1034⟩]⟩,
  ⟨4648, 405, 1033, [⟨0, 1033⟩]⟩,
  ⟨4649, 405, 1033, [⟨0, 1033⟩]⟩,
  ⟨4650, 406, 1032, [⟨0, 1032⟩]⟩,
  ⟨4651, 406, 1032, [⟨0, 1032⟩]⟩,
  ⟨4652, 406, 1032, [⟨0, 1032⟩]⟩,
  ⟨4653, 406, 1031, [⟨0, 1031⟩]⟩,
  ⟨4654, 407, 1029, [⟨0, 1029⟩]⟩,
  ⟨4655, 407, 1029, [⟨0, 1029⟩]⟩,
  ⟨4656, 407, 1028, [⟨0, 1028⟩]⟩,
  ⟨4657, 408, 1028, [⟨0, 1028⟩]⟩,
  ⟨4658, 408, 1028, [⟨0, 1028⟩]⟩,
  ⟨4659, 408, 1027, [⟨0, 1027⟩]⟩,
  ⟨4660, 409, 1026, [⟨0, 1026⟩]⟩,
  ⟨4661, 409, 1025, [⟨0, 1025⟩]⟩,
  ⟨4662, 409, 1025, [⟨0, 1025⟩]⟩,
  ⟨4663, 409, 1024, [⟨0, 1024⟩]⟩,
  ⟨4664, 410, 1023, [⟨0, 1023⟩]⟩,
  ⟨4665, 410, 1023, [⟨0, 1023⟩]⟩,
  ⟨4666, 410, 1023, [⟨0, 1023⟩]⟩,
  ⟨4667, 411, 1023, [⟨0, 1023⟩]⟩,
  ⟨4668, 411, 1022, [⟨0, 1022⟩]⟩,
  ⟨4669, 411, 1022, [⟨0, 1022⟩]⟩
]

private theorem rowsK5J4W4634_checked :
    rowsK5J4W4634.all (checkProductTerminalRow 3722 5 4) = true := by
  decide +kernel

private theorem rowsK5J4W4634_indices :
    rowsK5J4W4634.map ProductTerminalWeightRow.weight = List.range' 4634 36 := by
  decide +kernel

private theorem rows_k5_j4_w4634_covered {w : ℕ} (hwLo : 4634 ≤ w) (hwHi : w < 4670) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 3722 5 4 row = true := by
  exact product_row_covered_of_range rowsK5J4W4634_checked rowsK5J4W4634_indices hwLo hwHi

private def rowsK5J4W4670 : List ProductTerminalWeightRow := [
  ⟨4670, 411, 1020, [⟨0, 1020⟩]⟩,
  ⟨4671, 412, 1020, [⟨0, 1020⟩]⟩,
  ⟨4672, 412, 1020, [⟨0, 1020⟩]⟩,
  ⟨4673, 412, 1018, [⟨0, 1018⟩]⟩,
  ⟨4674, 413, 1018, [⟨0, 1018⟩]⟩,
  ⟨4675, 413, 1018, [⟨0, 1018⟩]⟩,
  ⟨4676, 413, 1017, [⟨0, 1017⟩]⟩,
  ⟨4677, 413, 1016, [⟨0, 1016⟩]⟩,
  ⟨4678, 414, 1016, [⟨0, 1016⟩]⟩,
  ⟨4679, 414, 1015, [⟨0, 1015⟩]⟩,
  ⟨4680, 414, 1015, [⟨0, 1015⟩]⟩,
  ⟨4681, 415, 1015, [⟨0, 1015⟩]⟩,
  ⟨4682, 415, 1015, [⟨0, 1015⟩]⟩,
  ⟨4683, 415, 1014, [⟨0, 1014⟩]⟩,
  ⟨4684, 415, 1012, [⟨0, 1012⟩]⟩,
  ⟨4685, 416, 1012, [⟨0, 1012⟩]⟩,
  ⟨4686, 416, 1011, [⟨0, 1011⟩]⟩,
  ⟨4687, 416, 1010, [⟨0, 1010⟩]⟩,
  ⟨4688, 417, 1010, [⟨0, 1010⟩]⟩,
  ⟨4689, 417, 1010, [⟨0, 1010⟩]⟩,
  ⟨4690, 417, 1009, [⟨0, 1009⟩]⟩,
  ⟨4691, 417, 1008, [⟨0, 1008⟩]⟩,
  ⟨4692, 418, 1007, [⟨0, 1007⟩]⟩,
  ⟨4693, 418, 1007, [⟨0, 1007⟩]⟩,
  ⟨4694, 418, 1006, [⟨0, 1006⟩]⟩,
  ⟨4695, 419, 1006, [⟨0, 1006⟩]⟩,
  ⟨4696, 419, 1005, [⟨0, 1005⟩]⟩,
  ⟨4697, 419, 1004, [⟨0, 1004⟩]⟩,
  ⟨4698, 419, 1004, [⟨0, 1004⟩]⟩,
  ⟨4699, 420, 1003, [⟨0, 1003⟩]⟩,
  ⟨4700, 420, 1003, [⟨0, 1003⟩]⟩,
  ⟨4701, 420, 1003, [⟨0, 1003⟩]⟩,
  ⟨4702, 421, 1002, [⟨0, 1002⟩]⟩,
  ⟨4703, 421, 1001, [⟨0, 1001⟩]⟩,
  ⟨4704, 421, 1000, [⟨0, 1000⟩]⟩,
  ⟨4705, 422, 1000, [⟨0, 1000⟩]⟩
]

private theorem rowsK5J4W4670_checked :
    rowsK5J4W4670.all (checkProductTerminalRow 3722 5 4) = true := by
  decide +kernel

private theorem rowsK5J4W4670_indices :
    rowsK5J4W4670.map ProductTerminalWeightRow.weight = List.range' 4670 36 := by
  decide +kernel

private theorem rows_k5_j4_w4670_covered {w : ℕ} (hwLo : 4670 ≤ w) (hwHi : w < 4706) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 3722 5 4 row = true := by
  exact product_row_covered_of_range rowsK5J4W4670_checked rowsK5J4W4670_indices hwLo hwHi

private def rowsK5J4W4706 : List ProductTerminalWeightRow := [
  ⟨4706, 422, 1000, [⟨0, 1000⟩]⟩,
  ⟨4707, 422, 999, [⟨0, 999⟩]⟩,
  ⟨4708, 422, 998, [⟨0, 998⟩]⟩,
  ⟨4709, 423, 998, [⟨0, 998⟩]⟩,
  ⟨4710, 423, 998, [⟨0, 998⟩]⟩,
  ⟨4711, 423, 998, [⟨0, 998⟩]⟩,
  ⟨4712, 424, 996, [⟨0, 996⟩]⟩,
  ⟨4713, 424, 996, [⟨0, 996⟩]⟩,
  ⟨4714, 424, 995, [⟨0, 995⟩]⟩,
  ⟨4715, 424, 995, [⟨0, 995⟩]⟩,
  ⟨4716, 425, 995, [⟨0, 995⟩]⟩,
  ⟨4717, 425, 994, [⟨0, 994⟩]⟩,
  ⟨4718, 425, 994, [⟨0, 994⟩]⟩,
  ⟨4719, 426, 992, [⟨0, 992⟩]⟩,
  ⟨4720, 426, 991, [⟨0, 991⟩]⟩,
  ⟨4721, 426, 991, [⟨0, 991⟩]⟩,
  ⟨4722, 426, 991, [⟨0, 991⟩]⟩,
  ⟨4723, 427, 990, [⟨0, 990⟩]⟩,
  ⟨4724, 427, 990, [⟨0, 990⟩]⟩,
  ⟨4725, 427, 988, [⟨0, 988⟩]⟩,
  ⟨4726, 428, 988, [⟨0, 988⟩]⟩,
  ⟨4727, 428, 987, [⟨0, 987⟩]⟩,
  ⟨4728, 428, 987, [⟨0, 987⟩]⟩,
  ⟨4729, 428, 986, [⟨0, 986⟩]⟩,
  ⟨4730, 429, 986, [⟨0, 986⟩]⟩,
  ⟨4731, 429, 985, [⟨0, 985⟩]⟩,
  ⟨4732, 429, 985, [⟨0, 985⟩]⟩,
  ⟨4733, 430, 984, [⟨0, 984⟩]⟩,
  ⟨4734, 430, 983, [⟨0, 983⟩]⟩,
  ⟨4735, 430, 983, [⟨0, 983⟩]⟩,
  ⟨4736, 430, 983, [⟨0, 983⟩]⟩,
  ⟨4737, 431, 982, [⟨0, 982⟩]⟩,
  ⟨4738, 431, 982, [⟨0, 982⟩]⟩,
  ⟨4739, 431, 980, [⟨0, 980⟩]⟩,
  ⟨4740, 432, 980, [⟨0, 980⟩]⟩,
  ⟨4741, 432, 980, [⟨0, 980⟩]⟩
]

private theorem rowsK5J4W4706_checked :
    rowsK5J4W4706.all (checkProductTerminalRow 3722 5 4) = true := by
  decide +kernel

private theorem rowsK5J4W4706_indices :
    rowsK5J4W4706.map ProductTerminalWeightRow.weight = List.range' 4706 36 := by
  decide +kernel

private theorem rows_k5_j4_w4706_covered {w : ℕ} (hwLo : 4706 ≤ w) (hwHi : w < 4742) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 3722 5 4 row = true := by
  exact product_row_covered_of_range rowsK5J4W4706_checked rowsK5J4W4706_indices hwLo hwHi

private def rowsK5J4W4742 : List ProductTerminalWeightRow := [
  ⟨4742, 432, 979, [⟨0, 979⟩]⟩,
  ⟨4743, 432, 978, [⟨0, 978⟩]⟩,
  ⟨4744, 433, 978, [⟨0, 978⟩]⟩,
  ⟨4745, 433, 977, [⟨0, 977⟩]⟩,
  ⟨4746, 433, 977, [⟨0, 977⟩]⟩,
  ⟨4747, 434, 976, [⟨0, 976⟩]⟩,
  ⟨4748, 434, 975, [⟨0, 975⟩]⟩,
  ⟨4749, 434, 975, [⟨0, 975⟩]⟩,
  ⟨4750, 435, 974, [⟨0, 974⟩]⟩,
  ⟨4751, 435, 973, [⟨0, 973⟩]⟩,
  ⟨4752, 435, 973, [⟨0, 973⟩]⟩,
  ⟨4753, 435, 972, [⟨0, 972⟩]⟩,
  ⟨4754, 436, 971, [⟨0, 971⟩]⟩,
  ⟨4755, 436, 971, [⟨0, 971⟩]⟩,
  ⟨4756, 436, 971, [⟨0, 971⟩]⟩,
  ⟨4757, 437, 971, [⟨0, 971⟩]⟩,
  ⟨4758, 437, 970, [⟨0, 970⟩]⟩,
  ⟨4759, 437, 970, [⟨0, 970⟩]⟩,
  ⟨4760, 437, 968, [⟨0, 968⟩]⟩,
  ⟨4761, 438, 967, [⟨0, 967⟩]⟩,
  ⟨4762, 438, 967, [⟨0, 967⟩]⟩,
  ⟨4763, 438, 966, [⟨0, 966⟩]⟩,
  ⟨4764, 439, 966, [⟨0, 966⟩]⟩,
  ⟨4765, 439, 965, [⟨0, 965⟩]⟩,
  ⟨4766, 439, 965, [⟨0, 965⟩]⟩,
  ⟨4767, 439, 964, [⟨0, 964⟩]⟩,
  ⟨4768, 440, 964, [⟨0, 964⟩]⟩,
  ⟨4769, 440, 964, [⟨0, 964⟩]⟩,
  ⟨4770, 440, 963, [⟨0, 963⟩]⟩,
  ⟨4771, 441, 962, [⟨0, 962⟩]⟩,
  ⟨4772, 441, 962, [⟨0, 962⟩]⟩,
  ⟨4773, 441, 961, [⟨0, 961⟩]⟩,
  ⟨4774, 441, 960, [⟨0, 960⟩]⟩,
  ⟨4775, 442, 960, [⟨0, 960⟩]⟩,
  ⟨4776, 442, 959, [⟨0, 959⟩]⟩,
  ⟨4777, 442, 958, [⟨0, 958⟩]⟩
]

private theorem rowsK5J4W4742_checked :
    rowsK5J4W4742.all (checkProductTerminalRow 3722 5 4) = true := by
  decide +kernel

private theorem rowsK5J4W4742_indices :
    rowsK5J4W4742.map ProductTerminalWeightRow.weight = List.range' 4742 36 := by
  decide +kernel

private theorem rows_k5_j4_w4742_covered {w : ℕ} (hwLo : 4742 ≤ w) (hwHi : w < 4778) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 3722 5 4 row = true := by
  exact product_row_covered_of_range rowsK5J4W4742_checked rowsK5J4W4742_indices hwLo hwHi

private def rowsK5J4W4778 : List ProductTerminalWeightRow := [
  ⟨4778, 443, 958, [⟨0, 958⟩]⟩,
  ⟨4779, 443, 957, [⟨0, 957⟩]⟩,
  ⟨4780, 443, 956, [⟨0, 956⟩]⟩,
  ⟨4781, 443, 956, [⟨0, 956⟩]⟩,
  ⟨4782, 444, 956, [⟨0, 956⟩]⟩,
  ⟨4783, 444, 956, [⟨0, 956⟩]⟩,
  ⟨4784, 444, 954, [⟨0, 954⟩]⟩,
  ⟨4785, 445, 954, [⟨0, 954⟩]⟩,
  ⟨4786, 445, 953, [⟨0, 953⟩]⟩,
  ⟨4787, 445, 953, [⟨0, 953⟩]⟩,
  ⟨4788, 446, 952, [⟨0, 952⟩]⟩,
  ⟨4789, 446, 951, [⟨0, 951⟩]⟩,
  ⟨4790, 446, 951, [⟨0, 951⟩]⟩,
  ⟨4791, 446, 950, [⟨0, 950⟩]⟩,
  ⟨4792, 447, 949, [⟨0, 949⟩]⟩,
  ⟨4793, 447, 949, [⟨0, 949⟩]⟩,
  ⟨4794, 447, 949, [⟨0, 949⟩]⟩,
  ⟨4795, 448, 948, [⟨0, 948⟩]⟩,
  ⟨4796, 448, 947, [⟨0, 947⟩]⟩,
  ⟨4797, 448, 947, [⟨0, 947⟩]⟩,
  ⟨4798, 448, 946, [⟨0, 946⟩]⟩,
  ⟨4799, 449, 946, [⟨0, 946⟩]⟩,
  ⟨4800, 449, 946, [⟨0, 946⟩]⟩,
  ⟨4801, 449, 945, [⟨0, 945⟩]⟩,
  ⟨4802, 450, 944, [⟨0, 944⟩]⟩,
  ⟨4803, 450, 943, [⟨0, 943⟩]⟩,
  ⟨4804, 450, 943, [⟨0, 943⟩]⟩,
  ⟨4805, 450, 943, [⟨0, 943⟩]⟩,
  ⟨4806, 451, 942, [⟨0, 942⟩]⟩,
  ⟨4807, 451, 941, [⟨0, 941⟩]⟩,
  ⟨4808, 451, 940, [⟨0, 940⟩]⟩,
  ⟨4809, 452, 940, [⟨0, 940⟩]⟩,
  ⟨4810, 452, 939, [⟨0, 939⟩]⟩,
  ⟨4811, 452, 939, [⟨0, 939⟩]⟩,
  ⟨4812, 452, 938, [⟨0, 938⟩]⟩,
  ⟨4813, 453, 938, [⟨0, 938⟩]⟩
]

private theorem rowsK5J4W4778_checked :
    rowsK5J4W4778.all (checkProductTerminalRow 3722 5 4) = true := by
  decide +kernel

private theorem rowsK5J4W4778_indices :
    rowsK5J4W4778.map ProductTerminalWeightRow.weight = List.range' 4778 36 := by
  decide +kernel

private theorem rows_k5_j4_w4778_covered {w : ℕ} (hwLo : 4778 ≤ w) (hwHi : w < 4814) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 3722 5 4 row = true := by
  exact product_row_covered_of_range rowsK5J4W4778_checked rowsK5J4W4778_indices hwLo hwHi

private def rowsK5J4W4814 : List ProductTerminalWeightRow := [
  ⟨4814, 453, 937, [⟨0, 937⟩]⟩,
  ⟨4815, 453, 937, [⟨0, 937⟩]⟩,
  ⟨4816, 454, 936, [⟨0, 936⟩]⟩,
  ⟨4817, 454, 935, [⟨0, 935⟩]⟩,
  ⟨4818, 454, 935, [⟨0, 935⟩]⟩,
  ⟨4819, 454, 934, [⟨0, 934⟩]⟩,
  ⟨4820, 455, 933, [⟨0, 933⟩]⟩,
  ⟨4821, 455, 933, [⟨0, 933⟩]⟩,
  ⟨4822, 455, 932, [⟨0, 932⟩]⟩,
  ⟨4823, 456, 931, [⟨0, 931⟩]⟩,
  ⟨4824, 456, 931, [⟨0, 931⟩]⟩,
  ⟨4825, 456, 931, [⟨0, 931⟩]⟩,
  ⟨4826, 456, 931, [⟨0, 931⟩]⟩,
  ⟨4827, 457, 930, [⟨0, 930⟩]⟩,
  ⟨4828, 457, 929, [⟨0, 929⟩]⟩,
  ⟨4829, 457, 929, [⟨0, 929⟩]⟩,
  ⟨4830, 458, 928, [⟨0, 928⟩]⟩,
  ⟨4831, 458, 927, [⟨0, 927⟩]⟩,
  ⟨4832, 458, 926, [⟨0, 926⟩]⟩,
  ⟨4833, 459, 926, [⟨0, 926⟩]⟩,
  ⟨4834, 459, 925, [⟨0, 925⟩]⟩,
  ⟨4835, 459, 925, [⟨0, 925⟩]⟩,
  ⟨4836, 459, 924, [⟨0, 924⟩]⟩,
  ⟨4837, 460, 924, [⟨0, 924⟩]⟩,
  ⟨4838, 460, 923, [⟨0, 923⟩]⟩,
  ⟨4839, 460, 923, [⟨0, 923⟩]⟩,
  ⟨4840, 461, 922, [⟨0, 922⟩]⟩,
  ⟨4841, 461, 921, [⟨0, 921⟩]⟩,
  ⟨4842, 461, 921, [⟨0, 921⟩]⟩,
  ⟨4843, 461, 921, [⟨0, 921⟩]⟩,
  ⟨4844, 462, 920, [⟨0, 920⟩]⟩,
  ⟨4845, 462, 919, [⟨0, 919⟩]⟩,
  ⟨4846, 462, 918, [⟨0, 918⟩]⟩,
  ⟨4847, 463, 918, [⟨0, 918⟩]⟩,
  ⟨4848, 463, 918, [⟨0, 918⟩]⟩,
  ⟨4849, 463, 917, [⟨0, 917⟩]⟩
]

private theorem rowsK5J4W4814_checked :
    rowsK5J4W4814.all (checkProductTerminalRow 3722 5 4) = true := by
  decide +kernel

private theorem rowsK5J4W4814_indices :
    rowsK5J4W4814.map ProductTerminalWeightRow.weight = List.range' 4814 36 := by
  decide +kernel

private theorem rows_k5_j4_w4814_covered {w : ℕ} (hwLo : 4814 ≤ w) (hwHi : w < 4850) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 3722 5 4 row = true := by
  exact product_row_covered_of_range rowsK5J4W4814_checked rowsK5J4W4814_indices hwLo hwHi

private def rowsK5J4W4850 : List ProductTerminalWeightRow := [
  ⟨4850, 463, 917, [⟨0, 917⟩]⟩,
  ⟨4851, 464, 917, [⟨0, 917⟩]⟩,
  ⟨4852, 464, 917, [⟨0, 917⟩]⟩,
  ⟨4853, 464, 914, [⟨0, 914⟩]⟩,
  ⟨4854, 465, 914, [⟨0, 914⟩]⟩,
  ⟨4855, 465, 913, [⟨0, 913⟩]⟩,
  ⟨4856, 465, 912, [⟨0, 912⟩]⟩,
  ⟨4857, 465, 912, [⟨0, 912⟩]⟩,
  ⟨4858, 466, 912, [⟨0, 912⟩]⟩,
  ⟨4859, 466, 912, [⟨0, 912⟩]⟩,
  ⟨4860, 466, 910, [⟨0, 910⟩]⟩,
  ⟨4861, 467, 910, [⟨0, 910⟩]⟩,
  ⟨4862, 467, 909, [⟨0, 909⟩]⟩,
  ⟨4863, 467, 909, [⟨0, 909⟩]⟩,
  ⟨4864, 467, 908, [⟨0, 908⟩]⟩,
  ⟨4865, 468, 907, [⟨0, 907⟩]⟩,
  ⟨4866, 468, 907, [⟨0, 907⟩]⟩,
  ⟨4867, 468, 907, [⟨0, 907⟩]⟩,
  ⟨4868, 469, 907, [⟨0, 907⟩]⟩,
  ⟨4869, 469, 905, [⟨0, 905⟩]⟩,
  ⟨4870, 469, 905, [⟨0, 905⟩]⟩,
  ⟨4871, 469, 905, [⟨0, 905⟩]⟩,
  ⟨4872, 470, 903, [⟨0, 903⟩]⟩,
  ⟨4873, 470, 903, [⟨0, 903⟩]⟩,
  ⟨4874, 470, 903, [⟨0, 903⟩]⟩,
  ⟨4875, 471, 902, [⟨0, 902⟩]⟩,
  ⟨4876, 471, 901, [⟨0, 901⟩]⟩,
  ⟨4877, 471, 901, [⟨0, 901⟩]⟩,
  ⟨4878, 472, 900, [⟨0, 900⟩]⟩,
  ⟨4879, 472, 900, [⟨0, 900⟩]⟩,
  ⟨4880, 472, 899, [⟨0, 899⟩]⟩,
  ⟨4881, 472, 899, [⟨0, 899⟩]⟩,
  ⟨4882, 473, 898, [⟨0, 898⟩]⟩,
  ⟨4883, 473, 897, [⟨0, 897⟩]⟩,
  ⟨4884, 473, 897, [⟨0, 897⟩]⟩,
  ⟨4885, 474, 896, [⟨0, 896⟩]⟩
]

private theorem rowsK5J4W4850_checked :
    rowsK5J4W4850.all (checkProductTerminalRow 3722 5 4) = true := by
  decide +kernel

private theorem rowsK5J4W4850_indices :
    rowsK5J4W4850.map ProductTerminalWeightRow.weight = List.range' 4850 36 := by
  decide +kernel

private theorem rows_k5_j4_w4850_covered {w : ℕ} (hwLo : 4850 ≤ w) (hwHi : w < 4886) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 3722 5 4 row = true := by
  exact product_row_covered_of_range rowsK5J4W4850_checked rowsK5J4W4850_indices hwLo hwHi

private def rowsK5J4W4886 : List ProductTerminalWeightRow := [
  ⟨4886, 474, 896, [⟨0, 896⟩]⟩,
  ⟨4887, 474, 895, [⟨0, 895⟩]⟩,
  ⟨4888, 474, 895, [⟨0, 895⟩]⟩,
  ⟨4889, 475, 894, [⟨0, 894⟩]⟩,
  ⟨4890, 475, 893, [⟨0, 893⟩]⟩,
  ⟨4891, 475, 893, [⟨0, 893⟩]⟩,
  ⟨4892, 476, 893, [⟨0, 893⟩]⟩,
  ⟨4893, 476, 891, [⟨0, 891⟩]⟩,
  ⟨4894, 476, 891, [⟨0, 891⟩]⟩,
  ⟨4895, 476, 891, [⟨0, 891⟩]⟩,
  ⟨4896, 477, 890, [⟨0, 890⟩]⟩,
  ⟨4897, 477, 889, [⟨0, 889⟩]⟩,
  ⟨4898, 477, 888, [⟨0, 888⟩]⟩,
  ⟨4899, 478, 888, [⟨0, 888⟩]⟩,
  ⟨4900, 478, 888, [⟨0, 888⟩]⟩,
  ⟨4901, 478, 887, [⟨0, 887⟩]⟩,
  ⟨4902, 478, 886, [⟨0, 886⟩]⟩,
  ⟨4903, 479, 886, [⟨0, 886⟩]⟩,
  ⟨4904, 479, 885, [⟨0, 885⟩]⟩,
  ⟨4905, 479, 885, [⟨0, 885⟩]⟩,
  ⟨4906, 480, 884, [⟨0, 884⟩]⟩,
  ⟨4907, 480, 884, [⟨0, 884⟩]⟩,
  ⟨4908, 480, 883, [⟨0, 883⟩]⟩,
  ⟨4909, 480, 882, [⟨0, 882⟩]⟩,
  ⟨4910, 481, 882, [⟨0, 882⟩]⟩,
  ⟨4911, 481, 882, [⟨0, 882⟩]⟩,
  ⟨4912, 481, 881, [⟨0, 881⟩]⟩,
  ⟨4913, 482, 881, [⟨0, 881⟩]⟩,
  ⟨4914, 482, 879, [⟨0, 879⟩]⟩,
  ⟨4915, 482, 879, [⟨0, 879⟩]⟩,
  ⟨4916, 483, 878, [⟨0, 878⟩]⟩,
  ⟨4917, 483, 878, [⟨0, 878⟩]⟩,
  ⟨4918, 483, 877, [⟨0, 877⟩]⟩,
  ⟨4919, 483, 876, [⟨0, 876⟩]⟩,
  ⟨4920, 484, 875, [⟨0, 875⟩]⟩,
  ⟨4921, 484, 875, [⟨0, 875⟩]⟩
]

private theorem rowsK5J4W4886_checked :
    rowsK5J4W4886.all (checkProductTerminalRow 3722 5 4) = true := by
  decide +kernel

private theorem rowsK5J4W4886_indices :
    rowsK5J4W4886.map ProductTerminalWeightRow.weight = List.range' 4886 36 := by
  decide +kernel

private theorem rows_k5_j4_w4886_covered {w : ℕ} (hwLo : 4886 ≤ w) (hwHi : w < 4922) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 3722 5 4 row = true := by
  exact product_row_covered_of_range rowsK5J4W4886_checked rowsK5J4W4886_indices hwLo hwHi

private def rowsK5J4W4922 : List ProductTerminalWeightRow := [
  ⟨4922, 484, 874, [⟨0, 874⟩]⟩,
  ⟨4923, 485, 874, [⟨0, 874⟩]⟩,
  ⟨4924, 485, 873, [⟨0, 873⟩]⟩,
  ⟨4925, 485, 873, [⟨0, 873⟩]⟩,
  ⟨4926, 485, 872, [⟨0, 872⟩]⟩,
  ⟨4927, 486, 871, [⟨0, 871⟩]⟩,
  ⟨4928, 486, 871, [⟨0, 871⟩]⟩,
  ⟨4929, 486, 870, [⟨0, 870⟩]⟩,
  ⟨4930, 487, 870, [⟨0, 870⟩]⟩,
  ⟨4931, 487, 869, [⟨0, 869⟩]⟩,
  ⟨4932, 487, 869, [⟨0, 869⟩]⟩,
  ⟨4933, 487, 869, [⟨0, 869⟩]⟩,
  ⟨4934, 487, 868, [⟨0, 868⟩]⟩
]

private theorem rowsK5J4W4922_checked :
    rowsK5J4W4922.all (checkProductTerminalRow 3722 5 4) = true := by
  decide +kernel

private theorem rowsK5J4W4922_indices :
    rowsK5J4W4922.map ProductTerminalWeightRow.weight = List.range' 4922 13 := by
  decide +kernel

private theorem rows_k5_j4_w4922_covered {w : ℕ} (hwLo : 4922 ≤ w) (hwHi : w < 4935) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 3722 5 4 row = true := by
  exact product_row_covered_of_range rowsK5J4W4922_checked rowsK5J4W4922_indices hwLo hwHi

theorem product_rows_k5_j4_covered3722 {w : ℕ} (hwLo : 4598 ≤ w) (hwHi : w < 4935) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 3722 5 4 row = true := by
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

end OMA.Erdos1052Z11ProductTerminalRows3722
