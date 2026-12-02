import Erdos1052Z11ProductTerminalRowCoverage

namespace OMA.Erdos1052Z11ProductTerminalRows3862

open OMA.Erdos1052Z11ProductTerminalChecks (ProductTerminalWeightRow checkProductTerminalRow)

open OMA.Erdos1052Z11ProductTerminalRowCoverage (product_row_covered_of_range)

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 12000

private def rowsK5J4W4598 : List ProductTerminalWeightRow := [
  ⟨4598, 391, 1202, [⟨0, 1183⟩, ⟨1184, 1202⟩]⟩,
  ⟨4599, 391, 1202, [⟨0, 1183⟩, ⟨1184, 1202⟩]⟩,
  ⟨4600, 391, 1201, [⟨0, 1183⟩, ⟨1184, 1201⟩]⟩,
  ⟨4601, 391, 1200, [⟨0, 1183⟩, ⟨1184, 1200⟩]⟩,
  ⟨4602, 392, 1199, [⟨0, 1183⟩, ⟨1184, 1199⟩]⟩,
  ⟨4603, 392, 1199, [⟨0, 1183⟩, ⟨1184, 1199⟩]⟩,
  ⟨4604, 392, 1198, [⟨0, 1183⟩, ⟨1184, 1198⟩]⟩,
  ⟨4605, 393, 1198, [⟨0, 1182⟩, ⟨1183, 1198⟩]⟩,
  ⟨4606, 393, 1197, [⟨0, 1182⟩, ⟨1183, 1197⟩]⟩,
  ⟨4607, 393, 1197, [⟨0, 1182⟩, ⟨1183, 1197⟩]⟩,
  ⟨4608, 393, 1196, [⟨0, 1182⟩, ⟨1183, 1196⟩]⟩,
  ⟨4609, 394, 1196, [⟨0, 1182⟩, ⟨1183, 1196⟩]⟩,
  ⟨4610, 394, 1195, [⟨0, 1182⟩, ⟨1183, 1195⟩]⟩,
  ⟨4611, 394, 1195, [⟨0, 1182⟩, ⟨1183, 1195⟩]⟩,
  ⟨4612, 395, 1194, [⟨0, 1181⟩, ⟨1182, 1194⟩]⟩,
  ⟨4613, 395, 1194, [⟨0, 1181⟩, ⟨1182, 1194⟩]⟩,
  ⟨4614, 395, 1193, [⟨0, 1181⟩, ⟨1182, 1193⟩]⟩,
  ⟨4615, 395, 1192, [⟨0, 1181⟩, ⟨1182, 1192⟩]⟩,
  ⟨4616, 396, 1191, [⟨0, 1181⟩, ⟨1182, 1191⟩]⟩,
  ⟨4617, 396, 1191, [⟨0, 1181⟩, ⟨1182, 1191⟩]⟩,
  ⟨4618, 396, 1190, [⟨0, 1181⟩, ⟨1182, 1190⟩]⟩,
  ⟨4619, 397, 1190, [⟨0, 1180⟩, ⟨1181, 1190⟩]⟩,
  ⟨4620, 397, 1189, [⟨0, 1180⟩, ⟨1181, 1189⟩]⟩,
  ⟨4621, 397, 1189, [⟨0, 1180⟩, ⟨1181, 1189⟩]⟩,
  ⟨4622, 398, 1188, [⟨0, 1179⟩, ⟨1180, 1188⟩]⟩,
  ⟨4623, 398, 1187, [⟨0, 1180⟩, ⟨1181, 1187⟩]⟩,
  ⟨4624, 398, 1187, [⟨0, 1180⟩, ⟨1181, 1187⟩]⟩,
  ⟨4625, 398, 1186, [⟨0, 1180⟩, ⟨1181, 1186⟩]⟩,
  ⟨4626, 399, 1186, [⟨0, 1179⟩, ⟨1180, 1186⟩]⟩,
  ⟨4627, 399, 1186, [⟨0, 1179⟩, ⟨1180, 1186⟩]⟩,
  ⟨4628, 399, 1184, [⟨0, 1179⟩, ⟨1180, 1184⟩]⟩,
  ⟨4629, 400, 1184, [⟨0, 1179⟩, ⟨1180, 1184⟩]⟩,
  ⟨4630, 400, 1183, [⟨0, 1179⟩, ⟨1180, 1183⟩]⟩,
  ⟨4631, 400, 1183, [⟨0, 1179⟩, ⟨1180, 1183⟩]⟩,
  ⟨4632, 400, 1183, [⟨0, 1179⟩, ⟨1180, 1183⟩]⟩,
  ⟨4633, 401, 1182, [⟨0, 1178⟩, ⟨1179, 1182⟩]⟩
]

private theorem rowsK5J4W4598_checked :
    rowsK5J4W4598.all (checkProductTerminalRow 3862 5 4) = true := by
  decide +kernel

private theorem rowsK5J4W4598_indices :
    rowsK5J4W4598.map ProductTerminalWeightRow.weight = List.range' 4598 36 := by
  decide +kernel

private theorem rows_k5_j4_w4598_covered {w : ℕ} (hwLo : 4598 ≤ w) (hwHi : w < 4634) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 3862 5 4 row = true := by
  exact product_row_covered_of_range rowsK5J4W4598_checked rowsK5J4W4598_indices hwLo hwHi

private def rowsK5J4W4634 : List ProductTerminalWeightRow := [
  ⟨4634, 401, 1181, [⟨0, 1178⟩, ⟨1179, 1181⟩]⟩,
  ⟨4635, 401, 1180, [⟨0, 1178⟩, ⟨1179, 1180⟩]⟩,
  ⟨4636, 402, 1180, [⟨0, 1178⟩, ⟨1179, 1180⟩]⟩,
  ⟨4637, 402, 1179, [⟨0, 1178⟩, ⟨1179, 1179⟩]⟩,
  ⟨4638, 402, 1179, [⟨0, 1178⟩, ⟨1179, 1179⟩]⟩,
  ⟨4639, 402, 1178, [⟨0, 1178⟩]⟩,
  ⟨4640, 403, 1178, [⟨0, 1177⟩, ⟨1178, 1178⟩]⟩,
  ⟨4641, 403, 1177, [⟨0, 1177⟩]⟩,
  ⟨4642, 403, 1176, [⟨0, 1176⟩]⟩,
  ⟨4643, 404, 1176, [⟨0, 1176⟩]⟩,
  ⟨4644, 404, 1175, [⟨0, 1175⟩]⟩,
  ⟨4645, 404, 1175, [⟨0, 1175⟩]⟩,
  ⟨4646, 404, 1174, [⟨0, 1174⟩]⟩,
  ⟨4647, 405, 1173, [⟨0, 1173⟩]⟩,
  ⟨4648, 405, 1173, [⟨0, 1173⟩]⟩,
  ⟨4649, 405, 1172, [⟨0, 1172⟩]⟩,
  ⟨4650, 406, 1172, [⟨0, 1172⟩]⟩,
  ⟨4651, 406, 1171, [⟨0, 1171⟩]⟩,
  ⟨4652, 406, 1171, [⟨0, 1171⟩]⟩,
  ⟨4653, 406, 1170, [⟨0, 1170⟩]⟩,
  ⟨4654, 407, 1170, [⟨0, 1170⟩]⟩,
  ⟨4655, 407, 1169, [⟨0, 1169⟩]⟩,
  ⟨4656, 407, 1169, [⟨0, 1169⟩]⟩,
  ⟨4657, 408, 1168, [⟨0, 1168⟩]⟩,
  ⟨4658, 408, 1168, [⟨0, 1168⟩]⟩,
  ⟨4659, 408, 1167, [⟨0, 1167⟩]⟩,
  ⟨4660, 409, 1166, [⟨0, 1166⟩]⟩,
  ⟨4661, 409, 1165, [⟨0, 1165⟩]⟩,
  ⟨4662, 409, 1165, [⟨0, 1165⟩]⟩,
  ⟨4663, 409, 1164, [⟨0, 1164⟩]⟩,
  ⟨4664, 410, 1164, [⟨0, 1164⟩]⟩,
  ⟨4665, 410, 1163, [⟨0, 1163⟩]⟩,
  ⟨4666, 410, 1163, [⟨0, 1163⟩]⟩,
  ⟨4667, 411, 1162, [⟨0, 1162⟩]⟩,
  ⟨4668, 411, 1162, [⟨0, 1162⟩]⟩,
  ⟨4669, 411, 1162, [⟨0, 1162⟩]⟩
]

private theorem rowsK5J4W4634_checked :
    rowsK5J4W4634.all (checkProductTerminalRow 3862 5 4) = true := by
  decide +kernel

private theorem rowsK5J4W4634_indices :
    rowsK5J4W4634.map ProductTerminalWeightRow.weight = List.range' 4634 36 := by
  decide +kernel

private theorem rows_k5_j4_w4634_covered {w : ℕ} (hwLo : 4634 ≤ w) (hwHi : w < 4670) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 3862 5 4 row = true := by
  exact product_row_covered_of_range rowsK5J4W4634_checked rowsK5J4W4634_indices hwLo hwHi

private def rowsK5J4W4670 : List ProductTerminalWeightRow := [
  ⟨4670, 411, 1160, [⟨0, 1160⟩]⟩,
  ⟨4671, 412, 1160, [⟨0, 1160⟩]⟩,
  ⟨4672, 412, 1160, [⟨0, 1160⟩]⟩,
  ⟨4673, 412, 1158, [⟨0, 1158⟩]⟩,
  ⟨4674, 413, 1158, [⟨0, 1158⟩]⟩,
  ⟨4675, 413, 1157, [⟨0, 1157⟩]⟩,
  ⟨4676, 413, 1157, [⟨0, 1157⟩]⟩,
  ⟨4677, 413, 1157, [⟨0, 1157⟩]⟩,
  ⟨4678, 414, 1156, [⟨0, 1156⟩]⟩,
  ⟨4679, 414, 1155, [⟨0, 1155⟩]⟩,
  ⟨4680, 414, 1154, [⟨0, 1154⟩]⟩,
  ⟨4681, 415, 1154, [⟨0, 1154⟩]⟩,
  ⟨4682, 415, 1154, [⟨0, 1154⟩]⟩,
  ⟨4683, 415, 1153, [⟨0, 1153⟩]⟩,
  ⟨4684, 415, 1152, [⟨0, 1152⟩]⟩,
  ⟨4685, 416, 1151, [⟨0, 1151⟩]⟩,
  ⟨4686, 416, 1151, [⟨0, 1151⟩]⟩,
  ⟨4687, 416, 1150, [⟨0, 1150⟩]⟩,
  ⟨4688, 417, 1150, [⟨0, 1150⟩]⟩,
  ⟨4689, 417, 1149, [⟨0, 1149⟩]⟩,
  ⟨4690, 417, 1148, [⟨0, 1148⟩]⟩,
  ⟨4691, 417, 1148, [⟨0, 1148⟩]⟩,
  ⟨4692, 418, 1148, [⟨0, 1148⟩]⟩,
  ⟨4693, 418, 1147, [⟨0, 1147⟩]⟩,
  ⟨4694, 418, 1146, [⟨0, 1146⟩]⟩,
  ⟨4695, 419, 1146, [⟨0, 1146⟩]⟩,
  ⟨4696, 419, 1145, [⟨0, 1145⟩]⟩,
  ⟨4697, 419, 1144, [⟨0, 1144⟩]⟩,
  ⟨4698, 419, 1144, [⟨0, 1144⟩]⟩,
  ⟨4699, 420, 1143, [⟨0, 1143⟩]⟩,
  ⟨4700, 420, 1143, [⟨0, 1143⟩]⟩,
  ⟨4701, 420, 1143, [⟨0, 1143⟩]⟩,
  ⟨4702, 421, 1142, [⟨0, 1142⟩]⟩,
  ⟨4703, 421, 1141, [⟨0, 1141⟩]⟩,
  ⟨4704, 421, 1140, [⟨0, 1140⟩]⟩,
  ⟨4705, 422, 1140, [⟨0, 1140⟩]⟩
]

private theorem rowsK5J4W4670_checked :
    rowsK5J4W4670.all (checkProductTerminalRow 3862 5 4) = true := by
  decide +kernel

private theorem rowsK5J4W4670_indices :
    rowsK5J4W4670.map ProductTerminalWeightRow.weight = List.range' 4670 36 := by
  decide +kernel

private theorem rows_k5_j4_w4670_covered {w : ℕ} (hwLo : 4670 ≤ w) (hwHi : w < 4706) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 3862 5 4 row = true := by
  exact product_row_covered_of_range rowsK5J4W4670_checked rowsK5J4W4670_indices hwLo hwHi

private def rowsK5J4W4706 : List ProductTerminalWeightRow := [
  ⟨4706, 422, 1139, [⟨0, 1139⟩]⟩,
  ⟨4707, 422, 1139, [⟨0, 1139⟩]⟩,
  ⟨4708, 422, 1139, [⟨0, 1139⟩]⟩,
  ⟨4709, 423, 1138, [⟨0, 1138⟩]⟩,
  ⟨4710, 423, 1138, [⟨0, 1138⟩]⟩,
  ⟨4711, 423, 1138, [⟨0, 1138⟩]⟩,
  ⟨4712, 424, 1138, [⟨0, 1138⟩]⟩,
  ⟨4713, 424, 1137, [⟨0, 1137⟩]⟩,
  ⟨4714, 424, 1137, [⟨0, 1137⟩]⟩,
  ⟨4715, 424, 1134, [⟨0, 1134⟩]⟩,
  ⟨4716, 425, 1134, [⟨0, 1134⟩]⟩,
  ⟨4717, 425, 1134, [⟨0, 1134⟩]⟩,
  ⟨4718, 425, 1133, [⟨0, 1133⟩]⟩,
  ⟨4719, 426, 1133, [⟨0, 1133⟩]⟩,
  ⟨4720, 426, 1131, [⟨0, 1131⟩]⟩,
  ⟨4721, 426, 1131, [⟨0, 1131⟩]⟩,
  ⟨4722, 426, 1130, [⟨0, 1130⟩]⟩,
  ⟨4723, 427, 1130, [⟨0, 1130⟩]⟩,
  ⟨4724, 427, 1129, [⟨0, 1129⟩]⟩,
  ⟨4725, 427, 1128, [⟨0, 1128⟩]⟩,
  ⟨4726, 428, 1128, [⟨0, 1128⟩]⟩,
  ⟨4727, 428, 1127, [⟨0, 1127⟩]⟩,
  ⟨4728, 428, 1127, [⟨0, 1127⟩]⟩,
  ⟨4729, 428, 1126, [⟨0, 1126⟩]⟩,
  ⟨4730, 429, 1126, [⟨0, 1126⟩]⟩,
  ⟨4731, 429, 1125, [⟨0, 1125⟩]⟩,
  ⟨4732, 429, 1124, [⟨0, 1124⟩]⟩,
  ⟨4733, 430, 1124, [⟨0, 1124⟩]⟩,
  ⟨4734, 430, 1124, [⟨0, 1124⟩]⟩,
  ⟨4735, 430, 1123, [⟨0, 1123⟩]⟩,
  ⟨4736, 430, 1123, [⟨0, 1123⟩]⟩,
  ⟨4737, 431, 1121, [⟨0, 1121⟩]⟩,
  ⟨4738, 431, 1121, [⟨0, 1121⟩]⟩,
  ⟨4739, 431, 1120, [⟨0, 1120⟩]⟩,
  ⟨4740, 432, 1119, [⟨0, 1119⟩]⟩,
  ⟨4741, 432, 1119, [⟨0, 1119⟩]⟩
]

private theorem rowsK5J4W4706_checked :
    rowsK5J4W4706.all (checkProductTerminalRow 3862 5 4) = true := by
  decide +kernel

private theorem rowsK5J4W4706_indices :
    rowsK5J4W4706.map ProductTerminalWeightRow.weight = List.range' 4706 36 := by
  decide +kernel

private theorem rows_k5_j4_w4706_covered {w : ℕ} (hwLo : 4706 ≤ w) (hwHi : w < 4742) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 3862 5 4 row = true := by
  exact product_row_covered_of_range rowsK5J4W4706_checked rowsK5J4W4706_indices hwLo hwHi

private def rowsK5J4W4742 : List ProductTerminalWeightRow := [
  ⟨4742, 432, 1118, [⟨0, 1118⟩]⟩,
  ⟨4743, 432, 1118, [⟨0, 1118⟩]⟩,
  ⟨4744, 433, 1117, [⟨0, 1117⟩]⟩,
  ⟨4745, 433, 1117, [⟨0, 1117⟩]⟩,
  ⟨4746, 433, 1116, [⟨0, 1116⟩]⟩,
  ⟨4747, 434, 1116, [⟨0, 1116⟩]⟩,
  ⟨4748, 434, 1115, [⟨0, 1115⟩]⟩,
  ⟨4749, 434, 1114, [⟨0, 1114⟩]⟩,
  ⟨4750, 435, 1114, [⟨0, 1114⟩]⟩,
  ⟨4751, 435, 1113, [⟨0, 1113⟩]⟩,
  ⟨4752, 435, 1113, [⟨0, 1113⟩]⟩,
  ⟨4753, 435, 1112, [⟨0, 1112⟩]⟩,
  ⟨4754, 436, 1111, [⟨0, 1111⟩]⟩,
  ⟨4755, 436, 1111, [⟨0, 1111⟩]⟩,
  ⟨4756, 436, 1111, [⟨0, 1111⟩]⟩,
  ⟨4757, 437, 1110, [⟨0, 1110⟩]⟩,
  ⟨4758, 437, 1110, [⟨0, 1110⟩]⟩,
  ⟨4759, 437, 1109, [⟨0, 1109⟩]⟩,
  ⟨4760, 437, 1108, [⟨0, 1108⟩]⟩,
  ⟨4761, 438, 1108, [⟨0, 1108⟩]⟩,
  ⟨4762, 438, 1107, [⟨0, 1107⟩]⟩,
  ⟨4763, 438, 1107, [⟨0, 1107⟩]⟩,
  ⟨4764, 439, 1106, [⟨0, 1106⟩]⟩,
  ⟨4765, 439, 1105, [⟨0, 1105⟩]⟩,
  ⟨4766, 439, 1105, [⟨0, 1105⟩]⟩,
  ⟨4767, 439, 1104, [⟨0, 1104⟩]⟩,
  ⟨4768, 440, 1103, [⟨0, 1103⟩]⟩,
  ⟨4769, 440, 1103, [⟨0, 1103⟩]⟩,
  ⟨4770, 440, 1102, [⟨0, 1102⟩]⟩,
  ⟨4771, 441, 1102, [⟨0, 1102⟩]⟩,
  ⟨4772, 441, 1101, [⟨0, 1101⟩]⟩,
  ⟨4773, 441, 1100, [⟨0, 1100⟩]⟩,
  ⟨4774, 441, 1100, [⟨0, 1100⟩]⟩,
  ⟨4775, 442, 1099, [⟨0, 1099⟩]⟩,
  ⟨4776, 442, 1099, [⟨0, 1099⟩]⟩,
  ⟨4777, 442, 1098, [⟨0, 1098⟩]⟩
]

private theorem rowsK5J4W4742_checked :
    rowsK5J4W4742.all (checkProductTerminalRow 3862 5 4) = true := by
  decide +kernel

private theorem rowsK5J4W4742_indices :
    rowsK5J4W4742.map ProductTerminalWeightRow.weight = List.range' 4742 36 := by
  decide +kernel

private theorem rows_k5_j4_w4742_covered {w : ℕ} (hwLo : 4742 ≤ w) (hwHi : w < 4778) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 3862 5 4 row = true := by
  exact product_row_covered_of_range rowsK5J4W4742_checked rowsK5J4W4742_indices hwLo hwHi

private def rowsK5J4W4778 : List ProductTerminalWeightRow := [
  ⟨4778, 443, 1098, [⟨0, 1098⟩]⟩,
  ⟨4779, 443, 1097, [⟨0, 1097⟩]⟩,
  ⟨4780, 443, 1096, [⟨0, 1096⟩]⟩,
  ⟨4781, 443, 1096, [⟨0, 1096⟩]⟩,
  ⟨4782, 444, 1096, [⟨0, 1096⟩]⟩,
  ⟨4783, 444, 1096, [⟨0, 1096⟩]⟩,
  ⟨4784, 444, 1095, [⟨0, 1095⟩]⟩,
  ⟨4785, 445, 1094, [⟨0, 1094⟩]⟩,
  ⟨4786, 445, 1093, [⟨0, 1093⟩]⟩,
  ⟨4787, 445, 1093, [⟨0, 1093⟩]⟩,
  ⟨4788, 446, 1093, [⟨0, 1093⟩]⟩,
  ⟨4789, 446, 1091, [⟨0, 1091⟩]⟩,
  ⟨4790, 446, 1091, [⟨0, 1091⟩]⟩,
  ⟨4791, 446, 1090, [⟨0, 1090⟩]⟩,
  ⟨4792, 447, 1090, [⟨0, 1090⟩]⟩,
  ⟨4793, 447, 1089, [⟨0, 1089⟩]⟩,
  ⟨4794, 447, 1089, [⟨0, 1089⟩]⟩,
  ⟨4795, 448, 1088, [⟨0, 1088⟩]⟩,
  ⟨4796, 448, 1088, [⟨0, 1088⟩]⟩,
  ⟨4797, 448, 1087, [⟨0, 1087⟩]⟩,
  ⟨4798, 448, 1086, [⟨0, 1086⟩]⟩,
  ⟨4799, 449, 1086, [⟨0, 1086⟩]⟩,
  ⟨4800, 449, 1086, [⟨0, 1086⟩]⟩,
  ⟨4801, 449, 1086, [⟨0, 1086⟩]⟩,
  ⟨4802, 450, 1085, [⟨0, 1085⟩]⟩,
  ⟨4803, 450, 1085, [⟨0, 1085⟩]⟩,
  ⟨4804, 450, 1085, [⟨0, 1085⟩]⟩,
  ⟨4805, 450, 1084, [⟨0, 1084⟩]⟩,
  ⟨4806, 451, 1084, [⟨0, 1084⟩]⟩,
  ⟨4807, 451, 1084, [⟨0, 1084⟩]⟩,
  ⟨4808, 451, 1080, [⟨0, 1080⟩]⟩,
  ⟨4809, 452, 1080, [⟨0, 1080⟩]⟩,
  ⟨4810, 452, 1079, [⟨0, 1079⟩]⟩,
  ⟨4811, 452, 1078, [⟨0, 1078⟩]⟩,
  ⟨4812, 452, 1078, [⟨0, 1078⟩]⟩,
  ⟨4813, 453, 1077, [⟨0, 1077⟩]⟩
]

private theorem rowsK5J4W4778_checked :
    rowsK5J4W4778.all (checkProductTerminalRow 3862 5 4) = true := by
  decide +kernel

private theorem rowsK5J4W4778_indices :
    rowsK5J4W4778.map ProductTerminalWeightRow.weight = List.range' 4778 36 := by
  decide +kernel

private theorem rows_k5_j4_w4778_covered {w : ℕ} (hwLo : 4778 ≤ w) (hwHi : w < 4814) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 3862 5 4 row = true := by
  exact product_row_covered_of_range rowsK5J4W4778_checked rowsK5J4W4778_indices hwLo hwHi

private def rowsK5J4W4814 : List ProductTerminalWeightRow := [
  ⟨4814, 453, 1077, [⟨0, 1077⟩]⟩,
  ⟨4815, 453, 1077, [⟨0, 1077⟩]⟩,
  ⟨4816, 454, 1076, [⟨0, 1076⟩]⟩,
  ⟨4817, 454, 1075, [⟨0, 1075⟩]⟩,
  ⟨4818, 454, 1075, [⟨0, 1075⟩]⟩,
  ⟨4819, 454, 1074, [⟨0, 1074⟩]⟩,
  ⟨4820, 455, 1074, [⟨0, 1074⟩]⟩,
  ⟨4821, 455, 1073, [⟨0, 1073⟩]⟩,
  ⟨4822, 455, 1073, [⟨0, 1073⟩]⟩,
  ⟨4823, 456, 1073, [⟨0, 1073⟩]⟩,
  ⟨4824, 456, 1071, [⟨0, 1071⟩]⟩,
  ⟨4825, 456, 1071, [⟨0, 1071⟩]⟩,
  ⟨4826, 456, 1071, [⟨0, 1071⟩]⟩,
  ⟨4827, 457, 1069, [⟨0, 1069⟩]⟩,
  ⟨4828, 457, 1069, [⟨0, 1069⟩]⟩,
  ⟨4829, 457, 1068, [⟨0, 1068⟩]⟩,
  ⟨4830, 458, 1068, [⟨0, 1068⟩]⟩,
  ⟨4831, 458, 1068, [⟨0, 1068⟩]⟩,
  ⟨4832, 458, 1066, [⟨0, 1066⟩]⟩,
  ⟨4833, 459, 1066, [⟨0, 1066⟩]⟩,
  ⟨4834, 459, 1065, [⟨0, 1065⟩]⟩,
  ⟨4835, 459, 1065, [⟨0, 1065⟩]⟩,
  ⟨4836, 459, 1065, [⟨0, 1065⟩]⟩,
  ⟨4837, 460, 1065, [⟨0, 1065⟩]⟩,
  ⟨4838, 460, 1063, [⟨0, 1063⟩]⟩,
  ⟨4839, 460, 1063, [⟨0, 1063⟩]⟩,
  ⟨4840, 461, 1062, [⟨0, 1062⟩]⟩,
  ⟨4841, 461, 1062, [⟨0, 1062⟩]⟩,
  ⟨4842, 461, 1061, [⟨0, 1061⟩]⟩,
  ⟨4843, 461, 1060, [⟨0, 1060⟩]⟩,
  ⟨4844, 462, 1060, [⟨0, 1060⟩]⟩,
  ⟨4845, 462, 1059, [⟨0, 1059⟩]⟩,
  ⟨4846, 462, 1058, [⟨0, 1058⟩]⟩,
  ⟨4847, 463, 1058, [⟨0, 1058⟩]⟩,
  ⟨4848, 463, 1057, [⟨0, 1057⟩]⟩,
  ⟨4849, 463, 1057, [⟨0, 1057⟩]⟩
]

private theorem rowsK5J4W4814_checked :
    rowsK5J4W4814.all (checkProductTerminalRow 3862 5 4) = true := by
  decide +kernel

private theorem rowsK5J4W4814_indices :
    rowsK5J4W4814.map ProductTerminalWeightRow.weight = List.range' 4814 36 := by
  decide +kernel

private theorem rows_k5_j4_w4814_covered {w : ℕ} (hwLo : 4814 ≤ w) (hwHi : w < 4850) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 3862 5 4 row = true := by
  exact product_row_covered_of_range rowsK5J4W4814_checked rowsK5J4W4814_indices hwLo hwHi

private def rowsK5J4W4850 : List ProductTerminalWeightRow := [
  ⟨4850, 463, 1057, [⟨0, 1057⟩]⟩,
  ⟨4851, 464, 1056, [⟨0, 1056⟩]⟩,
  ⟨4852, 464, 1056, [⟨0, 1056⟩]⟩,
  ⟨4853, 464, 1056, [⟨0, 1056⟩]⟩,
  ⟨4854, 465, 1055, [⟨0, 1055⟩]⟩,
  ⟨4855, 465, 1053, [⟨0, 1053⟩]⟩,
  ⟨4856, 465, 1053, [⟨0, 1053⟩]⟩,
  ⟨4857, 465, 1052, [⟨0, 1052⟩]⟩,
  ⟨4858, 466, 1051, [⟨0, 1051⟩]⟩,
  ⟨4859, 466, 1051, [⟨0, 1051⟩]⟩,
  ⟨4860, 466, 1050, [⟨0, 1050⟩]⟩,
  ⟨4861, 467, 1050, [⟨0, 1050⟩]⟩,
  ⟨4862, 467, 1049, [⟨0, 1049⟩]⟩,
  ⟨4863, 467, 1048, [⟨0, 1048⟩]⟩,
  ⟨4864, 467, 1048, [⟨0, 1048⟩]⟩,
  ⟨4865, 468, 1048, [⟨0, 1048⟩]⟩,
  ⟨4866, 468, 1047, [⟨0, 1047⟩]⟩,
  ⟨4867, 468, 1047, [⟨0, 1047⟩]⟩,
  ⟨4868, 469, 1047, [⟨0, 1047⟩]⟩,
  ⟨4869, 469, 1047, [⟨0, 1047⟩]⟩,
  ⟨4870, 469, 1045, [⟨0, 1045⟩]⟩,
  ⟨4871, 469, 1044, [⟨0, 1044⟩]⟩,
  ⟨4872, 470, 1044, [⟨0, 1044⟩]⟩,
  ⟨4873, 470, 1043, [⟨0, 1043⟩]⟩,
  ⟨4874, 470, 1042, [⟨0, 1042⟩]⟩,
  ⟨4875, 471, 1042, [⟨0, 1042⟩]⟩,
  ⟨4876, 471, 1041, [⟨0, 1041⟩]⟩,
  ⟨4877, 471, 1040, [⟨0, 1040⟩]⟩,
  ⟨4878, 472, 1040, [⟨0, 1040⟩]⟩,
  ⟨4879, 472, 1039, [⟨0, 1039⟩]⟩,
  ⟨4880, 472, 1039, [⟨0, 1039⟩]⟩,
  ⟨4881, 472, 1039, [⟨0, 1039⟩]⟩,
  ⟨4882, 473, 1038, [⟨0, 1038⟩]⟩,
  ⟨4883, 473, 1037, [⟨0, 1037⟩]⟩,
  ⟨4884, 473, 1037, [⟨0, 1037⟩]⟩,
  ⟨4885, 474, 1036, [⟨0, 1036⟩]⟩
]

private theorem rowsK5J4W4850_checked :
    rowsK5J4W4850.all (checkProductTerminalRow 3862 5 4) = true := by
  decide +kernel

private theorem rowsK5J4W4850_indices :
    rowsK5J4W4850.map ProductTerminalWeightRow.weight = List.range' 4850 36 := by
  decide +kernel

private theorem rows_k5_j4_w4850_covered {w : ℕ} (hwLo : 4850 ≤ w) (hwHi : w < 4886) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 3862 5 4 row = true := by
  exact product_row_covered_of_range rowsK5J4W4850_checked rowsK5J4W4850_indices hwLo hwHi

private def rowsK5J4W4886 : List ProductTerminalWeightRow := [
  ⟨4886, 474, 1036, [⟨0, 1036⟩]⟩,
  ⟨4887, 474, 1035, [⟨0, 1035⟩]⟩,
  ⟨4888, 474, 1034, [⟨0, 1034⟩]⟩,
  ⟨4889, 475, 1034, [⟨0, 1034⟩]⟩,
  ⟨4890, 475, 1033, [⟨0, 1033⟩]⟩,
  ⟨4891, 475, 1033, [⟨0, 1033⟩]⟩,
  ⟨4892, 476, 1033, [⟨0, 1033⟩]⟩,
  ⟨4893, 476, 1033, [⟨0, 1033⟩]⟩,
  ⟨4894, 476, 1032, [⟨0, 1032⟩]⟩,
  ⟨4895, 476, 1032, [⟨0, 1032⟩]⟩,
  ⟨4896, 477, 1032, [⟨0, 1032⟩]⟩,
  ⟨4897, 477, 1031, [⟨0, 1031⟩]⟩,
  ⟨4898, 477, 1031, [⟨0, 1031⟩]⟩,
  ⟨4899, 478, 1031, [⟨0, 1031⟩]⟩,
  ⟨4900, 478, 1031, [⟨0, 1031⟩]⟩,
  ⟨4901, 478, 1030, [⟨0, 1030⟩]⟩,
  ⟨4902, 478, 1026, [⟨0, 1026⟩]⟩,
  ⟨4903, 479, 1025, [⟨0, 1025⟩]⟩,
  ⟨4904, 479, 1025, [⟨0, 1025⟩]⟩,
  ⟨4905, 479, 1024, [⟨0, 1024⟩]⟩,
  ⟨4906, 480, 1024, [⟨0, 1024⟩]⟩,
  ⟨4907, 480, 1023, [⟨0, 1023⟩]⟩,
  ⟨4908, 480, 1023, [⟨0, 1023⟩]⟩,
  ⟨4909, 480, 1022, [⟨0, 1022⟩]⟩,
  ⟨4910, 481, 1022, [⟨0, 1022⟩]⟩,
  ⟨4911, 481, 1021, [⟨0, 1021⟩]⟩,
  ⟨4912, 481, 1020, [⟨0, 1020⟩]⟩,
  ⟨4913, 482, 1020, [⟨0, 1020⟩]⟩,
  ⟨4914, 482, 1020, [⟨0, 1020⟩]⟩,
  ⟨4915, 482, 1019, [⟨0, 1019⟩]⟩,
  ⟨4916, 483, 1018, [⟨0, 1018⟩]⟩,
  ⟨4917, 483, 1017, [⟨0, 1017⟩]⟩,
  ⟨4918, 483, 1017, [⟨0, 1017⟩]⟩,
  ⟨4919, 483, 1016, [⟨0, 1016⟩]⟩,
  ⟨4920, 484, 1015, [⟨0, 1015⟩]⟩,
  ⟨4921, 484, 1015, [⟨0, 1015⟩]⟩
]

private theorem rowsK5J4W4886_checked :
    rowsK5J4W4886.all (checkProductTerminalRow 3862 5 4) = true := by
  decide +kernel

private theorem rowsK5J4W4886_indices :
    rowsK5J4W4886.map ProductTerminalWeightRow.weight = List.range' 4886 36 := by
  decide +kernel

private theorem rows_k5_j4_w4886_covered {w : ℕ} (hwLo : 4886 ≤ w) (hwHi : w < 4922) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 3862 5 4 row = true := by
  exact product_row_covered_of_range rowsK5J4W4886_checked rowsK5J4W4886_indices hwLo hwHi

private def rowsK5J4W4922 : List ProductTerminalWeightRow := [
  ⟨4922, 484, 1015, [⟨0, 1015⟩]⟩,
  ⟨4923, 485, 1015, [⟨0, 1015⟩]⟩,
  ⟨4924, 485, 1014, [⟨0, 1014⟩]⟩,
  ⟨4925, 485, 1013, [⟨0, 1013⟩]⟩,
  ⟨4926, 485, 1012, [⟨0, 1012⟩]⟩,
  ⟨4927, 486, 1012, [⟨0, 1012⟩]⟩,
  ⟨4928, 486, 1011, [⟨0, 1011⟩]⟩,
  ⟨4929, 486, 1011, [⟨0, 1011⟩]⟩,
  ⟨4930, 487, 1010, [⟨0, 1010⟩]⟩,
  ⟨4931, 487, 1009, [⟨0, 1009⟩]⟩,
  ⟨4932, 487, 1009, [⟨0, 1009⟩]⟩,
  ⟨4933, 487, 1008, [⟨0, 1008⟩]⟩,
  ⟨4934, 487, 1007, [⟨0, 1007⟩]⟩
]

private theorem rowsK5J4W4922_checked :
    rowsK5J4W4922.all (checkProductTerminalRow 3862 5 4) = true := by
  decide +kernel

private theorem rowsK5J4W4922_indices :
    rowsK5J4W4922.map ProductTerminalWeightRow.weight = List.range' 4922 13 := by
  decide +kernel

private theorem rows_k5_j4_w4922_covered {w : ℕ} (hwLo : 4922 ≤ w) (hwHi : w < 4935) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 3862 5 4 row = true := by
  exact product_row_covered_of_range rowsK5J4W4922_checked rowsK5J4W4922_indices hwLo hwHi

theorem product_rows_k5_j4_covered3862 {w : ℕ} (hwLo : 4598 ≤ w) (hwHi : w < 4935) :
    ∃ row : ProductTerminalWeightRow,
      row.weight = w ∧ checkProductTerminalRow 3862 5 4 row = true := by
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

end OMA.Erdos1052Z11ProductTerminalRows3862
