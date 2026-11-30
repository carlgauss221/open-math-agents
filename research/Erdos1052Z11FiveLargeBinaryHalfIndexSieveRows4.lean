import Erdos1052Z11FiveLargeBinaryHalfIndexSieveKernel

namespace OMA.Erdos1052Z11FiveLargeBinaryHalfIndexSieve

set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

theorem binary_slice_21_checked : ∃ rows, binarySliceCheck 7113 rows = true := by
  refine ⟨[
    (7121, 17175853), (7127, 5473537), (7129, 28517),
    (7159, 2061793), (7177, 114833), (7187, 172489),
    (7193, 172633), (7207, 1210777), (7213, 548189),
    (7237, 28949)], ?_⟩
  decide +kernel

theorem binary_slice_22_checked : ∃ rows, binarySliceCheck 7241 rows = true := by
  refine ⟨[
    (7247, 57977), (7253, 664926029), (7283, 1893581),
    (7297, 262693), (7307, 350737), (7309, 5560979561),
    (7331, 2785781), (7333, 29333), (7351, 264637)], ?_⟩
  decide +kernel

theorem binary_slice_23_checked : ∃ rows, binarySliceCheck 7369 rows = true := by
  refine ⟨[
    (7369, 618997), (7393, 29573), (7411, 2875469),
    (7417, 29669), (7451, 685493), (7457, 954497),
    (7459, 29837), (7477, 1166413), (7481, 807949),
    (7487, 808597), (7489, 1325133617)], ?_⟩
  decide +kernel

theorem binary_slice_24_checked : ∃ rows, binarySliceCheck 7497 rows = true := by
  refine ⟨[
    (7499, 7358768701), (7507, 30029), (7523, 993037),
    (7537, 1205921), (7541, 23769233), (7547, 603761),
    (7549, 30197), (7559, 90709), (7573, 30293),
    (7577, 60617), (7583, 90997), (7589, 516053),
    (7603, 91237), (7621, 91453)], ?_⟩
  decide +kernel

theorem binary_slice_25_checked : ∃ rows, binarySliceCheck 7625 rows = true := by
  refine ⟨[
    (7639, 30557), (7643, 611441), (7649, 183577),
    (7669, 30677), (7673, 276229), (7681, 17359061),
    (7687, 184489), (7703, 154061), (7717, 30869),
    (7723, 30893), (7727, 5439809), (7741, 92893)], ?_⟩
  decide +kernel

theorem binary_slice_26_checked : ∃ rows, binarySliceCheck 7753 rows = true := by
  refine ⟨[
    (7753, 31013), (7757, 173198297), (7759, 294407497),
    (7789, 5826173), (7793, 155861), (7823, 48440017),
    (7829, 62633), (7841, 470461), (7853, 659653),
    (7867, 31469), (7877, 248566613), (7879, 31517)], ?_⟩
  decide +kernel

theorem binary_slice_27_checked : ∃ rows, binarySliceCheck 7881 rows = true := by
  refine ⟨[
    (7883, 94597), (7907, 2182333), (7919, 348437),
    (7927, 9797773), (7933, 1364477), (7937, 380977),
    (7949, 865073773), (7951, 127217), (7963, 19875649),
    (7993, 31973)], ?_⟩
  decide +kernel


end OMA.Erdos1052Z11FiveLargeBinaryHalfIndexSieve
