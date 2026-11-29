import Erdos1052Z11WideSourceCuts228223And493567
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11AssignedSource3429742051

open private smooth_source_cases from Erdos1052Z11WideSourceCuts228223And493567

set_option maxRecDepth 16384
set_option maxHeartbeats 1500000

private def factorRows : List (ℕ × ℕ) := [
  (1, 19),
  (2, 3),
  (4, 7),
  (8, 3),
  (11, 3),
  (16, 11),
  (22, 13),
  (32, 3),
  (44, 3),
  (64, 71),
  (88, 5),
  (121, 151),
  (128, 3),
  (176, 3),
  (242, 3),
  (256, 7),
  (352, 41),
  (484, 29),
  (512, 3),
  (704, 3),
  (968, 3),
  (1024, 2617),
  (1331, 3),
  (1408, 5),
  (1936, 7),
  (2048, 3),
  (2662, 61291),
  (2816, 3),
  (3872, 3),
  (4096, 43),
  (5324, 3),
  (5632, 7),
  (7744, 13),
  (8192, 3),
  (10648, 5),
  (11264, 3),
  (14641, 7),
  (15488, 3),
  (16384, 7),
  (21296, 3),
  (22528, 5),
  (29282, 3),
  (30976, 5898757),
  (32768, 3),
  (42592, 7),
  (45056, 3),
  (58564, 433),
  (61952, 3),
  (65536, 1327),
  (85184, 3),
  (90112, 13),
  (117128, 3),
  (123904, 7),
  (131072, 3),
  (161051, 3),
  (170368, 5),
  (180224, 3)
]

/-- Every source assigned to 3429742051 is at least 1565492040210745. -/
theorem assigned_source3429742051_ge {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 3429742051 ∣ p + 1)
    (hmin : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({11} : Finset ℕ) → q ∣ p + 1 → 3429742051 ≤ q) :
    1565492040210745 ≤ p := by
  have h := smooth_source_cases (N := 228223) (rows := factorRows) (exceptions := ∅)
    hp hp2 (by decide) hd (by decide) (by decide) (by decide) hmin (by decide +kernel)
  simpa only [Finset.notMem_empty, false_or] using h

end OMA.Erdos1052Z11AssignedSource3429742051
