import Erdos1052Z11AssignedSourcesAt119002003
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11WideAssignedSource1331923

open private smooth_source_cases from Erdos1052Z11AssignedSourcesAt119002003

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

private def witness : ℕ → ℕ
  | 1 | 16 | 121 | 256 | 1936 | 4096 | 14641 => 5
  | 4 | 352 => 29
  | 22 | 7744 => 13
  | 64 => 23
  | 88 => 19
  | 1024 => 67
  | 1408 => 43
  | 2662 => 4463
  | 5632 => 181
  | 10648 => 137
  | _ => 3

/-- Exhaust the cofactors below 16384 for a source assigned to 1331923. -/
theorem assigned_source1331923_cases {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 1331923 ∣ p + 1)
    (hmin : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({11} : Finset ℕ) → q ∣ p + 1 → 1331923 ≤ q) :
    p = 1289301463 ∨ 43644452863 ≤ p := by
  have h := smooth_source_cases (N := 16384) (witness := witness)
    (exceptions := {1289301463}) hp hp2 (by decide) hd (by decide) (by decide) hmin (by decide +kernel)
  simpa only [Finset.mem_singleton] using h

end OMA.Erdos1052Z11WideAssignedSource1331923
