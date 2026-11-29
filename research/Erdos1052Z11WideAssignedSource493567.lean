import Erdos1052Z11AssignedSourcesAt119002003
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11WideAssignedSource493567

open private smooth_source_cases from Erdos1052Z11AssignedSourcesAt119002003

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

private def witness : ℕ → ℕ
  | 1 | 22 | 1408 | 4096 | 10648 | 30976 => 7
  | 4 | 64 | 484 | 1024 | 7744 | 16384 => 5
  | 16 => 41
  | 88 => 19
  | 121 => 5501
  | 352 => 73
  | 1936 => 5471
  | 2662 => 17
  | 5632 => 151
  | 14641 => 67
  | 22528 => 40849
  | _ => 3

/-- Exhaust the cofactors below 32768 for a source assigned to 493567. -/
theorem assigned_source493567_cases {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 493567 ∣ p + 1)
    (hmin : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({11} : Finset ℕ) → q ∣ p + 1 → 493567 ≤ q) :
    p = 252706303 ∨ 32346406911 ≤ p := by
  have h := smooth_source_cases (N := 32768) (witness := witness)
    (exceptions := {252706303}) hp hp2 (by decide) hd (by decide) (by decide) hmin (by decide +kernel)
  simpa only [Finset.mem_singleton] using h

end OMA.Erdos1052Z11WideAssignedSource493567
