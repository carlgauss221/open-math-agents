import Erdos1052Z11SourceCutsAt82903
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11WideSource46137211At493567Third

open private smooth_source_cases from Erdos1052Z11SourceCutsAt82903

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

private def witness : ℕ → ℕ
  | 2 => 3
  | 4 => 7
  | 8 => 3
  | 11 => 3
  | 16 => 11
  | 22 => 269
  | 32 => 3
  | 44 => 3
  | 64 => 23
  | 88 => 5
  | 121 => 191
  | 128 => 3
  | 176 => 3
  | 242 => 3
  | 256 => 7
  | 352 => 11827
  | 484 => 5281
  | 512 => 3
  | 704 => 3
  | 968 => 3
  | _ => 0

/-- A source assigned to 46137211 is 92274421 or at least 94489008127. -/
theorem assigned_source46137211_cases {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 46137211 ∣ p + 1)
    (hmin : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({11} : Finset ℕ) → q ∣ p + 1 → 46137211 ≤ q) :
    p = 92274421 ∨ 94489008127 ≤ p := by
  have h := smooth_source_cases (N := 1024) (witness := witness) (exceptions := {92274421})
    hp hp2 (by decide) hd (by decide) (by decide) hmin (by decide +kernel)
  simpa only [Finset.mem_singleton] using h

end OMA.Erdos1052Z11WideSource46137211At493567Third
