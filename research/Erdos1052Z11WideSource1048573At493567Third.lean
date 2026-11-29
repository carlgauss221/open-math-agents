import Erdos1052Z11SourceCutsAt82903
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11WideSource1048573At493567Third

open private smooth_source_cases from Erdos1052Z11SourceCutsAt82903

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

private def witness : ℕ → ℕ
  | 1 => 5
  | 2 => 3
  | 4 => 7
  | 8 => 3
  | 11 => 3
  | 16 => 5
  | 32 => 3
  | 44 => 3
  | 64 => 13
  | 88 => 7
  | 121 => 5
  | 128 => 3
  | 176 => 3
  | 242 => 3
  | 256 => 5
  | 352 => 19
  | 484 => 197
  | 512 => 3
  | 704 => 3
  | 968 => 3
  | _ => 0

/-- A source assigned to 1048573 is 46137211 or lies beyond the next cofactor range. -/
theorem assigned_source1048573_cases {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 1048573 ∣ p + 1)
    (hmin : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({11} : Finset ℕ) → q ∣ p + 1 → 1048573 ≤ q) :
    p = 46137211 ∨ 2147477503 ≤ p := by
  have h := smooth_source_cases (N := 1024) (witness := witness) (exceptions := {46137211})
    hp hp2 (by decide) hd (by decide) (by decide) hmin (by decide +kernel)
  simpa only [Finset.mem_singleton] using h

end OMA.Erdos1052Z11WideSource1048573At493567Third
