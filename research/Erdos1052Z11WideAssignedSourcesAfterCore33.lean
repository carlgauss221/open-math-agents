import Erdos1052Z11AssignedSourcesAt119002003
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11WideAssignedSourcesAfterCore33

open private smooth_source_cases from Erdos1052Z11AssignedSourcesAt119002003

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

private def witness1289301463 : ℕ → ℕ
  | 1 | 16 | 121 | 256 | 1936 | 4096 | 14641 | 30976 => 5
  | 4 => 73
  | 22 => 13
  | 88 => 1163
  | 352 | 1024 | 2662 | 7744 | 22528 => 7
  | 484 => 179671
  | 1408 => 43
  | 5632 => 691
  | 10648 => 53
  | 16384 => 11
  | _ => 3

/-- Exhaust the cofactors below 32768 for a source assigned to 1289301463. -/
theorem assigned_source1289301463_cases {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 1289301463 ∣ p + 1)
    (hmin : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({11} : Finset ℕ) → q ∣ p + 1 → 1289301463 ≤ q) :
    p = 165030587263 ∨ 84495660679167 ≤ p := by
  have h := smooth_source_cases (N := 32768) (witness := witness1289301463)
    (exceptions := {165030587263}) hp hp2 (by decide) hd (by decide) (by decide) hmin (by decide +kernel)
  simpa only [Finset.mem_singleton] using h

private def witness2147477503 : ℕ → ℕ
  | 1 | 16 | 121 | 256 | 1936 | 4096 | 14641 | 30976 => 5
  | 4 | 352 => 29
  | 22 => 80513
  | 64 => 1511
  | 88 | 2662 => 13
  | 484 => 1361
  | 1024 => 11
  | 5632 => 271
  | 7744 => 17
  | 10648 => 541
  | 22528 => 229
  | _ => 3

/-- Exhaust the cofactors below 32768 for a source assigned to 2147477503. -/
theorem assigned_source2147477503_cases {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 2147477503 ∣ p + 1)
    (hmin : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({11} : Finset ℕ) → q ∣ p + 1 → 2147477503 ≤ q) :
    p = 6047296648447 ∨ p = 70368542818303 ∨ 140737085636607 ≤ p := by
  have h := smooth_source_cases (N := 32768) (witness := witness2147477503)
    (exceptions := {6047296648447, 70368542818303}) hp hp2 (by decide) hd (by decide) (by decide) hmin (by decide +kernel)
  simpa only [Finset.mem_insert, Finset.mem_singleton, or_assoc] using h

private def witness2147483647 : ℕ → ℕ
  | 1 => 9241
  | 4 | 64 | 484 | 1024 | 7744 | 16384 => 5
  | 16 | 4096 => 17
  | 22 => 71719
  | 88 | 256 | 1936 | 5632 | 14641 => 7
  | 352 => 23
  | 1408 => 97
  | 2662 => 3613
  | 30976 => 103
  | _ => 3

/-- Exhaust the cofactors below 32768 for a source assigned to 2147483647. -/
theorem assigned_source2147483647_cases {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 2147483647 ∣ p + 1)
    (hmin : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({11} : Finset ℕ) → q ∣ p + 1 → 2147483647 ≤ q) :
    p = 519691042573 ∨ p = 45732811746511 ∨ p = 96757023199231 ∨ 140737488289791 ≤ p := by
  have h := smooth_source_cases (N := 32768) (witness := witness2147483647)
    (exceptions := {519691042573, 45732811746511, 96757023199231}) hp hp2 (by decide) hd (by decide) (by decide) hmin (by decide +kernel)
  simpa only [Finset.mem_insert, Finset.mem_singleton, or_assoc] using h

end OMA.Erdos1052Z11WideAssignedSourcesAfterCore33
