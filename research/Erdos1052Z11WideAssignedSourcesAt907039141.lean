import Erdos1052Z11AssignedSourcesAt119002003
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11WideAssignedSourcesAt907039141

open private smooth_source_cases from Erdos1052Z11AssignedSourcesAt119002003

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

private def witness1714871047 : ℕ → ℕ
  | 4 => 5
  | 16 => 11
  | 22 => 43
  | _ => 3

/-- Exhaust the cofactors below 64 for a source assigned to 1714871047. -/
theorem assigned_source1714871047_cases {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 1714871047 ∣ p + 1)
    (hmin : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({11} : Finset ℕ) → q ∣ p + 1 → 1714871047 ≤ q) :
    p = 3429742093 ∨ 219503494015 ≤ p := by
  have h := smooth_source_cases (N := 64) (witness := witness1714871047)
    (exceptions := {3429742093}) hp hp2 (by decide) hd (by decide) (by decide) hmin (by decide +kernel)
  simpa only [Finset.mem_singleton] using h

private def witness3429742093 : ℕ → ℕ
  | 1 | 16 | 121 => 5
  | 4 | 88 => 7
  | 22 => 43
  | 64 => 11
  | _ => 3

/-- Exhaust the cofactors below 256 for a source assigned to 3429742093. -/
theorem assigned_source3429742093_ge {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 3429742093 ∣ p + 1)
    (hmin : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({11} : Finset ℕ) → q ∣ p + 1 → 3429742093 ≤ q) :
    1756027951615 ≤ p := by
  have h := smooth_source_cases (N := 256) (witness := witness3429742093)
    (exceptions := ∅) hp hp2 (by decide) hd (by decide) (by decide) hmin (by decide +kernel)
  exact h.resolve_left (by simp)

private def witness7496191 : ℕ → ℕ
  | 1 => 2953
  | 4 => 61
  | 16 => 11
  | 22 => 43
  | 88 => 5
  | 121 => 18913
  | 256 => 139
  | 352 => 173
  | _ => 3

/-- Exhaust the cofactors below 484 for a source assigned to 7496191. -/
theorem assigned_source7496191_cases {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 7496191 ∣ p + 1)
    (hmin : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({11} : Finset ℕ) → q ∣ p + 1 → 7496191 ≤ q) :
    p = 959512447 ∨ 7256312887 ≤ p := by
  have h := smooth_source_cases (N := 484) (witness := witness7496191)
    (exceptions := {959512447}) hp hp2 (by decide) hd (by decide) (by decide) hmin (by decide +kernel)
  simpa only [Finset.mem_singleton] using h

private def witness2147477503 : ℕ → ℕ
  | 1 | 16 | 121 => 5
  | 4 => 29
  | 22 => 80513
  | 64 => 1511
  | 88 => 13
  | _ => 3

/-- Exhaust the cofactors below 256 for a source assigned to 2147477503. -/
theorem assigned_source2147477503_ge {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 2147477503 ∣ p + 1)
    (hmin : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({11} : Finset ℕ) → q ∣ p + 1 → 2147477503 ≤ q) :
    1099508481535 ≤ p := by
  have h := smooth_source_cases (N := 256) (witness := witness2147477503)
    (exceptions := ∅) hp hp2 (by decide) hd (by decide) (by decide) hmin (by decide +kernel)
  exact h.resolve_left (by simp)

end OMA.Erdos1052Z11WideAssignedSourcesAt907039141
