import Erdos1052Z11AssignedSourcesAt119002003
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11DeepAssignedSourcesAt77948683

open private smooth_source_cases from Erdos1052Z11AssignedSourcesAt119002003

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

private def witness3429742051 : ℕ → ℕ
  | 1 => 19
  | 4 => 7
  | 16 => 11
  | 22 => 13
  | 64 => 71
  | 88 => 5
  | 121 => 151
  | _ => 3

/-- Exhaust the cofactors below 256 for a source assigned to 3429742051. -/
theorem assigned_source3429742051_ge {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 3429742051 ∣ p + 1)
    (hmin : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({11} : Finset ℕ) → q ∣ p + 1 → 3429742051 ≤ q) :
    1756027930111 ≤ p := by
  have h := smooth_source_cases (N := 256) (witness := witness3429742051)
    (exceptions := ∅) hp hp2 (by decide) hd (by decide) (by decide) hmin (by decide +kernel)
  exact h.resolve_left (by simp)

private def witness348372991 : ℕ → ℕ
  | 1 => 7109
  | 4 => 7
  | 16 => 11
  | 22 => 1319
  | 64 => 173
  | 88 => 5
  | 121 => 13
  | _ => 3

/-- Exhaust the cofactors below 256 for a source assigned to 348372991. -/
theorem assigned_source348372991_ge {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 348372991 ∣ p + 1)
    (hmin : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({11} : Finset ℕ) → q ∣ p + 1 → 348372991 ≤ q) :
    178366971391 ≤ p := by
  have h := smooth_source_cases (N := 256) (witness := witness348372991)
    (exceptions := ∅) hp hp2 (by decide) hd (by decide) (by decide) hmin (by decide +kernel)
  exact h.resolve_left (by simp)

private def witness428717761 : ℕ → ℕ
  | 1 => 37
  | 4 => 157
  | 16 => 11
  | 22 => 29
  | 64 => 131
  | 88 => 5
  | 121 => 251
  | _ => 3

/-- Exhaust the cofactors below 256 for a source assigned to 428717761. -/
theorem assigned_source428717761_ge {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 428717761 ∣ p + 1)
    (hmin : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({11} : Finset ℕ) → q ∣ p + 1 → 428717761 ≤ q) :
    219503493631 ≤ p := by
  have h := smooth_source_cases (N := 256) (witness := witness428717761)
    (exceptions := ∅) hp hp2 (by decide) hd (by decide) (by decide) hmin (by decide +kernel)
  exact h.resolve_left (by simp)

private def witness738197503 : ℕ → ℕ
  | 1 | 16 | 121 => 5
  | 4 | 88 => 7
  | 22 => 84431
  | 64 => 53
  | _ => 3

/-- Exhaust the cofactors below 256 for a source assigned to 738197503. -/
theorem assigned_source738197503_ge {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 738197503 ∣ p + 1)
    (hmin : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({11} : Finset ℕ) → q ∣ p + 1 → 738197503 ≤ q) :
    377957121535 ≤ p := by
  have h := smooth_source_cases (N := 256) (witness := witness738197503)
    (exceptions := ∅) hp hp2 (by decide) hd (by decide) (by decide) hmin (by decide +kernel)
  exact h.resolve_left (by simp)

end OMA.Erdos1052Z11DeepAssignedSourcesAt77948683
