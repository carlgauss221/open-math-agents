import Erdos1052Z11AssignedSourcesAt119002003
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11WideAssignedSources10307263

open private smooth_source_cases from Erdos1052Z11AssignedSourcesAt119002003

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

private def witness10307263 : ℕ → ℕ
  | 1 | 16 | 121 | 256 => 5
  | 4 | 88 => 7
  | _ => 3

/-- Exhaust the cofactors below 352 for a source assigned to 10307263. -/
theorem assigned_source10307263_cases {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 10307263 ∣ p + 1)
    (hmin : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({11} : Finset ℕ) → q ∣ p + 1 → 10307263 ≤ q) :
    p = 453519571 ∨ p = 1319329663 ∨ 7256313151 ≤ p := by
  have h := smooth_source_cases (N := 352) (witness := witness10307263)
    (exceptions := {453519571, 1319329663}) hp hp2 (by decide) hd (by decide)
    (by decide) hmin (by decide +kernel)
  simpa only [Finset.mem_insert, Finset.mem_singleton, or_assoc] using h

private def witness1319329663 : ℕ → ℕ
  | 1 | 16 => 5
  | 4 => 7
  | 22 => 31
  | _ => 3

/-- Exhaust the cofactors below 64 for a source assigned to 1319329663. -/
theorem assigned_source1319329663_ge {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 1319329663 ∣ p + 1)
    (hmin : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({11} : Finset ℕ) → q ∣ p + 1 → 1319329663 ≤ q) :
    168874196863 ≤ p := by
  have h := smooth_source_cases (N := 64) (witness := witness1319329663)
    (exceptions := ∅) hp hp2 (by decide) hd (by decide) (by decide) hmin (by decide +kernel)
  exact h.resolve_left (by simp)

end OMA.Erdos1052Z11WideAssignedSources10307263
