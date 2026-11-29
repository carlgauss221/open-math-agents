import Erdos1052Z11AssignedSourcesAt119002003
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11DeepAssignedSourcesAt87093247

open private smooth_source_cases from Erdos1052Z11AssignedSourcesAt119002003

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

private def witness3832102867 : ℕ → ℕ
  | 1 => 31
  | 4 => 5
  | 16 => 11
  | 22 => 13
  | _ => 3

/-- Exhaust the cofactors below 64 for a source assigned to 3832102867. -/
theorem assigned_source3832102867_ge {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 3832102867 ∣ p + 1)
    (hmin : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({11} : Finset ℕ) → q ∣ p + 1 → 3832102867 ≤ q) :
    490509166975 ≤ p := by
  have h := smooth_source_cases (N := 64) (witness := witness3832102867)
    (exceptions := ∅) hp hp2 (by decide) hd (by decide) (by decide) hmin (by decide +kernel)
  exact h.resolve_left (by simp)

private def witness2618044087 : ℕ → ℕ
  | 1 => 31193
  | 4 => 5
  | 16 => 11
  | _ => 3

/-- Exhaust the cofactors below 22 for a source assigned to 2618044087. -/
theorem assigned_source2618044087_ge {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 2618044087 ∣ p + 1)
    (hmin : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({11} : Finset ℕ) → q ∣ p + 1 → 2618044087 ≤ q) :
    115193939827 ≤ p := by
  have h := smooth_source_cases (N := 22) (witness := witness2618044087)
    (exceptions := ∅) hp hp2 (by decide) hd (by decide) (by decide) hmin (by decide +kernel)
  exact h.resolve_left (by simp)

private def witness2704591 : ℕ → ℕ
  | 4 | 256 | 1936 => 7
  | 16 => 11
  | 64 => 13
  | 88 | 1408 => 5
  | 121 => 223
  | 352 => 67
  | 1024 => 311
  | 2662 => 23
  | _ => 3

/-- Exhaust the cofactors below 4096 for a source assigned to 2704591. -/
theorem assigned_source2704591_cases {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 2704591 ∣ p + 1)
    (hmin : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({11} : Finset ℕ) → q ∣ p + 1 → 2704591 ≤ q) :
    p = 5409181 ∨ p = 119002003 ∨ p = 2618044087 ∨ 22156009471 ≤ p := by
  have h := smooth_source_cases (N := 4096) (witness := witness2704591)
    (exceptions := {5409181, 119002003, 2618044087}) hp hp2 (by decide) hd (by decide)
    (by decide) hmin (by decide +kernel)
  simpa only [Finset.mem_insert, Finset.mem_singleton, or_assoc] using h

end OMA.Erdos1052Z11DeepAssignedSourcesAt87093247
