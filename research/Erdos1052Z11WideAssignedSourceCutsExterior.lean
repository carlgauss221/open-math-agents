import Erdos1052Z11AssignedSourcesAt119002003
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11WideAssignedSourceCutsExterior

open private smooth_source_cases from Erdos1052Z11AssignedSourcesAt119002003

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

private def witness16240345087 : ℕ → ℕ
  | 4 | 64 | 484 | 1024 => 5
  | 16 => 11
  | 22 => 419
  | 88 | 256 | 1936 => 7
  | 121 | 1408 => 13
  | 352 => 560761
  | _ => 3

/-- Exhaust the cofactors below 2662 for a source assigned to 16240345087. -/
theorem assigned_source16240345087_cases {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 16240345087 ∣ p + 1)
    (hmin : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({11} : Finset ℕ) → q ∣ p + 1 → 16240345087 ≤ q) :
    p = 32480690173 ∨ 86463597243187 ≤ p := by
  have h := smooth_source_cases (N := 2662) (witness := witness16240345087)
    (exceptions := {32480690173}) hp hp2 (by decide) hd (by decide) (by decide) hmin (by decide +kernel)
  simpa only [Finset.mem_singleton] using h

private def witness32480690173 : ℕ → ℕ
  | 1 | 16 | 121 | 256 | 1936 | 4096 | 14641 | 30976 => 5
  | 4 | 88 | 5632 | 16384 => 7
  | 22 => 17
  | 64 => 11
  | 352 => 792229
  | 484 => 349
  | 1024 => 85381
  | 1408 => 434437
  | 2662 => 293
  | 7744 => 2099197
  | 10648 => 144611
  | 22528 => 181
  | _ => 3

/-- Exhaust the cofactors below 32768 for a source assigned to 32480690173. -/
theorem assigned_source32480690173_ge {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 32480690173 ∣ p + 1)
    (hmin : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({11} : Finset ℕ) → q ∣ p + 1 → 32480690173 ≤ q) :
    2128654511177727 ≤ p := by
  have h := smooth_source_cases (N := 32768) (witness := witness32480690173)
    (exceptions := ∅) hp hp2 (by decide) hd (by decide) (by decide) hmin (by decide +kernel)
  exact h.resolve_left (by simp)

private def witness27437936767 : ℕ → ℕ
  | 1 | 352 => 13
  | 4 | 64 | 484 | 1024 => 5
  | 16 => 11
  | 22 => 23
  | 88 => 79
  | 121 => 829
  | 256 => 3037
  | 1408 => 131
  | 1936 => 173
  | _ => 3

/-- Exhaust the cofactors below 2662 for a source assigned to 27437936767. -/
theorem assigned_source27437936767_ge {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 27437936767 ∣ p + 1)
    (hmin : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({11} : Finset ℕ) → q ∣ p + 1 → 27437936767 ≤ q) :
    146079575347507 ≤ p := by
  have h := smooth_source_cases (N := 2662) (witness := witness27437936767)
    (exceptions := ∅) hp hp2 (by decide) hd (by decide) (by decide) hmin (by decide +kernel)
  exact h.resolve_left (by simp)

private def witness738197503 : ℕ → ℕ
  | 1 | 16 | 121 | 256 => 5
  | 4 | 88 => 7
  | 22 => 84431
  | 64 => 53
  | 352 => 41
  | 484 => 271
  | 1024 => 149
  | _ => 3

/-- Exhaust the cofactors below 1408 for a source assigned to 738197503. -/
theorem assigned_source738197503_ge {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 738197503 ∣ p + 1)
    (hmin : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({11} : Finset ℕ) → q ∣ p + 1 → 738197503 ≤ q) :
    2078764168447 ≤ p := by
  have h := smooth_source_cases (N := 1408) (witness := witness738197503)
    (exceptions := ∅) hp hp2 (by decide) hd (by decide) (by decide) hmin (by decide +kernel)
  exact h.resolve_left (by simp)

private def witness2147483647 : ℕ → ℕ
  | 1 => 9241
  | 4 | 64 => 5
  | 16 => 17
  | 22 => 71719
  | 88 => 7
  | _ => 3

/-- Exhaust the cofactors below 121 for a source assigned to 2147483647. -/
theorem assigned_source2147483647_ge {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 2147483647 ∣ p + 1)
    (hmin : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({11} : Finset ℕ) → q ∣ p + 1 → 2147483647 ≤ q) :
    519691042573 ≤ p := by
  have h := smooth_source_cases (N := 121) (witness := witness2147483647)
    (exceptions := ∅) hp hp2 (by decide) hd (by decide) (by decide) hmin (by decide +kernel)
  exact h.resolve_left (by simp)

private def witness21076565773 : ℕ → ℕ
  | 1 | 16 => 5
  | 4 => 9433
  | 22 | 64 => 7
  | _ => 3

/-- Exhaust the cofactors below 88 for a source assigned to 21076565773. -/
theorem assigned_source21076565773_ge {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 21076565773 ∣ p + 1)
    (hmin : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({11} : Finset ℕ) → q ∣ p + 1 → 21076565773 ≤ q) :
    3709475576047 ≤ p := by
  have h := smooth_source_cases (N := 88) (witness := witness21076565773)
    (exceptions := ∅) hp hp2 (by decide) hd (by decide) (by decide) hmin (by decide +kernel)
  exact h.resolve_left (by simp)

end OMA.Erdos1052Z11WideAssignedSourceCutsExterior
