import Erdos1052Z11SourceCutsAt82903
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SourceChainsAt252706303

open private smooth_source_cases from Erdos1052Z11SourceCutsAt82903

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

private def witness10307263 : ℕ → ℕ
  | 1 => 5
  | 2 => 3
  | 4 => 7
  | 8 => 3
  | 11 => 3
  | 16 => 5
  | 32 => 3
  | 44 => 3
  | _ => 0

/-- The certified source cases for 10307263 from cofactors below 64. -/
theorem assigned_source10307263_cases {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 10307263 ∣ p + 1)
    (hmin : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({11} : Finset ℕ) → q ∣ p + 1 → 10307263 ≤ q) :
    p = 453519571 ∨ 1319329663 ≤ p := by
  have h := smooth_source_cases (N := 64) (witness := witness10307263) (exceptions := {453519571})
    hp hp2 (by decide) hd (by decide) (by decide) hmin (by decide +kernel)
  simpa only [Finset.mem_singleton] using h

private def witness453519571 : ℕ → ℕ
  | 2 => 3
  | 4 => 7
  | 8 => 3
  | 11 => 3
  | 16 => 11
  | 22 => 30697
  | 32 => 3
  | 44 => 3
  | 64 => 139
  | 88 => 5
  | 121 => 47
  | 128 => 3
  | 176 => 3
  | 242 => 3
  | _ => 0

/-- The certified source cases for 453519571 from cofactors below 256. -/
theorem assigned_source453519571_cases {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 453519571 ∣ p + 1)
    (hmin : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({11} : Finset ℕ) → q ∣ p + 1 → 453519571 ≤ q) :
    p = 907039141 ∨ 232202020351 ≤ p := by
  have h := smooth_source_cases (N := 256) (witness := witness453519571) (exceptions := {907039141})
    hp hp2 (by decide) hd (by decide) (by decide) hmin (by decide +kernel)
  simpa only [Finset.mem_singleton] using h

private def witness907039141 : ℕ → ℕ
  | 1 => 43
  | 2 => 3
  | 4 => 7
  | 8 => 3
  | 11 => 3
  | 16 => 19
  | 22 => 13
  | 32 => 3
  | 44 => 3
  | _ => 0

/-- The certified source cases for 907039141 from cofactors below 64. -/
theorem assigned_source907039141_ge {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 907039141 ∣ p + 1)
    (hmin : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({11} : Finset ℕ) → q ∣ p + 1 → 907039141 ≤ q) :
    116101010047 ≤ p := by
  have h := smooth_source_cases (N := 64) (witness := witness907039141) (exceptions := ∅)
    hp hp2 (by decide) hd (by decide) (by decide) hmin (by decide +kernel)
  exact h.resolve_left (by simp)

private def witness1331923 : ℕ → ℕ
  | 1 => 5
  | 2 => 3
  | 4 => 29
  | 8 => 3
  | 11 => 3
  | 16 => 5
  | 22 => 13
  | 32 => 3
  | 44 => 3
  | 64 => 23
  | 88 => 19
  | 121 => 5
  | 128 => 3
  | 176 => 3
  | 242 => 3
  | 256 => 5
  | 352 => 29
  | 512 => 3
  | 704 => 3
  | 968 => 3
  | 1024 => 67
  | 1331 => 3
  | 1408 => 43
  | 1936 => 5
  | 2048 => 3
  | 2662 => 4463
  | _ => 0

/-- The certified source cases for 1331923 from cofactors below 2663. -/
theorem assigned_source1331923_cases {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 1331923 ∣ p + 1)
    (hmin : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({11} : Finset ℕ) → q ∣ p + 1 → 1331923 ≤ q) :
    p = 1289301463 ∨ 7093821897 ≤ p := by
  have h := smooth_source_cases (N := 2663) (witness := witness1331923) (exceptions := {1289301463})
    hp hp2 (by decide) hd (by decide) (by decide) hmin (by decide +kernel)
  simpa only [Finset.mem_singleton] using h

private def witness1289301463 : ℕ → ℕ
  | 1 => 5
  | 2 => 3
  | 4 => 73
  | 8 => 3
  | 11 => 3
  | 16 => 5
  | 22 => 13
  | 32 => 3
  | 44 => 3
  | _ => 0

/-- The certified source cases for 1289301463 from cofactors below 64. -/
theorem assigned_source1289301463_ge {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 1289301463 ∣ p + 1)
    (hmin : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({11} : Finset ℕ) → q ∣ p + 1 → 1289301463 ≤ q) :
    165030587263 ≤ p := by
  have h := smooth_source_cases (N := 64) (witness := witness1289301463) (exceptions := ∅)
    hp hp2 (by decide) hd (by decide) (by decide) hmin (by decide +kernel)
  exact h.resolve_left (by simp)

private def witness7496191 : ℕ → ℕ
  | 1 => 2953
  | 2 => 3
  | 4 => 61
  | 8 => 3
  | 11 => 3
  | 16 => 11
  | 22 => 43
  | 32 => 3
  | 44 => 3
  | 88 => 5
  | 121 => 18913
  | 128 => 3
  | 176 => 3
  | 242 => 3
  | _ => 0

/-- The certified source cases for 7496191 from cofactors below 256. -/
theorem assigned_source7496191_cases {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 7496191 ∣ p + 1)
    (hmin : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({11} : Finset ℕ) → q ∣ p + 1 → 7496191 ≤ q) :
    p = 959512447 ∨ 3838049791 ≤ p := by
  have h := smooth_source_cases (N := 256) (witness := witness7496191) (exceptions := {959512447})
    hp hp2 (by decide) hd (by decide) (by decide) hmin (by decide +kernel)
  simpa only [Finset.mem_singleton] using h

private def witness959512447 : ℕ → ℕ
  | 1 => 3593
  | 2 => 3
  | 4 => 5
  | 8 => 3
  | 11 => 3
  | 16 => 12289
  | 22 => 23
  | 32 => 3
  | 44 => 3
  | _ => 0

/-- The certified source cases for 959512447 from cofactors below 64. -/
theorem assigned_source959512447_ge {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 959512447 ∣ p + 1)
    (hmin : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({11} : Finset ℕ) → q ∣ p + 1 → 959512447 ≤ q) :
    122817593215 ≤ p := by
  have h := smooth_source_cases (N := 64) (witness := witness959512447) (exceptions := ∅)
    hp hp2 (by decide) hd (by decide) (by decide) hmin (by decide +kernel)
  exact h.resolve_left (by simp)

end OMA.Erdos1052Z11SourceChainsAt252706303
