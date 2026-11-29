import Erdos1052Z11AssignedSourcesAt119002003
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11AssignedSourcesAtFourClosePrimes

open private smooth_source_cases from Erdos1052Z11AssignedSourcesAt119002003

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

private def witness2618044087 : ℕ → ℕ
  | 1 => 31193
  | 4 | 64 | 484 | 1024 | 7744 => 5
  | 16 => 11
  | 88 | 256 | 1936 | 5632 => 7
  | 352 => 19
  | 2662 => 17
  | 4096 => 3088171
  | _ => 3

/-- Exhaust the cofactors below 10648 for a source assigned to 2618044087. -/
theorem assigned_source2618044087_cases {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 2618044087 ∣ p + 1)
    (hmin : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({11} : Finset ℕ) → q ∣ p + 1 → 2618044087 ≤ q) :
    p = 115193939827 ∨ p = 633566669053 ∨ p = 7372412148991 ∨ 55753866876751 ≤ p := by
  have h := smooth_source_cases (N := 10648) (witness := witness2618044087)
    (exceptions := {115193939827, 633566669053, 7372412148991}) hp hp2 (by decide) hd (by decide) (by decide) hmin (by decide +kernel)
  simpa only [Finset.mem_insert, Finset.mem_singleton, or_assoc] using h

private def witness3832102867 : ℕ → ℕ
  | 1 => 31
  | 4 | 64 | 484 | 1024 => 5
  | 16 => 11
  | 22 | 256 => 13
  | 88 => 41
  | 1408 => 37
  | 1936 => 23
  | _ => 3

/-- Exhaust the cofactors below 2662 for a source assigned to 3832102867. -/
theorem assigned_source3832102867_cases {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 3832102867 ∣ p + 1)
    (hmin : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({11} : Finset ℕ) → q ∣ p + 1 → 3832102867 ≤ q) :
    p = 927368893813 ∨ p = 2697800418367 ∨ 20402115663907 ≤ p := by
  have h := smooth_source_cases (N := 2662) (witness := witness3832102867)
    (exceptions := {927368893813, 2697800418367}) hp hp2 (by decide) hd (by decide) (by decide) hmin (by decide +kernel)
  simpa only [Finset.mem_insert, Finset.mem_singleton, or_assoc] using h

private def witness3429742093 : ℕ → ℕ
  | 1 | 16 | 121 | 256 | 1936 | 4096 | 14641 => 5
  | 4 | 88 | 5632 | 16384 => 7
  | 22 => 43
  | 64 => 11
  | 352 => 479
  | 484 => 13
  | 1024 => 17
  | 2662 => 37
  | 7744 => 3108103
  | 10648 => 617
  | _ => 3

/-- Exhaust the cofactors below 22528 for a source assigned to 3429742093. -/
theorem assigned_source3429742093_cases {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 3429742093 ∣ p + 1)
    (hmin : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({11} : Finset ℕ) → q ∣ p + 1 → 3429742093 ≤ q) :
    p = 9658153733887 ∨ 154530459742207 ≤ p := by
  have h := smooth_source_cases (N := 22528) (witness := witness3429742093)
    (exceptions := {9658153733887}) hp hp2 (by decide) hd (by decide) (by decide) hmin (by decide +kernel)
  simpa only [Finset.mem_singleton] using h

end OMA.Erdos1052Z11AssignedSourcesAtFourClosePrimes
