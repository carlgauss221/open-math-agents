import Erdos1052Z11SourceCutsAt82903
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11DeepSourcesFor7496191

open private smooth_source_cases from Erdos1052Z11SourceCutsAt82903

set_option maxRecDepth 16384
set_option maxHeartbeats 4500000

private def witness228223 : ℕ → ℕ
  | 1 => 5
  | 2 => 3
  | 4 => 17
  | 8 => 3
  | 11 => 3
  | 16 => 5
  | 22 => 13
  | 32 => 3
  | 44 => 3
  | 88 => 139
  | 121 => 5
  | 128 => 3
  | 176 => 3
  | 242 => 3
  | 256 => 5
  | 352 => 7
  | 484 => 1091
  | _ => 0

/-- If 228223 is assigned the source p, the finite search gives the listed possibilities. -/
theorem assigned_source228223_cases {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 228223 ∣ p + 1)
    (hmin : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({11} : Finset ℕ) → q ∣ p + 1 → 228223 ≤ q) :
    p = 29212543 ∨ 233700351 ≤ p := by
  have h := smooth_source_cases (N := 512) (witness := witness228223)
    (exceptions := {29212543}) hp hp2 (by decide) hd (by decide) (by decide) hmin (by decide +kernel)
  simpa only [Finset.mem_singleton] using h

private def witness29212543 : ℕ → ℕ
  | 1 => 5
  | 2 => 3
  | 4 => 17
  | 8 => 3
  | 11 => 3
  | 16 => 5
  | 22 => 29
  | 32 => 3
  | 44 => 3
  | 64 => 11
  | _ => 0

/-- If 29212543 is assigned the source p, the finite search gives the listed possibilities. -/
theorem assigned_source29212543_ge {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 29212543 ∣ p + 1)
    (hmin : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({11} : Finset ℕ) → q ∣ p + 1 → 29212543 ≤ q) :
    5141407567 ≤ p := by
  have h := smooth_source_cases (N := 88) (witness := witness29212543)
    (exceptions := ∅) hp hp2 (by decide) hd (by decide) (by decide) hmin (by decide +kernel)
  exact h.resolve_left (by simp)

private def witness493567 : ℕ → ℕ
  | 1 => 7
  | 2 => 3
  | 4 => 5
  | 8 => 3
  | 11 => 3
  | 16 => 41
  | 22 => 7
  | 32 => 3
  | 44 => 3
  | 64 => 5
  | 88 => 19
  | 121 => 5501
  | 128 => 3
  | 176 => 3
  | 242 => 3
  | 352 => 73
  | 484 => 5
  | 512 => 3
  | 704 => 3
  | 968 => 3
  | 1024 => 5
  | 1331 => 3
  | 1408 => 7
  | 1936 => 5471
  | _ => 0

/-- If 493567 is assigned the source p, the finite search gives the listed possibilities. -/
theorem assigned_source493567_cases {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 493567 ∣ p + 1)
    (hmin : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({11} : Finset ℕ) → q ∣ p + 1 → 493567 ≤ q) :
    p = 252706303 ∨ 2021650431 ≤ p := by
  have h := smooth_source_cases (N := 2048) (witness := witness493567)
    (exceptions := {252706303}) hp hp2 (by decide) hd (by decide) (by decide) hmin (by decide +kernel)
  simpa only [Finset.mem_singleton] using h

private def witness252706303 : ℕ → ℕ
  | 1 => 5
  | 2 => 3
  | 4 => 13
  | _ => 0

/-- If 252706303 is assigned the source p, the finite search gives the listed possibilities. -/
theorem assigned_source252706303_ge {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 252706303 ∣ p + 1)
    (hmin : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({11} : Finset ℕ) → q ∣ p + 1 → 252706303 ≤ q) :
    4043300847 ≤ p := by
  have h := smooth_source_cases (N := 8) (witness := witness252706303)
    (exceptions := ∅) hp hp2 (by decide) hd (by decide) (by decide) hmin (by decide +kernel)
  exact h.resolve_left (by simp)

private def witness1048573 : ℕ → ℕ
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
  | _ => 0

/-- If 1048573 is assigned the source p, the finite search gives the listed possibilities. -/
theorem assigned_source1048573_cases {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 1048573 ∣ p + 1)
    (hmin : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({11} : Finset ℕ) → q ∣ p + 1 → 1048573 ≤ q) :
    p = 46137211 ∨ 268434687 ≤ p := by
  have h := smooth_source_cases (N := 128) (witness := witness1048573)
    (exceptions := {46137211}) hp hp2 (by decide) hd (by decide) (by decide) hmin (by decide +kernel)
  simpa only [Finset.mem_singleton] using h

private def witness46137211 : ℕ → ℕ
  | 2 => 3
  | 4 => 7
  | 8 => 3
  | 11 => 3
  | _ => 0

/-- If 46137211 is assigned the source p, the finite search gives the listed possibilities. -/
theorem assigned_source46137211_cases {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 46137211 ∣ p + 1)
    (hmin : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({11} : Finset ℕ) → q ∣ p + 1 → 46137211 ≤ q) :
    p = 92274421 ∨ 1476390751 ≤ p := by
  have h := smooth_source_cases (N := 16) (witness := witness46137211)
    (exceptions := {92274421}) hp hp2 (by decide) hd (by decide) (by decide) hmin (by decide +kernel)
  simpa only [Finset.mem_singleton] using h

private def witness92274421 : ℕ → ℕ
  | 1 => 317
  | 2 => 3
  | 4 => 7
  | _ => 0

/-- If 92274421 is assigned the source p, the finite search gives the listed possibilities. -/
theorem assigned_source92274421_ge {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 92274421 ∣ p + 1)
    (hmin : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({11} : Finset ℕ) → q ∣ p + 1 → 92274421 ≤ q) :
    1476390735 ≤ p := by
  have h := smooth_source_cases (N := 8) (witness := witness92274421)
    (exceptions := ∅) hp hp2 (by decide) hd (by decide) (by decide) hmin (by decide +kernel)
  exact h.resolve_left (by simp)

private def witness2704591 : ℕ → ℕ
  | 2 => 3
  | 4 => 7
  | 8 => 3
  | 11 => 3
  | 16 => 11
  | 32 => 3
  | 44 => 3
  | _ => 0

/-- If 2704591 is assigned the source p, the finite search gives the listed possibilities. -/
theorem assigned_source2704591_cases {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 2704591 ∣ p + 1)
    (hmin : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({11} : Finset ℕ) → q ∣ p + 1 → 2704591 ≤ q) :
    p = 5409181 ∨ p = 119002003 ∨ 346187647 ≤ p := by
  have h := smooth_source_cases (N := 64) (witness := witness2704591)
    (exceptions := {5409181, 119002003}) hp hp2 (by decide) hd (by decide) (by decide) hmin (by decide +kernel)
  simpa only [Finset.mem_insert, Finset.mem_singleton, or_assoc] using h

private def witness119002003 : ℕ → ℕ
  | 1 => 5
  | 2 => 3
  | 4 => 7
  | _ => 0

/-- If 119002003 is assigned the source p, the finite search gives the listed possibilities. -/
theorem assigned_source119002003_ge {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 119002003 ∣ p + 1)
    (hmin : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({11} : Finset ℕ) → q ∣ p + 1 → 119002003 ≤ q) :
    1904032047 ≤ p := by
  have h := smooth_source_cases (N := 8) (witness := witness119002003)
    (exceptions := ∅) hp hp2 (by decide) hd (by decide) (by decide) hmin (by decide +kernel)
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
  | _ => 0

/-- If 1331923 is assigned the source p, the finite search gives the listed possibilities. -/
theorem assigned_source1331923_ge {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 1331923 ∣ p + 1)
    (hmin : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({11} : Finset ℕ) → q ∣ p + 1 → 1331923 ≤ q) :
    1289301463 ≤ p := by
  have h := smooth_source_cases (N := 484) (witness := witness1331923)
    (exceptions := ∅) hp hp2 (by decide) hd (by decide) (by decide) hmin (by decide +kernel)
  exact h.resolve_left (by simp)

private def witness29938303 : ℕ → ℕ
  | 1 => 5
  | 2 => 3
  | 4 => 13
  | 8 => 3
  | 11 => 3
  | 16 => 5
  | 22 => 1543
  | 32 => 3
  | 44 => 3
  | 64 => 131
  | _ => 0

/-- If 29938303 is assigned the source p, the finite search gives the listed possibilities. -/
theorem assigned_source29938303_ge {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 29938303 ∣ p + 1)
    (hmin : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({11} : Finset ℕ) → q ∣ p + 1 → 29938303 ≤ q) :
    5269141327 ≤ p := by
  have h := smooth_source_cases (N := 88) (witness := witness29938303)
    (exceptions := ∅) hp hp2 (by decide) hd (by decide) (by decide) hmin (by decide +kernel)
  exact h.resolve_left (by simp)
end OMA.Erdos1052Z11DeepSourcesFor7496191
