import Erdos1052Z11AssignedSourcesAt119002003
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11AssignedSource959512447

open private smooth_source_cases from Erdos1052Z11AssignedSourcesAt119002003

set_option maxRecDepth 16384
set_option maxHeartbeats 1500000

/-- Proper divisors for the nonmultiples of three in this finite cofactor table. -/
private def witness : ℕ → ℕ
  | 1 => 3593
  | 4 => 5
  | 16 => 12289
  | 22 => 23
  | 64 => 5
  | 121 => 29
  | 256 => 191
  | 484 => 5
  | 1024 => 5
  | 1408 => 43
  | 1936 => 36761
  | _ => 3

/-- A source assigned to 959512447 is one of the two small exceptions or is at least
5108444267827. -/
theorem assigned_source959512447_cases {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 959512447 ∣ p + 1)
    (hmin : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({11} : Finset ℕ) → q ∣ p + 1 → 959512447 ≤ q) :
    p = 168874190671 ∨ p = 675496762687 ∨ 5108444267827 ≤ p := by
  have h := smooth_source_cases (N := 2662) (witness := witness)
    (exceptions := {168874190671, 675496762687})
    hp hp2 (by decide) hd (by decide) (by decide) hmin (by decide +kernel)
  simpa only [Finset.mem_insert, Finset.mem_singleton, or_assoc] using h

end OMA.Erdos1052Z11AssignedSource959512447
