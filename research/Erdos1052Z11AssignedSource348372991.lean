import Erdos1052Z11SourceCutsAt82903
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11AssignedSource348372991

open private smooth_source_cases from Erdos1052Z11SourceCutsAt82903

/-- The first five admissible cofactors of a source assigned to 348372991 are composite. -/
theorem assigned_source_ge {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 348372991 ∣ p + 1)
    (hmin : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({11} : Finset ℕ) → q ∣ p + 1 → 348372991 ≤ q) :
    11147935711 ≤ p := by
  have h := smooth_source_cases (N := 16)
    (witness := fun k => if k = 1 then 7109 else if k = 4 then 7 else 3)
    (exceptions := ∅) hp hp2 (by decide) hd (by decide) (by decide) hmin (by decide +kernel)
  exact h.resolve_left (by simp)

end OMA.Erdos1052Z11AssignedSource348372991
