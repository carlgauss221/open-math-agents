import Erdos1052Z11LowerCutAtSixth959512447
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11LowerCutsAfterSource959512447

open scoped BigOperators
open OMA.Erdos1052Z11LowerCutAtSixth959512447 (coreWithFourSources)
open private lower_bound_of_extension from Erdos1052Z11After676147At493567Third

set_option maxRecDepth 20000

/-- The core with one more source of 959512447. -/
def coreWithSource (s : ℕ) : Finset ℕ := insert s coreWithFourSources

/-- With source 168874190671, every other simple prime is at least 7854773060503. -/
theorem further_ge_of_168874190671 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hCore : coreWithSource 168874190671 ⊆ P)
    (hp : p ∈ P) (hOut : p ∉ coreWithSource 168874190671) :
    7854773060503 ≤ p :=
  lower_bound_of_extension hP E hCore (by decide +kernel) hp hOut

/-- With source 675496762687, every other simple prime is at least 218890844147. -/
theorem further_ge_of_675496762687 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hCore : coreWithSource 675496762687 ⊆ P)
    (hp : p ∈ P) (hOut : p ∉ coreWithSource 675496762687) :
    218890844147 ≤ p :=
  lower_bound_of_extension hP E hCore (by decide +kernel) hp hOut

end OMA.Erdos1052Z11LowerCutsAfterSource959512447
