import Erdos1052Z11Without240283
import Erdos1052Z11UniqueSource862117
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11ExteriorPaths

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts exists_child path_bound two_mul_le one_add_le_B B_step)
open private W B from Erdos1052Z11Without240283
open private supported_eleven from Erdos1052Z11UniqueSource862117

/-- Core factors without a supplier among the known primes. -/
def availableCoreFactors (C : Finset ℕ) : Finset ℕ :=
  C.filter (fun c => ∀ q ∈ C, ¬ c ∣ q + 1)

/-- Use only factors outside the core to join exterior primes into paths.
The final vertex of each path has all odd successor factors in the core or equal to 11. -/
theorem exterior_path_bound {m e : ℕ} {P C : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p) :
    ∃ R ⊆ P \ C,
      (∀ p ∈ R, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p + 1 → c ∈ insert 11 C) ∧
      (∏ p ∈ P \ C, W p) ≤ ∏ p ∈ R, B p := by
  obtain ⟨hFactor, _, hUnique, _, _, _, _, _⟩ := facts hP (supported_eleven (e := e)) E
  obtain ⟨child, hChild⟩ := exists_child (insert 11 C)
  let D := P \ C
  have hD (p : ℕ) (hp : p ∈ D) : p ∈ P := (Finset.mem_sdiff.mp hp).1
  have child_in (p : ℕ) (hp : p ∈ D) (hne : child p ≠ 1) : child p ∈ D := by
    obtain ⟨hc, hc2, hOut⟩ := (hChild p).2.2.1 hne
    have hOut' : child p ≠ 11 ∧ child p ∉ C := by simpa using hOut
    exact Finset.mem_sdiff.mpr ⟨hFactor _ hc hc2 (by simpa using hOut'.1)
      p (hD p hp) (hChild p).1, hOut'.2⟩
  have child_ne_one (p : ℕ) (hp : child p ∈ D) : child p ≠ 1 := (hP _ (hD _ hp)).1.ne_one
  have child_double (p : ℕ) (hp : p ∈ D) (hc : child p ∈ D) : 2 * child p ≤ p + 1 :=
    two_mul_le (hP _ (hD _ hc)).1 (hP _ (hD _ hc)).2
      (hP p (hD p hp)).1 (hP p (hD p hp)).2 (hChild p).1
  have hBound := path_bound child B D.card D rfl
    (fun p hp => (hP p (hD p hp)).1.pos)
    (fun p hp hc => by
      have hTwo := (hP _ (hD _ hc)).1.two_le
      have hDouble := child_double p hp hc
      omega)
    (fun p hp q hq hc heq => by
      obtain ⟨hPrime, hNotTwo, hOut⟩ := (hChild p).2.2.1 (child_ne_one p hc)
      have hOutside : child p ≠ 11 ∧ child p ∉ C := by simpa using hOut
      have hNotEleven : child p ∉ ({11} : Finset ℕ) := by simpa using hOutside.1
      exact hUnique _ hPrime hNotTwo hNotEleven p (hD p hp) q (hD q hq)
        (hChild p).1 (heq ▸ (hChild q).1))
    (fun p hp => one_add_le_B (hP p (hD p hp)).1.two_le)
    (fun p hp hc => B_step (hP _ (hD _ hc)).1.two_le (child_double p hp hc))
  refine ⟨D.filter (fun p => child p ∉ D), Finset.filter_subset _ _, ?_, hBound⟩
  intro p hp
  obtain ⟨hpD, hOut⟩ := Finset.mem_filter.mp hp
  exact (hChild p).2.1 (by
    by_contra hne
    exact hOut (child_in p hpD hne))

end OMA.Erdos1052Z11ExteriorPaths
