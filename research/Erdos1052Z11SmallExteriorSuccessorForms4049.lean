import Erdos1052Z11FarNineCatalogData
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Nat.Init

namespace OMA.Erdos1052Z11SmallExteriorSuccessorForms4049

open OMA.Erdos1052Z11FarNineCatalogData (farTwoFreeMultiplierList)

/-- The coefficient and offset pairs that can occur inside the cutoff. -/
def smallExteriorTransforms4049 : List (ℕ × ℕ) := [(1, 0), (2, 1), (4, 3), (8, 7), (8, 1)]

private theorem compose_small_exterior_transform {p q b c d : ℕ}
    (hbLo : 25364273089539473407 ≤ b) (hpHi : p ≤ 241167077249648952964)
    (hTransform : (c, d) ∈ smallExteriorTransforms4049) (hq : q = c * b - d)
    (hStep : p + 1 = 2 * q ∨ p + 1 = 8 * q) :
    ∃ C D : ℕ, (C, D) ∈ smallExteriorTransforms4049 ∧ p = C * b - D := by
  simp [smallExteriorTransforms4049] at hTransform
  rcases hTransform with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rcases hStep with hTwo | hEight
    · exact ⟨2, 1, by decide, by omega⟩
    · exact ⟨8, 1, by decide, by omega⟩
  · rcases hStep with hTwo | hEight
    · exact ⟨4, 3, by decide, by omega⟩
    · omega
  · rcases hStep with hTwo | hEight
    · exact ⟨8, 7, by decide, by omega⟩
    · omega
  · rcases hStep with hTwo | hEight <;> omega
  · rcases hStep with hTwo | hEight <;> omega

/-- Small exteriors obtained by successor steps have one of the five
coefficient and offset pairs applied to an exterior of the pure form. -/
theorem small_exterior_successor_forms_4049 {T : Finset ℕ} {p : ℕ}
    (hFloor : ∀ q ∈ T, 25364273089539473407 ≤ q ∧ q % 3 = 1)
    (hShape : ∀ q ∈ T, q ≤ 241167077249648952964 →
      (∃ a j A : ℕ, 1 ≤ a ∧ a ≤ 67 ∧ j ≤ 19 ∧ A ∈ farTwoFreeMultiplierList ∧
        q = 2 ^ a * 11 ^ j * A - 1) ∨
      (∃ d ∈ T, d < q ∧ (q + 1 = 2 * d ∨ q + 1 = 8 * d))) :
    p ∈ T → p ≤ 241167077249648952964 →
      ∃ a j A c d : ℕ, 1 ≤ a ∧ a ≤ 67 ∧ j ≤ 19 ∧ A ∈ farTwoFreeMultiplierList ∧
        (c, d) ∈ smallExteriorTransforms4049 ∧ p = c * (2 ^ a * 11 ^ j * A - 1) - d ∧
        25364273089539473407 ≤ 2 ^ a * 11 ^ j * A - 1 ∧
        2 ^ a * 11 ^ j * A - 1 ≤ 241167077249648952964 ∧
        (2 ^ a * 11 ^ j * A - 1) % 3 = 1 := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro hp hpHi
    rcases hShape p hp hpHi with ⟨a, j, A, ha, haHi, hj, hA, hEq⟩ | ⟨q, hq, hLess, hStep⟩
    · obtain ⟨hpLo, hpMod⟩ := hFloor p hp
      exact ⟨a, j, A, 1, 0, ha, haHi, hj, hA, by decide,
        by simpa only [Nat.one_mul, Nat.sub_zero] using hEq, hEq ▸ hpLo, hEq ▸ hpHi, hEq ▸ hpMod⟩
    · obtain ⟨a, j, A, c, d, ha, haHi, hj, hA, hcd, hEq, hBaseLo, hBaseHi, hBaseMod⟩ :=
        ih q hLess hq (hLess.le.trans hpHi)
      obtain ⟨C, D, hCD, hpEq⟩ := compose_small_exterior_transform hBaseLo hpHi hcd hEq hStep
      exact ⟨a, j, A, C, D, ha, haHi, hj, hA, hCD, hpEq, hBaseLo, hBaseHi, hBaseMod⟩

#print axioms small_exterior_successor_forms_4049

end OMA.Erdos1052Z11SmallExteriorSuccessorForms4049
