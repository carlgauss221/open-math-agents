import Erdos1052H2Z53Without6781
import Erdos1052H2Z53With6781

/-!
# Incomplete 3391 cores for the repeated prime 53

If 3391 divides a large solution and neither of the two cores containing
13567 is complete, the remaining branch has 8191 and omits 13567.
-/

namespace OMA.Erdos1052Z53With421.Branch8191

/-- When neither 13567 core occurs in a large solution, the remaining alternatives
are 16381, or 27127 together with both Mersenne divisors. -/
theorem large_h2_3391_with_incomplete_cores {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53)
    (he : n.factorization 53 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) (hd3391 : 3391 ∣ n)
    (hBase : ∀ p ∈ ({7, 13, 127, 211, 421} : Finset ℕ), p ∣ n)
    (hAbsent : ∀ C ∈ ([{7, 13, 127, 211, 421, 3391, 6781, 13567},
      {7, 13, 127, 211, 421, 3391, 8191, 13567}] : List (Finset ℕ)),
      ∃ p ∈ C, ¬ p ∣ n) :
    8191 ∣ n ∧ ¬ 13567 ∣ n ∧
      (16381 ∣ n ∨ (27127 ∣ n ∧ 131071 ∣ n ∧ 524287 ∣ n)) := by
  have h6781 : ¬ 6781 ∣ n := by
    intro h6
    have h13567 :=
      (OMA.Erdos1052Z53With421.Branch6781.large_h2_divisors_of_6781 h hS he h4 ha hd3391 h6).1
    obtain ⟨p, hp, hnp⟩ := hAbsent {7, 13, 127, 211, 421, 3391, 6781, 13567} (by decide)
    apply hnp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | assumption | exact hBase _ (by decide)
  have h8191 := (large_h2_3391_requires_6781_or_8191 h hS he h4 ha hd3391).resolve_left h6781
  have h13567 : ¬ 13567 ∣ n := by
    intro h13
    obtain ⟨p, hp, hnp⟩ := hAbsent {7, 13, 127, 211, 421, 3391, 8191, 13567} (by decide)
    apply hnp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | assumption | exact hBase _ (by decide)
  refine ⟨h8191, h13567, ?_⟩
  by_cases h16381 : 16381 ∣ n
  · exact Or.inl h16381
  · have hFurther := large_h2_8191_further_divisors h hS he h4 ha hd3391 h8191
    have h27127 := (hFurther.resolve_left h13567).resolve_left h16381
    exact Or.inr ⟨h27127, large_h2_8191_requires_both_mersenne
      h hS he h4 ha hd3391 h8191 h13567 h16381⟩

end OMA.Erdos1052Z53With421.Branch8191
