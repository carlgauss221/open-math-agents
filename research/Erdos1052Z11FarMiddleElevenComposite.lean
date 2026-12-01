import Erdos1052Z11CompositeSeedBlocksThrough1954
import Erdos1052Z11CompositeSeedBlocksThrough2558

namespace OMA.Erdos1052Z11FarMiddleElevenComposite

open OMA.Erdos1052Z11CompositeSeedBlocksThrough1954 (eleven_seed_composite_through_1954)
open OMA.Erdos1052Z11CompositeSeedBlocksThrough2558 (eleven_seed_composite_through_2558)

set_option maxRecDepth 14000
set_option exponentiation.threshold 2600

/-- The five upper half-indices in the middle catalog have composite normalized seeds. -/
theorem far_middle_upper_eleven_seed_not_prime {t : ℕ}
    (ht : t ∈ ([977, 1181, 1223, 1229, 1279] : List ℕ)) :
    ¬ ((1 + (11 : ℕ) ^ (2 * t)) / 122).Prime := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact (eleven_seed_composite_through_1954 (e := 1954) (Or.inr rfl)).2
  · exact (eleven_seed_composite_through_2558 (e := 2362) (Or.inl rfl)).2
  · exact (eleven_seed_composite_through_2558 (e := 2446) (Or.inr (Or.inl rfl))).2
  · exact (eleven_seed_composite_through_2558 (e := 2458) (Or.inr (Or.inr (Or.inl rfl)))).2
  · exact (eleven_seed_composite_through_2558 (e := 2558) (Or.inr (Or.inr (Or.inr rfl)))).2

#print axioms far_middle_upper_eleven_seed_not_prime

end OMA.Erdos1052Z11FarMiddleElevenComposite
