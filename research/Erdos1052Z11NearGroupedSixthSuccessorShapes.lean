import Erdos1052Z11NearExactTenSeventhSuccessorShapes
import Erdos1052Z11NearMinimumCandidateData

namespace OMA.Erdos1052Z11NearGroupedSixthSuccessorShapes

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991 closePrimes)
open OMA.Erdos1052Z11NearMinimumCandidates (nearMinimumCandidates)
open OMA.Erdos1052Z11NearMinimumSupport (availableFactors)
open OMA.Erdos1052Z11NearExactTenSeventhSuccessorShapes (near_exact_ten_seventh_successor_shape)

set_option exponentiation.threshold 512

/-- The first candidate in each of the four close profiles lies above
the common exterior floor. -/
theorem near_first_candidate_floor {b c p : ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes) (hp : p ∈ nearMinimumCandidates b c) :
    58922351164924629223 ≤ p :=
  (by decide +kernel : ∀ b ∈ partners, ∀ c ∈ closePrimes,
    ∀ p ∈ nearMinimumCandidates b c, 58922351164924629223 ≤ p) b hb c hc p hp

/-- For the sixth minimum below the grouped cutoff, the earlier exterior
floor rules out mixing an earlier prime with an available core factor. -/
theorem near_grouped_sixth_successor_shape {m e b c x : ℕ} {P U : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hD : insert c (coreWith2179742219647188991 b) ⊆ P)
    (hU : U ⊆ P \ insert c (coreWith2179742219647188991 b))
    (hUFloor : ∀ d ∈ U, 58922351164924629223 ≤ d)
    (hx : x ∈ P \ (insert c (coreWith2179742219647188991 b) ∪ U))
    (hxMin : ∀ q ∈ P \ (insert c (coreWith2179742219647188991 b) ∪ U), x ≤ q)
    (hxHi : x < 10 ^ 29) :
    (∃ a j : ℕ, ∃ F : Finset ℕ, 1 ≤ a ∧ j ≤ 27 ∧ F ⊆ availableFactors b c ∧
      F.card ≤ 3 ∧ x + 1 = 2 ^ a * 11 ^ j * ∏ d ∈ F, d) ∨
    (∃ a j d : ℕ, 1 ≤ a ∧ j ≤ 8 ∧ d ∈ U ∧ x + 1 = 2 ^ a * 11 ^ j * d) := by
  have hEarlierFloor : ∀ d ∈ U, 41000000000000000000 ≤ d :=
    fun d hd => (by decide : 41000000000000000000 ≤ 58922351164924629223).trans (hUFloor d hd)
  have hWider : x < 17 * 10 ^ 28 + 3 * 10 ^ 19 := hxHi.trans (by decide +kernel)
  rcases near_exact_ten_seventh_successor_shape hP E hm4 he4 hb hc hD hU hEarlierFloor hx hxMin
      hWider with
    ⟨a, j, F, ha, _, hj, hF, hCard, hEq⟩ | ⟨a, j, d, ha, _, hj, hd, hEq⟩ |
    ⟨d, f, hd, _, hf, hEq⟩
  · exact Or.inl ⟨a, j, F, ha, hj, hF, hCard, hEq⟩
  · exact Or.inr ⟨a, j, d, ha, hj, hd, hEq⟩
  · have hxBound : x + 1 ≤ 10 ^ 29 := Nat.succ_le_of_lt hxHi
    rw [hEq, hf] at hxBound
    have hLower := Nat.mul_le_mul_right 907039141 (Nat.mul_le_mul_left 2 (hUFloor d hd))
    exact ((not_le_of_gt (by decide +kernel :
      (10 : ℕ) ^ 29 < 2 * 58922351164924629223 * 907039141)) (hLower.trans hxBound)).elim

#print axioms near_first_candidate_floor
#print axioms near_grouped_sixth_successor_shape

end OMA.Erdos1052Z11NearGroupedSixthSuccessorShapes
