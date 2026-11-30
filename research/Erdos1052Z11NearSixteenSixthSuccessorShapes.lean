import Erdos1052Z11NearExactTenSeventhSuccessorShapes
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearSixteenSixthSuccessorShapes

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991 closePrimes)
open OMA.Erdos1052Z11NearMinimumSupport (availableFactors available_factors_data)
open OMA.Erdos1052Z11NearExactTenSeventhSuccessorShapes (near_exact_ten_seventh_successor_shape)
open private bounded_successor_exponents from Erdos1052Z11NearSixSuccessorShapes

set_option exponentiation.threshold 512

/-- Below the sixth cutoff for sixteen exteriors, the successor uses only the enlarged core or one
earlier exterior prime. -/
theorem near_sixteen_sixth_successor_shape {m e b c x : ℕ} {P U : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hD : insert c (coreWith2179742219647188991 b) ⊆ P)
    (hU : U ⊆ P \ insert c (coreWith2179742219647188991 b))
    (hUFloor : ∀ d ∈ U, 41000000000000000000 ≤ d)
    (hx : x ∈ P \ (insert c (coreWith2179742219647188991 b) ∪ U))
    (hxMin : ∀ q ∈ P \ (insert c (coreWith2179742219647188991 b) ∪ U), x ≤ q)
    (hxHi : x < 641 * 10 ^ 26) :
    (∃ a j : ℕ, ∃ F : Finset ℕ, 1 ≤ a ∧ a ≤ 95 ∧ j ≤ 27 ∧ F ⊆ availableFactors b c ∧
      F.card ≤ 3 ∧ x + 1 = 2 ^ a * 11 ^ j * ∏ d ∈ F, d) ∨
    (∃ a j d : ℕ, 1 ≤ a ∧ a ≤ 30 ∧ j ≤ 8 ∧ d ∈ U ∧ x + 1 = 2 ^ a * 11 ^ j * d) := by
  have hWider : x < 17 * 10 ^ 28 + 3 * 10 ^ 19 := hxHi.trans (by decide +kernel)
  have hxBound : x + 1 ≤ 641 * 10 ^ 26 := Nat.succ_le_of_lt hxHi
  rcases near_exact_ten_seventh_successor_shape hP E hm4 he4 hb hc hD hU hUFloor hx hxMin hWider with
    ⟨a, j, F, ha, _, _, hF, hCard, hEq⟩ | ⟨a, j, d, ha, _, _, hd, hEq⟩ |
    ⟨d, f, hd, _, hf, hEq⟩
  · obtain ⟨_, hAvailable, _, _, _⟩ := available_factors_data hb hc
    have hProd : 1 ≤ ∏ d ∈ F, d :=
      Finset.prod_pos fun d hd => (hP d (hD (hAvailable (hF hd)))).1.pos
    obtain ⟨haMax, hjMax⟩ := bounded_successor_exponents (aMax := 95) (jMax := 27)
      ha hProd (hEq ▸ hxBound) (by decide +kernel) (by decide +kernel)
    exact Or.inl ⟨a, j, F, ha, haMax, hjMax, hF, hCard, hEq⟩
  · obtain ⟨haMax, hjMax⟩ := bounded_successor_exponents (aMax := 30) (jMax := 8)
      ha (hUFloor d hd) (hEq ▸ hxBound) (by decide +kernel) (by decide +kernel)
    exact Or.inr ⟨a, j, d, ha, haMax, hjMax, hd, hEq⟩
  · rw [hEq, hf] at hxBound
    have hLower := Nat.mul_le_mul_right 907039141 (Nat.mul_le_mul_left 2 (hUFloor d hd))
    exact ((not_le_of_gt (by decide +kernel :
      641 * 10 ^ 26 < 2 * 41000000000000000000 * 907039141)) (hLower.trans hxBound)).elim

end OMA.Erdos1052Z11NearSixteenSixthSuccessorShapes
