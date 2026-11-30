import Erdos1052Z11FiniteTailWeightBounds
import Erdos1052Z11FifthExteriorAfterCore45
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearExactTenCountBalance

open scoped BigOperators
open OMA.Erdos1052Z11ExteriorSeedBounds (abundance_eq_of_balance seedRatio)
open OMA.Erdos1052Z11FiniteTailWeightBounds (seeded_prefix_tail_ge_two_of_floors)
open private W from Erdos1052Z11Without240283
open private core_prod_lt_two from Erdos1052Z11FifthExteriorAfterCore45

/-- A cap for the abundance of a prefix and its remaining primes bounds the
least remaining prime. -/
theorem cutoff_of_count_abundance {m e k t L A N : ℕ} {P D : Finset ℕ}
    (hP : ∀ x ∈ P, x.Prime ∧ x ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ x ∈ P, (x + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ x ∈ P, x)
    (hD : D ⊆ P) (hk : (P \ D).card = k)
    (hLeast : t ∈ P \ D ∧ ∀ x ∈ P \ D, t ≤ x)
    (hL : 3 ≤ L) (hm : 414 ≤ m) (he : 78 ≤ e)
    (hW : (∏ x ∈ D, W x) = (A : ℚ) / N)
    (hCap : seedRatio 414 78 * ((A : ℚ) / N) * W L ^ k < 2) : t < L := by
  by_contra! hNot
  have hFloor : ∀ x ∈ P \ D, L ≤ x := fun x hx => hNot.trans (hLeast.2 x hx)
  have hLPos : 0 < L := (by decide : 0 < (3 : ℕ)).trans_le hL
  have hUpper := seeded_prefix_tail_ge_two_of_floors hm he hD hk hFloor hLPos
    (abundance_eq_of_balance hP E)
  rw [hW] at hUpper
  exact (not_lt_of_ge hUpper) hCap

/-- The rational product for any prefix of a balanced prime set is strictly
below two, expressed as an inequality on its numerator and denominator. -/
theorem raw_products_lt_two_of_balance {m e A N : ℕ} {P D : Finset ℕ}
    (hP : ∀ x ∈ P, x.Prime ∧ x ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ x ∈ P, (x + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ x ∈ P, x)
    (hD : D ⊆ P) (hN : 0 < N)
    (hW : (∏ x ∈ D, W x) = (A : ℚ) / N) : A < 2 * N := by
  have hRaw := core_prod_lt_two hP E hD
  rw [hW] at hRaw
  have hNQ : (0 : ℚ) < N := by exact_mod_cast hN
  have hCross := (div_lt_iff₀ hNQ).mp hRaw
  exact_mod_cast hCross

end OMA.Erdos1052Z11NearExactTenCountBalance
