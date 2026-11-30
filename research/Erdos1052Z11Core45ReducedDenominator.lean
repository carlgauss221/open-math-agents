import Erdos1052Z11DivisorsAfter2179742219647188991
import Mathlib.Data.Rat.BigOperators
import Mathlib.Data.Rat.Lemmas

namespace OMA.Erdos1052Z11Core45ReducedDenominator

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open private W from Erdos1052Z11Without240283

set_option maxRecDepth 22000

private theorem den_nat_ratio_dvd (a d : ℕ) : ((a : ℚ) / (d : ℚ)).den ∣ d := by
  rw [← Rat.intCast_natCast a, ← Rat.intCast_natCast d, ← Rat.divInt_eq_div]
  exact Int.natCast_dvd_natCast.mp (Rat.den_dvd (a : ℤ) (d : ℤ))

private theorem den_weight_product_dvd {U : Finset ℕ} (hPositive : ∀ p ∈ U, 0 < p) :
    (∏ p ∈ U, W p).den ∣ ∏ p ∈ U, p := by
  have hWeight (p : ℕ) (hp : p ∈ U) : W p = ((↑(p + 1 : ℕ) : ℚ) / (p : ℚ)) := by
    have hpRat : (p : ℚ) ≠ 0 := by exact_mod_cast (hPositive p hp).ne'
    rw [W, Nat.cast_add, Nat.cast_one, add_div, div_self hpRat]
  rw [Finset.prod_congr rfl hWeight, Finset.prod_div_distrib]
  rw [← Nat.cast_prod (fun p => p + 1) U, ← Nat.cast_prod (fun p => p) U]
  exact den_nat_ratio_dvd _ _

private theorem core45_den_le :
    ∀ b ∈ partners, (∏ p ∈ coreWith2179742219647188991 b, W p).den ≤ 10 ^ 194 := by
  decide +kernel

/-- The reduced denominator of the core product bounds its contribution to
the denominator after multiplying by weights from a disjoint set. -/
theorem core45_prefix_reduced_den_le_of_product {b : ℕ} {U : Finset ℕ} {M : ℕ}
    (hb : b ∈ partners) (hDisjoint : Disjoint (coreWith2179742219647188991 b) U)
    (hPositive : ∀ p ∈ U, 0 < p) (hUProd : (∏ p ∈ U, p) ≤ M) :
    (∏ p ∈ coreWith2179742219647188991 b ∪ U, W p).den ≤ 10 ^ 194 * M := by
  rw [Finset.prod_union hDisjoint]
  have hTailDen : (∏ p ∈ U, W p).den ≤ M :=
    (Nat.le_of_dvd (Finset.prod_pos hPositive) (den_weight_product_dvd hPositive)).trans hUProd
  calc
    _ ≤ (∏ p ∈ coreWith2179742219647188991 b, W p).den * (∏ p ∈ U, W p).den :=
      Nat.le_of_dvd (Nat.mul_pos (Rat.den_pos _) (Rat.den_pos _)) (Rat.mul_den_dvd _ _)
    _ ≤ 10 ^ 194 * M := Nat.mul_le_mul (core45_den_le b hb) hTailDen

theorem core45_prefix_reduced_den_le {b : ℕ} {U : Finset ℕ}
    (hb : b ∈ partners) (hDisjoint : Disjoint (coreWith2179742219647188991 b) U)
    (hPositive : ∀ p ∈ U, 0 < p) (hUProd : (∏ p ∈ U, p) ≤ 10 ^ 304) :
    (∏ p ∈ coreWith2179742219647188991 b ∪ U, W p).den ≤ 10 ^ 498 := by
  calc
    _ ≤ 10 ^ 194 * 10 ^ 304 := core45_prefix_reduced_den_le_of_product hb hDisjoint hPositive hUProd
    _ = 10 ^ 498 := by rw [← pow_add]

#print axioms core45_den_le
#print axioms core45_prefix_reduced_den_le_of_product
#print axioms core45_prefix_reduced_den_le

end OMA.Erdos1052Z11Core45ReducedDenominator
