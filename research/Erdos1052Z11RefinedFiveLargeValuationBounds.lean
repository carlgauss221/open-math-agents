import Erdos1052Z11FiveLargeElevenRefinement
import Erdos1052Z11SixLargeShortEleven
import Erdos1052Z11FarSmallExteriorProduct
import Erdos1052Z11NearSevenSmallExteriorProduct
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11RefinedFiveLargeValuationBounds

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FiveLargeElevenRefinement (core45_eleven_power_lt_of_five_large)
open OMA.Erdos1052Z11SixLargeShortEleven (core45_eleven_ge_838_of_five_large)
open OMA.Erdos1052Z11FarSmallExteriorProduct (core45_far_small_product_bounds)
open OMA.Erdos1052Z11NearSevenSmallExteriorProduct (core45_near_small_exterior_product_le_442)
open private no_high_binary_of_five_large from Erdos1052Z11FiveLargeBinaryValuationBound

set_option maxRecDepth 22000
set_option maxHeartbeats 7000000
set_option exponentiation.threshold 40000

private theorem valuation_bounds_of_product {n b M L₁ L₂ mMax eMax a : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hM : 0 < M) (hL : 0 < L₁) (hLOrder : L₁ ≤ L₂)
    (hRSize : L₂ + 1 < 2 ^ (mMax / 2 - 1160))
    (hBinarySize : 5 * M * L₁ * L₂ < 2 ^ (2 * (mMax / 4)))
    (hScale₁ : 1022 * (10 ^ 194 * M) < L₁)
    (hScale₂ : 1022 * (10 ^ 194 * (M * L₁)) < L₂)
    (ha : 2 ≤ a) (hFoldedDen : 2 ^ (mMax - 1) * (10 ^ 194 * M) ≤ 10 ^ (a - 2))
    (hElevenFloor : 122 * M * 10 ^ (6 * a) ≤ 11 ^ eMax) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 18 → (T.filter (fun p => 10 ^ 45 < p)).card ≤ 5 →
      (∏ p ∈ T.filter (fun p => p ≤ 10 ^ 45), p) ≤ M →
      padicValNat 2 n < mMax ∧ n.factorization 11 < eMax := by
  dsimp only
  intro hCount hG hProduct
  have heLarge := core45_eleven_ge_838_of_five_large h hS hm4 he4 hb hCore hCount hG
  have hm : padicValNat 2 n < mMax := by
    by_contra! hmLo
    exact no_high_binary_of_five_large h hS hm4 he4 hb hCore heLarge hL hLOrder
      (hRSize.trans_le (Nat.pow_le_pow_right Nat.zero_lt_two (by omega)))
      (hBinarySize.trans_le (Nat.pow_le_pow_right Nat.zero_lt_two (by omega)))
      hScale₁ hScale₂ hCount hG hProduct
  refine ⟨hm, ?_⟩
  by_contra! heLo
  have hDen : 2 ^ padicValNat 2 n * (10 ^ 194 * M) ≤ 10 ^ (a - 2) :=
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))).trans hFoldedDen
  have hEleven := core45_eleven_power_lt_of_five_large h hS hm4 he4 hb hCore heLarge hM ha
    hDen hCount hG hProduct
  exact hEleven.not_ge (hElevenFloor.trans (Nat.pow_le_pow_right (by decide) heLo))

/-- The nine short exteriors give tighter valuation bounds in the far profile. -/
theorem core45_far_five_large_valuation_bounds {n b : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 18 → (T.filter (fun p => 10 ^ 45 < p)).card ≤ 5 →
      padicValNat 2 n < 15142 ∧ n.factorization 11 < 30223 := by
  dsimp only
  intro hCount hG
  obtain ⟨_, _, _, _, hProduct⟩ :=
    core45_far_small_product_bounds h hS hm4 he4 hb hCore hAbsent hCount
  exact valuation_bounds_of_product (M := 10 ^ 421) (L₁ := 10 ^ 619) (L₂ := 10 ^ 1238)
    (mMax := 15142) (eMax := 30223) (a := 5175) h hS hm4 he4 hb hCore
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel) hCount hG hProduct

/-- Seven short exteriors give the corresponding bounds in a close profile. -/
theorem core45_near_five_large_valuation_bounds {n b c : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 18 → (T.filter (fun p => 10 ^ 45 < p)).card ≤ 5 →
      padicValNat 2 n < 15702 ∧ n.factorization 11 < 31337 := by
  dsimp only
  intro hCount hG
  have hProduct := core45_near_small_exterior_product_le_442 h hS hm4 he4 hb hCore hc hcD hCount
  exact valuation_bounds_of_product (M := 10 ^ 442) (L₁ := 10 ^ 640) (L₂ := 10 ^ 1280)
    (mMax := 15702) (eMax := 31337) (a := 5365) h hS hm4 he4 hb hCore
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel) hCount hG hProduct

/-- Either profile with five large exteriors satisfies the refined uniform bounds. -/
theorem core45_five_large_valuation_bounds {n b : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 18 → (T.filter (fun p => 10 ^ 45 < p)).card ≤ 5 →
      padicValNat 2 n < 15702 ∧ n.factorization 11 < 31337 := by
  dsimp only
  intro hCount hG
  by_cases hNear : ∃ c ∈ closePrimes, c ∣ n
  · obtain ⟨c, hc, hcD⟩ := hNear
    exact core45_near_five_large_valuation_bounds h hS hm4 he4 hb hCore hc hcD hCount hG
  · obtain ⟨hm, he⟩ := core45_far_five_large_valuation_bounds h hS hm4 he4 hb hCore
      (fun c hc hcD => hNear ⟨c, hc, hcD⟩) hCount hG
    exact ⟨hm.trans (by decide), he.trans (by decide)⟩

#print axioms core45_far_five_large_valuation_bounds
#print axioms core45_near_five_large_valuation_bounds
#print axioms core45_five_large_valuation_bounds

end OMA.Erdos1052Z11RefinedFiveLargeValuationBounds
