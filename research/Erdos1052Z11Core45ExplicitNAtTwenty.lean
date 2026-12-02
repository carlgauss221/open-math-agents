import Erdos1052Z11Core45MixedDenominatorProductBound
import Erdos1052Z11Core45CoarseSmallLargeCountExponents
import Erdos1052Z11AtMostTenLargeAtTwenty
import Erdos1052Z11Core45ExteriorParity
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11Core45ExplicitNAtTwenty

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11AtMostTenLargeAtTwenty (core45_nine_or_ten_large_profiles_at_twenty)
open OMA.Erdos1052Z11Core45MixedDenominatorProductBound (core45_n_le_of_large_count_and_small_product)
open OMA.Erdos1052Z11Core45ExteriorParity (core45_even_exterior_card)
open private small_exterior_product_le from Erdos1052Z11Core45CoarseSmallLargeCountExponents

set_option maxRecDepth 18000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 2000000

/-- Explicit bounds on the integer in both close-prime profiles with at most
twenty exteriors. -/
theorem core45_n_le_at_twenty {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 20 → n ≤ (10 : ℕ) ^ 1921681 ∧
      ((∀ c ∈ closePrimes, ¬ c ∣ n) → n ≤ (10 : ℕ) ^ 1835665) := by
  intro P T hCount
  let G := T.filter (fun q => 10 ^ 45 < q)
  let S := T.filter (fun q => q ≤ 10 ^ 45)
  by_cases hLarge : 9 ≤ G.card
  · obtain ⟨_, hCases, _, hProduct, hFarProduct⟩ :=
      core45_nine_or_ten_large_profiles_at_twenty h hS hm4 he4 hb hCore hCount hLarge
    change G.card = 9 ∨ G.card = 10 at hCases
    have hBound (close : Bool)
        (hProd : (∏ q ∈ S, q) ≤ 10 ^ (45 * (10 - G.card) + (if close then 271 else 250))) :
        n ≤ 10 ^ (if close then 1921681 else 1835665) := by
      let p := 45 * (10 - G.card) + (if close then 271 else 250)
      let d := G.card + 2
      have hGeneral := core45_n_le_of_large_count_and_small_product (p := p) (d := d)
        h hS hm4 he4 hb hCore (le_rfl : G.card + 2 ≤ d) (show d ≤ 12 by dsimp [d]; omega) hProd
      have hExponent : 855 + p + (198 + p) * (2 ^ d - 1) ≤ if close then 1921681 else 1835665 := by
        dsimp only [d, p]
        rcases hCases with hCard | hCard <;> rw [hCard] <;> cases close <;> decide
      exact hGeneral.trans (Nat.pow_le_pow_right (by decide) hExponent)
    refine ⟨?_, fun hAbsent => ?_⟩
    · simpa only [if_true] using hBound true hProduct
    · simpa only [Bool.false_eq_true, if_false] using hBound false (hFarProduct hAbsent)
  have hSLe : S.card ≤ 20 := (Finset.card_le_card (Finset.filter_subset _ _)).trans hCount
  have hProd : (∏ q ∈ S, q) ≤ 10 ^ 900 := small_exterior_product_le hSLe
  have hD : G.card + 2 ≤ 10 := by omega
  have hBound : n ≤ 10 ^ 1125009 :=
    core45_n_le_of_large_count_and_small_product (p := 900) (d := 10)
      h hS hm4 he4 hb hCore hD (by decide) hProd
  exact ⟨hBound.trans (Nat.pow_le_pow_right (by decide) (by decide)),
    fun _ => hBound.trans (Nat.pow_le_pow_right (by decide) (by decide))⟩

/-- Above the corresponding integer bound, parity forces at least
twenty-two exteriors. -/
theorem core45_at_least_twenty_two_exteriors_of_large_n {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    ((10 : ℕ) ^ 1921681 < n → 22 ≤ T.card) ∧
      ((∀ c ∈ closePrimes, ¬ c ∣ n) → (10 : ℕ) ^ 1835665 < n → 22 ≤ T.card) := by
  intro P T
  have hEven : T.card % 2 = 0 := core45_even_exterior_card h hS hm4 he4 hb hCore
  have hLarge {B : ℕ} (hBound : T.card ≤ 20 → n ≤ B) (hAbove : B < n) :
      22 ≤ T.card := by
    by_contra hSmall
    exact hAbove.not_ge (hBound (by omega))
  exact ⟨hLarge (fun hCount => (core45_n_le_at_twenty h hS hm4 he4 hb hCore hCount).1),
    fun hAbsent =>
      hLarge (fun hCount => (core45_n_le_at_twenty h hS hm4 he4 hb hCore hCount).2 hAbsent)⟩

#print axioms core45_n_le_at_twenty
#print axioms core45_at_least_twenty_two_exteriors_of_large_n

end OMA.Erdos1052Z11Core45ExplicitNAtTwenty
