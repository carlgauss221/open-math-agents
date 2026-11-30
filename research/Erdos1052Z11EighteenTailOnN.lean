import Erdos1052Z11FourLargeAtEighteen
import Erdos1052Z11EighteenGroupedTail
import Erdos1052Z11LeastPrimeCandidatesAfterCore45
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11EighteenTailOnN

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FourLargeAtEighteen (core45_four_large_at_eighteen)
open OMA.Erdos1052Z11EighteenGroupedTail
  (eighteen_grouped_tail_cap_of_weights near_eighteen_grouped_tail_cap_of_weights
    four_weights_at_five_e45_le)
open OMA.Erdos1052Z11LeastPrimeCandidatesAfterCore45 (least_prime_cases)
open private W from Erdos1052Z11Without240283

/-- The four large factors count as one factor at cutoffs through `10^45`. -/
theorem core45_eighteen_tail_cap {n b j L : ℕ} {U : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 18 → U ⊆ T → U.card = j → (∀ p ∈ U, p < 5 * 10 ^ 45) →
    0 < L → L ≤ 10 ^ 45 → (∀ p ∈ T \ U, L ≤ p) →
    (∏ p ∈ T \ U, W p) ≤ W L ^ (15 - j) := by
  dsimp only
  intro hCount hU hUCard hShort hL hLHi hFloor
  obtain ⟨H, hH, hHCard, hBig⟩ := core45_four_large_at_eighteen h hS hm4 he4 hb hCore hCount
  exact eighteen_grouped_tail_cap_of_weights hCount hH hHCard
    (fun p hp => (hBig p hp).le) hU hUCard hShort (by decide) hL hFloor
    (four_weights_at_five_e45_le hL hLHi)

/-- A close prime in the prefix removes one more factor from the abundance bound. -/
theorem core45_near_eighteen_tail_cap {n b c j L : ℕ} {A : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let C := coreWith2179742219647188991 b
    let D := insert c C
    (P \ C).card ≤ 18 → D ⊆ A → A ⊆ P → A.card = D.card + j →
    (∀ p ∈ A \ D, p < 5 * 10 ^ 45) → 0 < L → L ≤ 10 ^ 45 →
    (∀ p ∈ P \ A, L ≤ p) → (∏ p ∈ P \ A, W p) ≤ W L ^ (14 - j) := by
  dsimp only
  intro hCount hDA hAP hACard hShort hL hLHi hFloor
  obtain ⟨p, hp, _, _, hClose⟩ := least_prime_cases h hS hm4 he4 hb hCore
  have hcT := hClose c hc hcD ▸ hp
  have hcSmall := (by decide +kernel : ∀ q ∈ closePrimes, q < 5 * 10 ^ 45) c hc
  obtain ⟨H, hH, hHCard, hBig⟩ := core45_four_large_at_eighteen h hS hm4 he4 hb hCore hCount
  exact near_eighteen_grouped_tail_cap_of_weights hCount hH hHCard
    (fun p hp => (hBig p hp).le) hcT hcSmall hDA hAP hACard hShort (by decide) hL hFloor
    (four_weights_at_five_e45_le hL hLHi)

#print axioms core45_eighteen_tail_cap
#print axioms core45_near_eighteen_tail_cap

end OMA.Erdos1052Z11EighteenTailOnN
