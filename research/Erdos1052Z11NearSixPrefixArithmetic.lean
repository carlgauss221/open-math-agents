import Erdos1052Z11NearFourBounds
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearSixPrefixArithmetic

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open OMA.Erdos1052Z11NearFourBounds (nearProducts belowSeededCut extend_weight_eq lt_seeded_cut_of_balance)
open OMA.Erdos1052Z11ExteriorSeedBounds (seedRatio)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)
open private prefix_weight_lt_two from Erdos1052Z11NearFourBounds
open private W from Erdos1052Z11Without240283

set_option exponentiation.threshold 512

/-- The abundance thresholds for the five primes outside the enlarged core. -/
def firstLimit : ℕ := 531 * 10 ^ 18
def secondLimit : ℕ := 89 * 10 ^ 20
def thirdLimit : ℕ := 24 * 10 ^ 22
def fourthLimit : ℕ := 223 * 10 ^ 22
def fifthLimit : ℕ := 32 * 10 ^ 24

/-- The next weight leaves raw abundance below two and can still reach two with
the given number of primes beyond the prefix. -/
def nearFeasible (R : ℕ × ℕ) (k x : ℕ) : Prop :=
  let S := extendProducts R x
  S.1 < 2 * S.2 ∧ ¬ belowSeededCut R k x

instance (R : ℕ × ℕ) (k x : ℕ) : Decidable (nearFeasible R k x) := by
  unfold nearFeasible
  infer_instance

theorem first_cut_check {b c : ℕ} (hb : b ∈ partners) (hc : c ∈ closePrimes) :
    belowSeededCut (nearProducts b c) 5 firstLimit := by
  have hCheck : ∀ b ∈ partners, ∀ c ∈ closePrimes,
      belowSeededCut (nearProducts b c) 5 firstLimit := by decide +kernel
  exact hCheck b hb c hc

theorem near_feasible_of_balance {m e x k : ℕ} {P D : Finset ℕ} {R : ℕ × ℕ}
    (hm : 414 ≤ m) (he : 78 ≤ e) (hD : D ⊆ P) (hCard : (P \ D).card = k)
    (hx : x ∈ P \ D) (hMin : ∀ y ∈ P \ D, x ≤ y) (hxPos : 0 < x) (hB : 0 < R.2)
    (hWeight : ∏ p ∈ D, W p = (R.1 : ℚ) / R.2)
    (hAbundance : seedRatio m e * (∏ p ∈ P, W p) = 2) : nearFeasible R k x := by
  obtain ⟨hxP, hxD⟩ := Finset.mem_sdiff.mp hx
  have hNextD : insert x D ⊆ P := Finset.insert_subset hxP hD
  have hNextB : 0 < (extendProducts R x).2 := Nat.mul_pos hB hxPos
  have hRaw := prefix_weight_lt_two hNextD hAbundance
  rw [extend_weight_eq hxPos hxD hWeight, div_lt_iff₀ (show (0 : ℚ) < (extendProducts R x).2 by
    exact_mod_cast hNextB)] at hRaw
  refine ⟨by exact_mod_cast hRaw, fun hCheck => ?_⟩
  exact (Nat.lt_irrefl x) (lt_seeded_cut_of_balance hm he hD hCard hMin hxPos hxPos hB hWeight hAbundance hCheck)

end OMA.Erdos1052Z11NearSixPrefixArithmetic
