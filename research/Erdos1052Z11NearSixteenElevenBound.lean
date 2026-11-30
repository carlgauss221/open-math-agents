import Erdos1052Z11NearSixteenLowHalfIndices
import Erdos1052Z11NearSixteenTwelveShort
import Erdos1052Z11FixedFactorTailIteration
import Erdos1052Z11Core45ReducedDenominator
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearSixteenElevenBound

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NearSixteenLowHalfIndices (core45_near_sixteen_binary_le_5318)
open OMA.Erdos1052Z11NearSixteenTwelveShort (core45_near_twelve_short_at_sixteen)
open OMA.Erdos1052Z11FixedFactorTailIteration (no_abundance_balance_with_fixed_factor)
open OMA.Erdos1052Z11Core45ReducedDenominator (core45_prefix_reduced_den_le_of_product)
open OMA.Erdos1052Z11ExteriorSeedBounds (abundance_eq_of_balance seedRatio)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private den_weight_product_dvd from Erdos1052Z11Core45ReducedDenominator
open private W weight_one from Erdos1052Z11Without240283

set_option maxRecDepth 14000
set_option maxHeartbeats 4500000
set_option exponentiation.threshold 45000

/-- Folding the bounded binary weight into the short prefix gives a finite
window for the eleven exponent in all the remaining close profiles. -/
theorem core45_near_sixteen_eleven_lt_41075 {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    (P \ coreWith2179742219647188991 b).card ≤ 16 → n.factorization 11 < 41075 := by
  let C := coreWith2179742219647188991 b
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ C
  let m := padicValNat 2 n
  let e := n.factorization 11
  let z : ℕ := 2 ^ m
  change T.card ≤ 16 → e < 41075
  intro hCount
  by_contra! heLo
  obtain ⟨U, hU, hUCard, _, _, _, hUProd⟩ :=
    core45_near_twelve_short_at_sixteen h hS hm4 he4 hb hCore hc hcD hCount
  have hmHi : m ≤ 5318 := core45_near_sixteen_binary_le_5318 h hS hm4 he4 hb hCore hc hcD hCount
  change U ⊆ T at hU
  obtain ⟨hP, E, hCP⟩ := balance_of_n_with_core h hS hb hCore
  let D := C ∪ U
  have hDP : D ⊆ P := Finset.union_subset hCP (hU.trans Finset.sdiff_subset)
  have hAfter : P \ D = T \ U := by
    ext p
    simp only [D, T, Finset.mem_sdiff, Finset.mem_union, not_or, and_assoc]
  have hTail : (P \ D).card ≤ 4 := by
    rw [hAfter, Finset.card_sdiff_of_subset hU, hUCard]
    exact Nat.sub_le_sub_right hCount 12
  have hDisjoint : Disjoint C U := Finset.disjoint_left.mpr fun p hpC hpU =>
    (Finset.mem_sdiff.mp (hU hpU)).2 hpC
  have hDen : (∏ p ∈ D, W p).den ≤ 10 ^ 1066 := by
    have hProd := core45_prefix_reduced_den_le_of_product hb hDisjoint
      (fun p hp => (hP p (Finset.mem_sdiff.mp (hU hp)).1).1.pos) hUProd
    rw [← pow_add] at hProd
    exact hProd
  have hzPos : 0 < z := Nat.pow_pos Nat.zero_lt_two
  have hzCap : z ≤ 10 ^ 1601 := (Nat.pow_le_pow_right Nat.zero_lt_two hmHi).trans
    (by decide +kernel : (2 : ℕ) ^ 5318 ≤ 10 ^ 1601)
  have hzDvd : (W z).den ∣ z := by
    simpa only [Finset.prod_singleton] using den_weight_product_dvd (U := {z})
      (fun p hp => (Finset.mem_singleton.mp hp).symm ▸ hzPos)
  have hDenFold : (W z * ∏ p ∈ D, W p).den ≤ 10 ^ (2669 - 2) := calc
    _ ≤ (W z).den * (∏ p ∈ D, W p).den :=
      Nat.le_of_dvd (Nat.mul_pos (Rat.den_pos _) (Rat.den_pos _)) (Rat.mul_den_dvd _ _)
    _ ≤ 10 ^ 1601 * 10 ^ 1066 := Nat.mul_le_mul ((Nat.le_of_dvd hzPos hzDvd).trans hzCap) hDen
    _ = _ := by rw [← pow_add]
  have hEleven : 10 ^ (2669 * 2 ^ 4) ≤ (11 : ℕ) ^ e := calc
    _ ≤ ((10 : ℕ) ^ 26) ^ 1643 := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by decide)
    _ ≤ ((11 : ℕ) ^ 25) ^ 1643 := Nat.pow_le_pow_left (by decide +kernel) _
    _ = 11 ^ (25 * 1643) := (pow_mul (11 : ℕ) 25 1643).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) heLo
  have hBalance : W (11 ^ e) * W z * ∏ p ∈ P, W p = 2 := by
    rw [mul_comm (W (11 ^ e)) (W z)]
    simpa only [z, W, seedRatio, Nat.cast_pow, Nat.cast_ofNat] using abundance_eq_of_balance hP E
  exact no_abundance_balance_with_fixed_factor (a := 2669) (k := 4)
    (zero_lt_one.trans_le (weight_one z)) (fun p hp => (hP p hp).1.pos) hDP hTail
    (by decide) (by decide) hDenFold hEleven hBalance

#print axioms core45_near_sixteen_eleven_lt_41075

end OMA.Erdos1052Z11NearSixteenElevenBound
