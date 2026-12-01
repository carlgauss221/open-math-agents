import Erdos1052Z11NearEighteenTenSmall
import Erdos1052Z11FarEighteenDenominatorModel
import Erdos1052Z11MixedDenominatorGap
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearEighteenDenominatorModel

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NearEighteenTenSmall (core45_near_eighteen_large_and_small)
open OMA.Erdos1052Z11FarEighteenDenominatorModel (core45_eighteen_denominator_model_of_small_product)
open OMA.Erdos1052Z11MixedDenominatorGap (mixed_denominator_all_bounded_of_scale)
open private W from Erdos1052Z11Without240283

set_option maxRecDepth 18000
set_option maxHeartbeats 9000000
set_option exponentiation.threshold 435000

/-- The close core and small exteriors give a rational prefix with nine
remaining denominators when there are seven large exteriors. -/
theorem core45_near_eighteen_denominator_model {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let C := coreWith2179742219647188991 b
    let T := P \ C
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let R := ∏ p ∈ C ∪ S, W p
    let D := insert (2 ^ m) (insert (11 ^ e) G)
    T.card ≤ 18 → G.card = 7 → D.card = 9 ∧ (∀ p ∈ D, 0 < p) ∧ 0 ≤ R ∧
      R.den ≤ 10 ^ 504 ∧ R * (∏ p ∈ D, W p) = 2 := by
  intro P C T S G m e R D hCount hG
  have hSProd : (∏ p ∈ S, p) ≤ 10 ^ 310 :=
    (core45_near_eighteen_large_and_small h hS hm4 he4 hb hCore hc hcD hCount).2.2.2.1
  obtain ⟨hDCard, hPos, hR, hDen, hBalance⟩ :=
    core45_eighteen_denominator_model_of_small_product h hS hm4 he4 hb hCore hG hSProd
  exact ⟨hDCard, hPos, hR, hDen.trans_eq (pow_add 10 194 310).symm, hBalance⟩

private theorem mixed_bound_le_seed_cuts :
    ((1023 : ℕ) * 10 ^ 504) ^ 256 ≤ 2 ^ 431169 ∧
      ((1023 : ℕ) * 10 ^ 504) ^ 256 ≤ 11 ^ 124636 := by
  decide +kernel

/-- The mixed denominator bound gives absolute bounds for both exponents
in the close profiles with seven large exteriors. -/
theorem core45_near_eighteen_exponents_bounded {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 18 → G.card = 7 → padicValNat 2 n ≤ 431166 ∧ n.factorization 11 ≤ 124634 := by
  intro P T G hCount hG
  let C := coreWith2179742219647188991 b
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let m := padicValNat 2 n
  let e := n.factorization 11
  let R := ∏ p ∈ C ∪ S, W p
  let D := insert (2 ^ m) (insert (11 ^ e) G)
  let L : ℕ := 1023 * 10 ^ 504
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  obtain ⟨hCard, hPos, hR, hDen, hBal⟩ :=
    core45_near_eighteen_denominator_model h hS hm4 he4 hb hCore hc hcD hCount hG
  change R.den ≤ 10 ^ 504 at hDen
  have hScale : 1022 * R.den < L :=
    (Nat.mul_le_mul_left 1022 hDen).trans_lt (by decide +kernel)
  have hCut := mixed_denominator_all_bounded_of_scale hCard hPos hR hScale hBal
  have hmMem : (2 : ℕ) ^ m ∈ D := Finset.mem_insert_self _ _
  have heMem : (11 : ℕ) ^ e ∈ D := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hmHi : m < 431169 := by
    by_contra! hLarge
    exact (hCut _ hmMem).not_ge
      (mixed_bound_le_seed_cuts.1.trans (Nat.pow_le_pow_right (by decide) hLarge))
  have heHi : e < 124636 := by
    by_contra! hLarge
    exact (hCut _ heMem).not_ge
      (mixed_bound_le_seed_cuts.2.trans (Nat.pow_le_pow_right (by decide) hLarge))
  change m ≤ 431166 ∧ e ≤ 124634
  omega

#print axioms core45_near_eighteen_denominator_model
#print axioms core45_near_eighteen_exponents_bounded

end OMA.Erdos1052Z11NearEighteenDenominatorModel
