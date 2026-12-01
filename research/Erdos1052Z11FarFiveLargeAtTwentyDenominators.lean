import Erdos1052Z11FiveLargeAtTwentyExponentBounds
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarFiveLargeAtTwentyDenominators

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarSmallExteriorProduct (core45_far_nine_small_prefix)
open OMA.Erdos1052Z11FarEighteenDenominatorModel (core45_denominator_model_of_small_product)
open OMA.Erdos1052Z11FiveLargeAtTwentyExponentBounds
  (core45_five_large_at_twenty_mixed_denominators_lt)
open private W from Erdos1052Z11Without240283

set_option maxRecDepth 18000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 150000

/-- With five large far exteriors, the nine-prime prefix leaves at most
six further small exteriors. -/
theorem core45_far_five_large_at_twenty_small_product {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 20 → G.card = 5 → S.card ≤ 15 ∧ (∏ p ∈ S, p) ≤ 10 ^ 490 := by
  intro P T S G hCount hG
  have hPartition : S.card + G.card = T.card := by
    simpa only [S, G, not_le] using
      Finset.card_filter_add_card_filter_not (s := T) (fun p => p ≤ (10 : ℕ) ^ 45)
  have hSCard : S.card ≤ 15 := by omega
  obtain ⟨U, hUS, hUCard, hUProd⟩ :=
    core45_far_nine_small_prefix h hS hm4 he4 hb hCore hAbsent
  change U ⊆ S at hUS
  have hRestCard : (S \ U).card ≤ 6 := by
    rw [Finset.card_sdiff_of_subset hUS, hUCard]
    omega
  have hRestProd : (∏ p ∈ S \ U, p) ≤ 10 ^ 270 := calc
    _ ≤ ∏ _p ∈ S \ U, (10 : ℕ) ^ 45 :=
      Finset.prod_le_prod' (fun p hp => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2)
    _ = ((10 : ℕ) ^ 45) ^ (S \ U).card := Finset.prod_const _
    _ ≤ ((10 : ℕ) ^ 45) ^ 6 := Nat.pow_le_pow_right (by decide) hRestCard
    _ = 10 ^ 270 := by rw [← pow_mul]
  refine ⟨hSCard, ?_⟩
  rw [← Finset.prod_sdiff hUS]
  calc
    _ ≤ (10 : ℕ) ^ 270 * 10 ^ 220 := Nat.mul_le_mul hRestProd hUProd
    _ = 10 ^ 490 := (pow_add (10 : ℕ) 270 220).symm

def farFiveLargeDenominatorScale : ℕ := 1023 * 10 ^ 684

theorem far_five_large_denominator_scale_gt {R : ℚ} (hR : R.den ≤ 10 ^ 684) :
    1022 * R.den < farFiveLargeDenominatorScale :=
  (Nat.mul_le_mul_left 1022 hR).trans_lt (by decide +kernel)

/-- The five large exteriors and the two seed powers give seven
denominators after absorbing the core and the small exterior weights. -/
theorem core45_far_five_large_at_twenty_denominators {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let C := coreWith2179742219647188991 b
    let T := P \ C
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let R := ∏ p ∈ C ∪ S, W p
    let D := insert (2 ^ padicValNat 2 n) (insert (11 ^ n.factorization 11) G)
    T.card ≤ 20 → G.card = 5 → D.card = 7 ∧ (∀ p ∈ D, 0 < p) ∧ 0 ≤ R ∧
      R.den ≤ 10 ^ 684 ∧ R * (∏ p ∈ D, W p) = 2 := by
  intro P C T S G R D hCount hG
  have hProd : (∏ p ∈ S, p) ≤ (10 : ℕ) ^ 490 :=
    (core45_far_five_large_at_twenty_small_product h hS hm4 he4 hb hCore hAbsent hCount hG).2
  obtain ⟨hDCard, hPos, hR, hDen, hBalance⟩ :=
    core45_denominator_model_of_small_product h hS hm4 he4 hb hCore hProd
  change D.card = G.card + 2 at hDCard
  exact ⟨by omega, hPos, hR, hDen.trans_eq (pow_add 10 194 490).symm, hBalance⟩

private theorem mixed_cut_le_seed_cuts :
    farFiveLargeDenominatorScale ^ 64 ≤ (2 : ℕ) ^ 146061 ∧
      farFiveLargeDenominatorScale ^ 64 ≤ (11 : ℕ) ^ 42221 := by
  decide +kernel

/-- The full seven-denominator bound gives effective upper bounds for both seed exponents. -/
theorem core45_far_five_large_at_twenty_mixed_exponent_bounds {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 20 → G.card = 5 → padicValNat 2 n ≤ 146058 ∧ n.factorization 11 ≤ 42218 := by
  intro P T G hCount hG
  let m := padicValNat 2 n
  let e := n.factorization 11
  let D := insert (2 ^ m) (insert (11 ^ e) G)
  have hProd :=
    (core45_far_five_large_at_twenty_small_product h hS hm4 he4 hb hCore hAbsent hCount hG).2
  have hCut (p : ℕ) (hp : p ∈ D) : p < farFiveLargeDenominatorScale ^ 64 :=
    core45_five_large_at_twenty_mixed_denominators_lt
      (M := 10 ^ 490) (scale := farFiveLargeDenominatorScale)
      h hS hm4 he4 hb hCore hG hProd (by decide +kernel) p hp
  have hmMem : (2 : ℕ) ^ m ∈ D := Finset.mem_insert_self _ _
  have heMem : (11 : ℕ) ^ e ∈ D := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hmHi : m < 146061 := by
    by_contra! hTooLarge
    exact (hCut _ hmMem).not_ge (mixed_cut_le_seed_cuts.1.trans
      (Nat.pow_le_pow_right Nat.zero_lt_two hTooLarge))
  have heHi : e < 42221 := by
    by_contra! hTooLarge
    exact (hCut _ heMem).not_ge (mixed_cut_le_seed_cuts.2.trans
      (Nat.pow_le_pow_right (by decide) hTooLarge))
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  change m ≤ 146058 ∧ e ≤ 42218
  exact ⟨by omega, by omega⟩

#print axioms core45_far_five_large_at_twenty_small_product
#print axioms core45_far_five_large_at_twenty_denominators
#print axioms core45_far_five_large_at_twenty_mixed_exponent_bounds

end OMA.Erdos1052Z11FarFiveLargeAtTwentyDenominators
