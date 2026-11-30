import Erdos1052Z11FiveLargeBinaryValuationBound
import Erdos1052Z11FiveLargeBinarySupport
import Erdos1052Z11FixedFactorTailIteration
import Erdos1052Z11Core45ElevenExponentCases
import Erdos1052Z11Core45ReducedDenominator
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FiveLargeElevenValuationBound

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052Z11Core45ReducedDenominator (core45_prefix_reduced_den_le_of_product)
open OMA.Erdos1052Z11Core45ElevenExponentCases
  (core45_thirteen_not_dvd fourteen_exterior_and_eleven_cases)
open OMA.Erdos1052Z11Core45FiveLargeAtEighteen (core45_five_large_at_eighteen)
open OMA.Erdos1052Z11ExteriorSeedBounds (abundance_eq_of_balance seedRatio)
open OMA.Erdos1052Z11FixedFactorTailIteration (no_abundance_balance_with_fixed_factor)
open OMA.Erdos1052Z11NearSmallExteriorProduct (core45_near_small_exterior_product_le_of_five_large)
open OMA.Erdos1052Z11FiveLargeBinarySupport (core45_binary_support_at_eighteen)
open OMA.Erdos1052Z11FiveLargeBinaryValuationBound
  (core45_m_lt_19502_of_five_large core45_near_m_lt_16126_of_five_large)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul)
open private W weight_one from Erdos1052Z11Without240283
open private den_nat_ratio_dvd from Erdos1052Z11Core45ReducedDenominator
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private small_product_of_five_large from Erdos1052Z11FiveLargeBinaryValuationBound

set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 60000

/-- Folding all prime factors of the normalized binary seed cancels its
entire odd denominator, leaving a denominator dividing the binary power. -/
private theorem binary_weight_fold_den_dvd {m : ℕ} {Q : Finset ℕ}
    (hm4 : m % 4 = 2) (hQ : ∀ p ∈ Q, 0 < p)
    (hProd : (∏ p ∈ Q, p) = (2 ^ m + 1) / 5) :
    (W (2 ^ m) * ∏ p ∈ Q, W p).den ∣ 2 ^ m := by
  have hWeight {p : ℕ} (hp : 0 < p) : W p = ((p + 1 : ℕ) : ℚ) / (p : ℚ) := by
    have hpRat : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
    rw [W, Nat.cast_add, Nat.cast_one, add_div, div_self hpRat]
  have hWeights : (∏ p ∈ Q, W p) = (Nat.cast (∏ p ∈ Q, (p + 1)) : ℚ) / (Nat.cast (∏ p ∈ Q, p) : ℚ) := by
    rw [Finset.prod_congr rfl (fun p hp => hWeight (hQ p hp)), Finset.prod_div_distrib,
      ← Nat.cast_prod (fun p => p + 1) Q, ← Nat.cast_prod (fun p => p) Q]
  have hNat : 2 ^ m + 1 = 5 * ∏ p ∈ Q, p := by
    rw [hProd, Nat.mul_div_cancel' (five_dvd_binary_seed hm4)]
  have hRat : ((2 ^ m + 1 : ℕ) : ℚ) = 5 * (Nat.cast (∏ p ∈ Q, p) : ℚ) := by exact_mod_cast hNat
  have hQnz : (Nat.cast (∏ p ∈ Q, p) : ℚ) ≠ 0 := by exact_mod_cast (Finset.prod_pos hQ).ne'
  have hPowNz : ((2 ^ m : ℕ) : ℚ) ≠ 0 := by positivity
  have hFold :
      W (2 ^ m) * ∏ p ∈ Q, W p = (Nat.cast (5 * (∏ p ∈ Q, (p + 1))) : ℚ) / ((2 ^ m : ℕ) : ℚ) := by
    rw [hWeight (by positivity : 0 < (2 : ℕ) ^ m), hWeights, hRat, Nat.cast_mul, Nat.cast_ofNat]
    field_simp
  rw [hFold]
  exact den_nat_ratio_dvd _ _

private theorem binary_folded_prefix_data_for_tail {n b M k : ℕ} {Q : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let C := coreWith2179742219647188991 b
    let T := P \ C
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let D := (C ∪ (S \ Q)) ∪ Q
    let A := (2 : ℕ) ^ padicValNat 2 n
    Q ⊆ T → (∏ p ∈ Q, p) = (2 ^ padicValNat 2 n + 1) / 5 →
      2 ≤ (Q.filter (fun p => 10 ^ 45 < p)).card → G.card ≤ k + 2 →
      (∏ p ∈ S, p) ≤ M → (∀ p ∈ P, 0 < p) ∧ D ⊆ P ∧ (P \ D).card ≤ k ∧
        (W A * ∏ p ∈ D, W p).den ≤ A * (10 ^ 194 * M) ∧
        W (11 ^ n.factorization 11) * W A * ∏ p ∈ P, W p = 2 := by
  dsimp only
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let C := coreWith2179742219647188991 b
  let T := P \ C
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let G := T.filter (fun p => 10 ^ 45 < p)
  let U := S \ Q
  let D := (C ∪ U) ∪ Q
  let A := (2 : ℕ) ^ padicValNat 2 n
  let GQ := Q.filter (fun p => 10 ^ 45 < p)
  change Q ⊆ T → (∏ p ∈ Q, p) = (A + 1) / 5 → 2 ≤ GQ.card →
    G.card ≤ k + 2 → (∏ p ∈ S, p) ≤ M → (∀ p ∈ P, 0 < p) ∧ D ⊆ P ∧ (P \ D).card ≤ k ∧
        (W A * ∏ p ∈ D, W p).den ≤ A * (10 ^ 194 * M) ∧
        W (11 ^ n.factorization 11) * W A * ∏ p ∈ P, W p = 2
  intro hQT hQProd hGQ hG hSProd
  obtain ⟨hP, E, hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  have hpPos (p : ℕ) (hp : p ∈ P) : 0 < p := (hP p hp).1.pos
  have hST : S ⊆ T := Finset.filter_subset _ _
  have hUS : U ⊆ S := Finset.sdiff_subset
  have hUT := hUS.trans hST
  have hTP : T ⊆ P := Finset.sdiff_subset
  have hCU : Disjoint C U :=
    Finset.disjoint_left.mpr fun p hpC hpU => (Finset.mem_sdiff.mp (hUT hpU)).2 hpC
  have hCUQ : Disjoint (C ∪ U) Q := by
    refine Finset.disjoint_left.mpr fun p hpCU hpQ => ?_
    rcases Finset.mem_union.mp hpCU with hpC | hpU
    · exact (Finset.mem_sdiff.mp (hQT hpQ)).2 hpC
    · exact (Finset.mem_sdiff.mp hpU).2 hpQ
  have hDP : D ⊆ P := Finset.union_subset
    (Finset.union_subset hCoreP (hUT.trans hTP)) (hQT.trans hTP)
  have hGQG : GQ ⊆ G := Finset.filter_subset_filter _ hQT
  have hTail : (P \ D).card ≤ k := by
    have hSub : P \ D ⊆ G \ GQ := by
      intro p hp
      obtain ⟨hpP, hpD⟩ := Finset.mem_sdiff.mp hp
      have hpC : p ∉ C := fun hpC =>
        hpD (Finset.mem_union_left _ (Finset.mem_union_left _ hpC))
      have hpQ : p ∉ Q := fun hpQ => hpD (Finset.mem_union_right _ hpQ)
      have hpU : p ∉ U := fun hpU =>
        hpD (Finset.mem_union_left _ (Finset.mem_union_right _ hpU))
      have hpT : p ∈ T := Finset.mem_sdiff.mpr ⟨hpP, hpC⟩
      have hpS : p ∉ S := fun hpS => hpU (Finset.mem_sdiff.mpr ⟨hpS, hpQ⟩)
      have hpG : p ∈ G := Finset.mem_filter.mpr
        ⟨hpT, lt_of_not_ge fun hpLe => hpS (Finset.mem_filter.mpr ⟨hpT, hpLe⟩)⟩
      exact Finset.mem_sdiff.mpr ⟨hpG, fun hpGQ => hpQ (Finset.mem_of_mem_filter _ hpGQ)⟩
    have hSplit := Finset.card_sdiff_add_card_eq_card hGQG
    exact (Finset.card_le_card hSub).trans (by omega)
  have hUProd : (∏ p ∈ U, p) ≤ M := by
    apply le_trans _ hSProd
    exact Finset.prod_le_prod_of_subset_of_one_le hUS
      (fun _ _ => Nat.zero_le _) (fun p hp _ => hpPos p (hTP (hST hp)))
  have hCoreDen := core45_prefix_reduced_den_le_of_product hb hCU
    (fun p hp => hpPos p (hTP (hUT hp))) hUProd
  have hFoldDen : (W A * ∏ p ∈ Q, W p).den ≤ A := Nat.le_of_dvd (by positivity)
    (binary_weight_fold_den_dvd hm4 (fun p hp => hpPos p (hTP (hQT hp))) hQProd)
  have hDenD : (W A * ∏ p ∈ D, W p).den ≤ A * (10 ^ 194 * M) := calc
    _ = ((W A * ∏ p ∈ Q, W p) * ∏ p ∈ C ∪ U, W p).den := by
      change (W A * ∏ p ∈ (C ∪ U) ∪ Q, W p).den = _
      rw [Finset.prod_union hCUQ]
      congr 1
      ac_rfl
    _ ≤ (W A * ∏ p ∈ Q, W p).den * (∏ p ∈ C ∪ U, W p).den :=
      Nat.le_of_dvd (Nat.mul_pos (Rat.den_pos _) (Rat.den_pos _)) (Rat.mul_den_dvd _ _)
    _ ≤ A * (10 ^ 194 * M) := Nat.mul_le_mul hFoldDen hCoreDen
  have hBalance : W (11 ^ n.factorization 11) * W A * ∏ p ∈ P, W p = 2 := by
    rw [mul_comm (W (11 ^ n.factorization 11)) (W A)]
    simpa only [A, W, seedRatio, Nat.cast_pow, Nat.cast_ofNat] using abundance_eq_of_balance hP E
  exact ⟨hpPos, hDP, hTail, hDenD, hBalance⟩

private theorem binary_folded_prefix_data {n b M : ℕ} {Q : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let C := coreWith2179742219647188991 b
    let T := P \ C
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let D := (C ∪ (S \ Q)) ∪ Q
    let A := (2 : ℕ) ^ padicValNat 2 n
    Q ⊆ T → (∏ p ∈ Q, p) = (2 ^ padicValNat 2 n + 1) / 5 →
      2 ≤ (Q.filter (fun p => 10 ^ 45 < p)).card → G.card ≤ 5 →
      (∏ p ∈ S, p) ≤ M → (∀ p ∈ P, 0 < p) ∧ D ⊆ P ∧ (P \ D).card ≤ 3 ∧
        (W A * ∏ p ∈ D, W p).den ≤ A * (10 ^ 194 * M) ∧
        W (11 ^ n.factorization 11) * W A * ∏ p ∈ P, W p = 2 :=
  binary_folded_prefix_data_for_tail (k := 3) h hS hm4 hb hCore

private theorem no_balance_after_binary_fold {n b M a : ℕ} {Q : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (ha : 2 ≤ a)
    (hDen : 2 ^ padicValNat 2 n * (10 ^ 194 * M) ≤ 10 ^ (a - 2))
    (he : 10 ^ (a * 2 ^ 3) ≤ 11 ^ n.factorization 11) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    Q ⊆ T → (∏ p ∈ Q, p) = (2 ^ padicValNat 2 n + 1) / 5 →
      2 ≤ (Q.filter (fun p => 10 ^ 45 < p)).card → G.card ≤ 5 →
      (∏ p ∈ S, p) ≤ M → False := by
  dsimp only
  intro hQT hQProd hGQ hG hSProd
  obtain ⟨hpPos, hDP, hTail, hDenD, hBalance⟩ :=
    binary_folded_prefix_data h hS hm4 hb hCore hQT hQProd hGQ hG hSProd
  exact no_abundance_balance_with_fixed_factor
    (zero_lt_one.trans_le (weight_one (2 ^ padicValNat 2 n))) hpPos hDP hTail
    (by decide) ha (hDenD.trans hDen) he hBalance

/-- Folding the binary support leaves at most three primes outside the prefix. -/
theorem core45_eleven_lt_51101_of_five_large {n b : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (heLarge : 838 ≤ n.factorization 11) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 18 → (T.filter fun p => 10 ^ 45 < p).card ≤ 5 → n.factorization 11 < 51101 := by
  dsimp only
  intro hCount hG
  by_contra! he
  have hm := core45_m_lt_19502_of_five_large h hS hm4 he4 hb hCore heLarge hCount hG
  have hLarge := core45_five_large_at_eighteen h hS hm4 he4 hb hCore hCount
  obtain ⟨hProd, hSupport⟩ := core45_binary_support_at_eighteen h hS hm4 he4 hb hCore hCount
  have hDen : 2 ^ padicValNat 2 n * (10 ^ 194 * 10 ^ 585) ≤ 10 ^ (6652 - 2) := calc
    _ ≤ 2 ^ 19501 * (10 ^ 194 * 10 ^ 585) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
    _ ≤ _ := by decide +kernel
  have hPower : 10 ^ (6652 * 2 ^ 3) ≤ 11 ^ n.factorization 11 :=
    (by decide +kernel : 10 ^ (6652 * 2 ^ 3) ≤ (11 : ℕ) ^ 51101).trans
      (Nat.pow_le_pow_right (by decide) he)
  exact no_balance_after_binary_fold h hS hm4 hb hCore (by decide) hDen hPower
    (Finset.filter_subset _ _) hProd hSupport hG (small_product_of_five_large hCount hLarge)

/-- The smaller product in the close profile improves the eleven-exponent bound. -/
theorem core45_near_eleven_lt_42321_of_five_large {n b c : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) (heLarge : 838 ≤ n.factorization 11) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 18 → (T.filter fun p => 10 ^ 45 < p).card ≤ 5 → n.factorization 11 < 42321 := by
  dsimp only
  intro hCount hG
  by_contra! he
  have hm := core45_near_m_lt_16126_of_five_large h hS hm4 he4 hb hCore hc hcD heLarge hCount hG
  have hLarge := core45_five_large_at_eighteen h hS hm4 he4 hb hCore hCount
  obtain ⟨hProd, hSupport⟩ := core45_binary_support_at_eighteen h hS hm4 he4 hb hCore hCount
  have hDen : 2 ^ padicValNat 2 n * (10 ^ 194 * 10 ^ 458) ≤ 10 ^ (5509 - 2) := calc
    _ ≤ 2 ^ 16125 * (10 ^ 194 * 10 ^ 458) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
    _ ≤ _ := by decide +kernel
  have hPower : 10 ^ (5509 * 2 ^ 3) ≤ 11 ^ n.factorization 11 :=
    (by decide +kernel : 10 ^ (5509 * 2 ^ 3) ≤ (11 : ℕ) ^ 42321).trans
      (Nat.pow_le_pow_right (by decide) he)
  exact no_balance_after_binary_fold h hS hm4 hb hCore (by decide) hDen hPower
    (Finset.filter_subset _ _) hProd hSupport hG
    (core45_near_small_exterior_product_le_of_five_large h hS hm4 he4 hb hCore hc hcD hCount hLarge)

/-- With five large exteriors, the eleven half-index is prime in every exponent case. -/
theorem core45_eleven_half_prime_of_five_large {n b : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 18 → (T.filter fun p => 10 ^ 45 < p).card ≤ 5 → (n.factorization 11 / 2).Prime := by
  dsimp only
  intro hCount hG
  rcases (fourteen_exterior_and_eleven_cases h hS hm4 he4 hb hCore).2.2 with hLow | hLow | hHigh
  · rw [hLow]
    decide
  · rw [hLow]
    decide
  · have hBound := core45_eleven_lt_51101_of_five_large h hS hm4 he4 hb hCore hHigh hCount hG
    exact (Erdos1052ElevenExponentExclusions.eleven_half_prime_or_large_exponent
      ⟨prod_eq_two_mul h, h.2⟩ hS he4 hm4 (by omega)
      (core45_thirteen_not_dvd h hS hm4 he4 hb hCore)).resolve_right (by omega)

#print axioms binary_folded_prefix_data_for_tail
#print axioms binary_folded_prefix_data
#print axioms core45_eleven_lt_51101_of_five_large
#print axioms core45_near_eleven_lt_42321_of_five_large
#print axioms core45_eleven_half_prime_of_five_large

end OMA.Erdos1052Z11FiveLargeElevenValuationBound
