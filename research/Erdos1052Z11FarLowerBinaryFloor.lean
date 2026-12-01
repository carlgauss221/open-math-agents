import Erdos1052Z11FarSmallSeedSupport
import Erdos1052Z11FiveLargeBinarySupport
import Erdos1052Z11NearExactTwelveBinarySplit
import Erdos1052Z11TwoAnchorPrimes

namespace OMA.Erdos1052Z11FarLowerBinaryFloor

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarSmallSeedSupport (core45_far_small_seed_support_le_two)
open OMA.Erdos1052Z11FiveLargeBinarySupport (core45_binary_support_at_eighteen)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052Z11NearExactTwelveBinarySplit (binary_quotient_two_factor_bounds)
open OMA.Erdos1052Z11TwoAnchorPrimes (two_anchor_primes)

set_option exponentiation.threshold 50000

/-- A bound on the small seed product gives a floor for each of two large binary seed primes. -/
theorem core45_binary_seeds_gt_of_small_seed_product {n b M L : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
    let K := S.filter (fun p => p ∣ 2 ^ m + 1 ∨ p ∣ 1 + 11 ^ e)
    T.card ≤ 18 → (∏ p ∈ K, p) ≤ M → B.card = 2 → 6 ≤ m → 0 < L →
      5 * (M * L) < 2 ^ (2 * (m / 4)) → ∀ p ∈ B, L < p := by
  intro P T S G m e B K hCount hK hB hm hL hMagnitude
  let X := (2 ^ m + 1) / 5
  let T₀ := T.filter (fun p => p ∣ X)
  let V := T₀.filter (fun p => p ≤ 10 ^ 45)
  have hPrimeT (p : ℕ) (hp : p ∈ T) : p.Prime :=
    Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _
      (Finset.mem_sdiff.mp hp).1))
  have hPrimeT₀ (p : ℕ) (hp : p ∈ T₀) : p.Prime := hPrimeT p (Finset.mem_of_mem_filter _ hp)
  have hVT₀ : V ⊆ T₀ := Finset.filter_subset _ _
  have hVK : V ⊆ K := by
    intro p hp
    obtain ⟨hpT₀, hpSmall⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpT, hpX⟩ := Finset.mem_filter.mp hpT₀
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hpT, hpSmall⟩,
      Or.inl (hpX.trans (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4)))⟩
  have hVProd : (∏ p ∈ V, p) ≤ M :=
    (Finset.prod_le_prod_of_subset_of_one_le' hVK
      (fun p hp _ => (hPrimeT p (Finset.mem_of_mem_filter _ (Finset.mem_of_mem_filter _ hp))).pos)).trans hK
  have hLarge : T₀ \ V = B := by
    ext p
    simp only [T₀, V, B, X, G, Finset.mem_sdiff, Finset.mem_filter]
    rw [← not_le]
    tauto
  have hRestCard : ((T₀ \ V) \ (∅ : Finset ℕ)).card ≤ 1 + 1 := by
    rw [Finset.sdiff_empty, hLarge, hB]
  have hXProd : (∏ p ∈ T₀, p) = X :=
    (core45_binary_support_at_eighteen h hS hm4 he4 hb hCore hCount).1
  change m % 4 = 2 at hm4
  obtain ⟨A, D, hBlocks, hALo, hDLo, _, _⟩ := binary_quotient_two_factor_bounds hm4 hm
  change X = A * D at hBlocks
  have hAB : A * D ∣ ∏ p ∈ T₀, p := by rw [hXProd, hBlocks]
  have hBlock {Z : ℕ} (hZ : (2 : ℕ) ^ (2 * (m / 4)) ≤ 5 * Z) : M * L ^ 1 < Z := by
    rw [pow_one]
    exact Nat.lt_of_mul_lt_mul_left (hMagnitude.trans_le hZ)
  obtain ⟨H, hH, hHCard, hBig⟩ := two_anchor_primes (K := 1)
    hPrimeT₀ hVT₀ hAB (by simp) hRestCard hVProd hL (hBlock hALo) (hBlock hDLo)
  have hHB : H ⊆ B := by simpa only [Finset.sdiff_empty, hLarge] using hH
  have hEq : H = B := Finset.eq_of_subset_of_card_le hHB (by rw [hB, hHCard])
  intro p hp
  exact hBig p (hEq.symm ▸ hp)

/-- The consecutive permitted binary exponents 26526 and 26530 straddle the magnitude test. -/
theorem binary_successor_floor_magnitude_cut :
    (2 : ℕ) ^ 13262 ≤ 5 * (10 ^ 68 * (2 * 11 ^ 69 * 10 ^ 3852)) ∧
      5 * (10 ^ 68 * (2 * 11 ^ 69 * 10 ^ 3852)) < (2 : ℕ) ^ 13264 := by
  decide +kernel

/-- The far two-binary branch exceeds the successor bound from exponent 26530 onward. -/
theorem core45_far_binary_seeds_gt_successor_floor_of_26530_le {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
    T.card ≤ 18 → 26530 ≤ m → B.card = 2 → ∀ p ∈ B, 2 * 11 ^ 69 * 10 ^ 3852 < p := by
  intro P T G m B hCount hm hB
  have hK := (core45_far_small_seed_support_le_two h hS hm4 he4 hb hCore hAbsent hCount).2.1
  exact core45_binary_seeds_gt_of_small_seed_product h hS hm4 he4 hb hCore hCount
    hK hB (by omega) (by decide +kernel)
    (binary_successor_floor_magnitude_cut.2.trans_le
      (Nat.pow_le_pow_right (by decide) (by omega)))

#print axioms core45_binary_seeds_gt_of_small_seed_product
#print axioms binary_successor_floor_magnitude_cut
#print axioms core45_far_binary_seeds_gt_successor_floor_of_26530_le

end OMA.Erdos1052Z11FarLowerBinaryFloor
