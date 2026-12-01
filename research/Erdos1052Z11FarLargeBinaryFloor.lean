import Erdos1052Z11FarEighteenDenominatorModel
import Erdos1052Z11FiveLargeBinarySupport
import Erdos1052Z11NearExactTwelveBinarySplit
import Erdos1052Z11TwoAnchorPrimes

namespace OMA.Erdos1052Z11FarLargeBinaryFloor

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarEighteenDenominatorModel (core45_far_eleven_small_product)
open OMA.Erdos1052Z11FiveLargeBinarySupport (core45_binary_support_at_eighteen)
open OMA.Erdos1052Z11NearExactTwelveBinarySplit (binary_quotient_two_factor_bounds)
open OMA.Erdos1052Z11TwoAnchorPrimes (two_anchor_primes)

set_option exponentiation.threshold 50000

/-- At a high binary exponent, two large binary seed primes must each exceed
`10^4000`, since the two Sophie factors each require one of them. -/
theorem core45_far_binary_seeds_gt_4000 {n b : ℕ}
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
    T.card ≤ 18 → 48494 ≤ m → B.card = 2 → ∀ p ∈ B, 10 ^ 4000 < p := by
  intro P T G m B hCount hm hB
  let X := (2 ^ m + 1) / 5
  let T₀ := T.filter (fun p => p ∣ X)
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let V := T₀.filter (fun p => p ≤ 10 ^ 45)
  have hPrimeT (p : ℕ) (hp : p ∈ T) : p.Prime :=
    Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _
      (Finset.mem_sdiff.mp hp).1))
  have hPrimeT₀ (p : ℕ) (hp : p ∈ T₀) : p.Prime := hPrimeT p (Finset.mem_of_mem_filter _ hp)
  have hVT₀ : V ⊆ T₀ := Finset.filter_subset _ _
  have hVS : V ⊆ S := by
    intro p hp
    obtain ⟨hpT₀, hpSmall⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_of_mem_filter _ hpT₀, hpSmall⟩
  have hSProd : (∏ p ∈ S, p) ≤ 10 ^ 284 :=
    core45_far_eleven_small_product h hS hm4 he4 hb hCore hAbsent hCount
  have hVProd : (∏ p ∈ V, p) ≤ 10 ^ 284 :=
    (Finset.prod_le_prod_of_subset_of_one_le' hVS
      (fun p hp _ => (hPrimeT p (Finset.mem_of_mem_filter _ hp)).pos)).trans hSProd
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
  obtain ⟨A, D, hBlocks, hALo, hDLo, _, _⟩ := binary_quotient_two_factor_bounds hm4 (by omega)
  change X = A * D at hBlocks
  have hAB : A * D ∣ ∏ p ∈ T₀, p := by rw [hXProd, hBlocks]
  have hBlock {Z : ℕ} (hZ : (2 : ℕ) ^ (2 * (m / 4)) ≤ 5 * Z) :
      (10 : ℕ) ^ 284 * (10 ^ 4000) ^ 1 < Z := by
    apply Nat.lt_of_mul_lt_mul_left (a := 5)
    exact ((by decide +kernel : 5 * ((10 : ℕ) ^ 284 * (10 ^ 4000) ^ 1) < 2 ^ 24246).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega))).trans_le hZ
  obtain ⟨H, hH, hHCard, hBig⟩ := two_anchor_primes (K := 1)
    hPrimeT₀ hVT₀ hAB (by simp) hRestCard hVProd (by decide +kernel)
    (hBlock hALo) (hBlock hDLo)
  have hHB : H ⊆ B := by simpa only [Finset.sdiff_empty, hLarge] using hH
  have hEq : H = B := Finset.eq_of_subset_of_card_le hHB (by rw [hB, hHCard])
  intro p hp
  exact hBig p (hEq.symm ▸ hp)

#print axioms core45_far_binary_seeds_gt_4000

end OMA.Erdos1052Z11FarLargeBinaryFloor
