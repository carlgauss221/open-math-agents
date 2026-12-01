import Erdos1052Z11SophieCofactorWeightObstruction
import Erdos1052Z11Core45SixLargeShortElevenBinaryCases
import Erdos1052Z11SmallPrimesOfCompositeSeedBlocks
import Erdos1052Z11FourSophieBinaryBlocks
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11Core45SophieCofactorLinkCutoff

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991
  (coreWith2179742219647188991 floor_and_cases_of_balance)
open OMA.Erdos1052Z11Core45SixLargeShortElevenCases (core45_six_large_short_eleven_cases)
open OMA.Erdos1052Z11Core45SixLargeShortElevenBinaryCases
  (shortElevenBinaryPairs core45_six_large_short_eleven_binary_cases)
open OMA.Erdos1052Z11SophieCofactorWeightObstruction (sophie_cofactor_successor_impossible)
open OMA.Erdos1052Z11NestedSophieDivisibility (sophieMinus sophiePlus)
open OMA.Erdos1052Z11Core45SixLargeSmallBinaryProduct (core45_six_large_at_twenty_small_binary_product)
open OMA.Erdos1052Z11SmallPrimesOfCompositeSeedBlocks
  (binary_blocks_have_one_large_each small_prime_of_composite_with_one_large)
open OMA.Erdos1052Z11FiveLargeBinarySupport (prime_divisor_filter_product_eq)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052Z11Core45BinaryAtTwenty (core45_binary_half_ge_2657)
open private plusBlock minusBlock row_checks not_prime_of_block_check from Erdos1052Z11EarlyBinarySophieComposites
open private sophie_product from Erdos1052Z11FourSophieBinaryBlocks
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 16000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2400

private theorem raw_multiples {s : ℕ} (hs : Odd s) :
    (∃ f : ℕ, 0 < f ∧ sophiePlus s = f * plusBlock s) ∧
      (∃ f : ℕ, 0 < f ∧ sophieMinus s = f * minusBlock s) := by
  have hFive := five_dvd_binary_seed
    (show (2 * s) % 4 = 2 from by have := Nat.odd_iff.mp hs; omega)
  by_cases hPlus : 5 ∣ sophiePlus s
  · exact ⟨⟨5, by decide, by rw [plusBlock, if_pos hPlus, Nat.mul_div_cancel' hPlus]⟩,
      ⟨1, by decide, by simp [minusBlock, hPlus]⟩⟩
  · have hProd := sophie_product hs
    change (2 : ℕ) ^ (2 * s) + 1 = sophieMinus s * sophiePlus s at hProd
    have hDvd : 5 ∣ sophieMinus s * sophiePlus s := hProd ▸ hFive
    have hMinus := ((by decide : Nat.Prime 5).dvd_mul.mp hDvd).resolve_right hPlus
    exact ⟨⟨1, by decide, by simp [plusBlock, hPlus]⟩,
      ⟨5, by decide, by rw [minusBlock, if_neg hPlus, Nat.mul_div_cancel' hMinus]⟩⟩

/-- Two early composite binary blocks with one large factor each bound
the binary weight at every large prime they supply. -/
theorem core45_binary_link_weight_le_of_two_large_early_blocks {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
    T.card ≤ 20 → G.card = 6 → B.card = 2 →
    m / 2 ∈ ({2557,2591,2657,2659,2897,2971,3011,3041,3083,3217,3251} : Finset ℕ) →
    m / 2 ≠ 3041 →
      ∀ y ∈ B, ∀ r ∈ G, r ∣ y + 1 → padicValNat 2 (r + 1) ≤ m / 4 - 15 := by
  intro P T G m B hCount hG hB hsCatalog hsNe y hy r hr hrDvd
  let e := n.factorization 11
  let s := m / 2
  let k := m / 4
  let A := plusBlock s
  let C := minusBlock s
  let X := (2 ^ m + 1) / 5
  let Q := T.filter (fun p => p ∣ X)
  let M := (2 : ℕ) ^ (k - 14)
  change m % 4 = 2 at hm4
  have hsRel : m = 2 * s ∧ s = 2 * k + 1 := by dsimp only [s, k]; omega
  have hsOdd : Odd s := Nat.odd_iff.mpr (by omega)
  have hsLo : 2657 ≤ s := core45_binary_half_ge_2657 h hS hm4 he4 hb hCore
  have hkLo : 1328 ≤ k := by omega
  obtain ⟨hAC, hA, hC⟩ := row_checks hsCatalog hsNe
  change A * C = (2 ^ (2 * s) + 1) / 5 at hAC
  rw [← hsRel.1] at hAC
  change A * C = X at hAC
  obtain ⟨hP, hBalance, hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  have hPrimeT (p : ℕ) (hp : p ∈ T) : p.Prime := (hP p (Finset.mem_sdiff.mp hp).1).1
  have hPrimeQ (p : ℕ) (hp : p ∈ Q) : p.Prime := hPrimeT p (Finset.mem_of_mem_filter _ hp)
  have hInP (p : ℕ) (hp : p ∈ G) : p ∈ P :=
    Finset.sdiff_subset (Finset.mem_of_mem_filter _ hp)
  obtain ⟨hyPrime, hyTwo⟩ := hP y (hInP y (Finset.mem_of_mem_filter _ hy))
  obtain ⟨hrPrime, hrTwo⟩ := hP r (hInP r hr)
  have hyThree : 3 ≤ y := by have := hyPrime.two_le; omega
  have hXT : X ∣ ∏ p ∈ T, p :=
    (dvd_mul_right X ((1 + 11 ^ e) / 122)).trans (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).1
  have hQProd : (∏ p ∈ Q, p) = X := prime_divisor_filter_product_eq hPrimeT hXT
  have hACQ : A * C ∣ ∏ p ∈ Q, p := by
    rw [hQProd, ← hAC]
  have hTwoQ : ((Q.filter (fun p => 10 ^ 45 < p)).filter (fun p => p ∣ A * C)).card = 2 := by
    have hEq : (Q.filter (fun p => 10 ^ 45 < p)).filter (fun p => p ∣ A * C) = B := by
      ext p
      rw [hAC]
      simp only [Q, B, G, X, Finset.mem_filter]
      tauto
    rw [hEq, hB]
  have hSmall : (∏ p ∈ Q.filter (fun p => p ≤ 10 ^ 45), p) ≤ 10 ^ 361 := by
    have hProd := (core45_six_large_at_twenty_small_binary_product h hS hm4 he4 hb hCore hCount hG).1
    change (∏ p ∈ (T.filter (fun p => p ≤ 10 ^ 45)).filter (fun p => p ∣ X), p) ≤ 10 ^ 360 at hProd
    rw [Finset.filter_comm] at hProd
    exact hProd.trans (Nat.pow_le_pow_right (by decide) (by decide))
  obtain ⟨hACard, hCCard⟩ := binary_blocks_have_one_large_each hPrimeQ hACQ hSmall hA.1 hC.1 hTwoQ
  have hSmallCofactor {Z R f : ℕ} (hLarge : 10 ^ 361 < Z) (hNotPrime : ¬ Z.Prime)
      (hZ : Z ∣ A * C) (hZCard : ((Q.filter fun p => 10 ^ 45 < p).filter fun p => p ∣ Z).card = 1)
      (hyZ : y ∣ Z) (hRaw : R = f * Z) (hf : 0 < f) :
      ∃ d : ℕ, 2 ^ 64 ≤ d ∧ d * y = R := by
    have hZOne : 1 < Z := (by decide +kernel : (1 : ℕ) ≤ 10 ^ 361).trans_lt hLarge
    obtain ⟨v, hv, hvZ⟩ := small_prime_of_composite_with_one_large
      hPrimeQ hZOne hNotPrime (hZ.trans hACQ) hZCard
    obtain ⟨hvQ, hvSmall⟩ := Finset.mem_filter.mp hv
    have hvT : v ∈ T := Finset.mem_of_mem_filter _ hvQ
    have hvPrime := hPrimeT v hvT
    have hyLarge : 10 ^ 45 < y := (Finset.mem_filter.mp (Finset.mem_of_mem_filter _ hy)).2
    have hvNe : v ≠ y := by omega
    have hvFloor : (2 : ℕ) ^ 64 ≤ v :=
      (by decide : (2 : ℕ) ^ 64 ≤ 25364273089539473407).trans
        (floor_and_cases_of_balance hP hBalance hm4 he4 hb hCoreP v
          (Finset.mem_sdiff.mp hvT).1 (Finset.mem_sdiff.mp hvT).2).1
    have hDvd : v * y ∣ R := by
      rw [hRaw]
      exact (((Nat.coprime_primes hvPrime hyPrime).mpr hvNe).mul_dvd_of_dvd_of_dvd hvZ hyZ).trans
        (dvd_mul_left Z f)
    obtain ⟨j, hj⟩ := hDvd
    have hRPos : 0 < R := hRaw ▸ Nat.mul_pos hf (by omega)
    have hjPos : 0 < j := by
      by_contra! h
      rw [show j = 0 by omega, mul_zero] at hj
      omega
    exact ⟨v * j, hvFloor.trans (Nat.le_mul_of_pos_right _ hjPos), by rw [hj]; ac_rfl⟩
  have hyAC : y ∣ A * C := hAC.symm ▸ (Finset.mem_filter.mp hy).2
  obtain ⟨⟨f, hf, hRawA⟩, ⟨g, hg, hRawC⟩⟩ := raw_multiples hsOdd
  have hM4 : 4 ≤ M := Nat.pow_le_pow_right (by decide : (0 : ℕ) < 2) (by omega : 2 ≤ k - 14)
  have hMRoot : 16384 * M = (2 : ℕ) ^ k := by
    change (2 : ℕ) ^ 14 * 2 ^ (k - 14) = 2 ^ k
    rw [← pow_add, show 14 + (k - 14) = k by omega]
  have hCenter : (2 : ℕ) ^ s = 2 * (16384 * M) ^ 2 := by
    rw [hMRoot, ← pow_mul, hsRel.2, pow_succ, Nat.mul_comm k 2]
    exact Nat.mul_comm _ _
  have hRadius : (2 : ℕ) ^ ((s + 1) / 2) = 2 * (16384 * M) := by
    rw [hMRoot, show (s + 1) / 2 = k + 1 by omega, pow_succ, Nat.mul_comm]
  by_contra! hLarge
  change k - 15 < padicValNat 2 (r + 1) at hLarge
  have hPow : M ∣ r + 1 :=
    (pow_dvd_pow 2 (show k - 14 ≤ padicValNat 2 (r + 1) by omega)).trans pow_padicValNat_dvd
  have hyOdd := hyPrime.odd_of_ne_two hyTwo
  have hrOdd := hrPrime.odd_of_ne_two hrTwo
  rcases hyPrime.dvd_mul.mp hyAC with hyA | hyC
  · obtain ⟨d, hd, hdEq⟩ := hSmallCofactor hA.1 (not_prime_of_block_check hA)
      (dvd_mul_right A C) hACard hyA hRawA hf
    apply sophie_cofactor_successor_impossible hM4 hd hyThree hyOdd hrOdd hdEq _ hrDvd hPow
    left
    rw [sophiePlus, hCenter, hRadius]
    omega
  · obtain ⟨d, hd, hdEq⟩ := hSmallCofactor hC.1 (not_prime_of_block_check hC)
      (dvd_mul_left C A) hCCard hyC hRawC hg
    apply sophie_cofactor_successor_impossible hM4 hd hyThree hyOdd hrOdd hdEq _ hrDvd hPow
    right
    rw [sophieMinus, hCenter, hRadius]
    have hQ : 1 ≤ 16384 * M := by omega
    have hQSquare := Nat.mul_le_mul_right (16384 * M) hQ
    rw [one_mul, ← pow_two] at hQSquare
    omega

/-- At the short-eleven indices with two composite binary blocks, the
cofactor in each block tightens every large binary successor weight. -/
theorem core45_short_eleven_binary_link_weight_le {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
    T.card ≤ 20 → G.card = 6 → e < 1138 → m / 2 ≠ 3041 →
      ∀ y ∈ B, ∀ r ∈ G, r ∣ y + 1 → padicValNat 2 (r + 1) ≤ m / 4 - 15 := by
  intro P T G m e B hCount hG heHi hsNe
  let s := m / 2
  have hsGrid := (core45_six_large_short_eleven_binary_cases h hS hm4 he4 hb hCore hCount hG heHi).1
  change (e, s) ∈ shortElevenBinaryPairs at hsGrid
  have hsCatalog : s ∈ ({2557,2591,2657,2659,2897,2971,3011,3041,3083,3217,3251} : Finset ℕ) := by
    simp [shortElevenBinaryPairs] at hsGrid
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  obtain ⟨hB, _, _, _⟩ := core45_six_large_short_eleven_cases h hS hm4 he4 hb hCore hCount hG heHi
  exact core45_binary_link_weight_le_of_two_large_early_blocks h hS hm4 he4 hb hCore
    hCount hG hB hsCatalog hsNe

#print axioms core45_binary_link_weight_le_of_two_large_early_blocks
#print axioms core45_short_eleven_binary_link_weight_le

end OMA.Erdos1052Z11Core45SophieCofactorLinkCutoff
