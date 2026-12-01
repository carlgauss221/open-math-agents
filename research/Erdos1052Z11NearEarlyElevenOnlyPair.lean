import Erdos1052Z11SixLargeEarlyElevenSupport
import Erdos1052Z11EarlyElevenBinaryIndices
import Erdos1052Z11EarlyNearSeedPrefixExclusion
import Erdos1052Z11EarlyBinarySophieComposites
import Erdos1052Z11SmallPrimesOfCompositeSeedBlocks
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearEarlyElevenOnlyPair

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NearTenPrefixValuationBounds (core45_near_ten_small_prefix_weight_le_726)
open OMA.Erdos1052Z11SixLargeSmallSupport (core45_small_support_product_at_eighteen)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11SixLargeEarlyElevenSupport (core45_early_eleven_large_support_profile)
open OMA.Erdos1052Z11EarlyElevenBinaryIndices
  (core45_early_binary_indices_at_six_large early_normalized_eleven_seed_composite)
open OMA.Erdos1052Z11EarlyNearSeedPrefixExclusion
  (early_near_prime_not_dvd_eleven early_near_prime_not_dvd_binary)
open OMA.Erdos1052Z11EarlyBinarySophieComposites (early_binary_sophie_composite_blocks)
open OMA.Erdos1052Z11SmallPrimesOfCompositeSeedBlocks
  (small_prime_of_composite_with_one_large three_distinct_small_primes_of_composite_seed_blocks)
open OMA.Erdos1052Z11SixLargeRelativeElevenBound (core45_m_lt_relative_eleven_bound_at_six_large)
open OMA.Erdos1052Z11SixLargeNonseedBudget (core45_six_large_nonseed_budget_of_small_weight)
open OMA.Erdos1052Z11SixLargeNonseedSupplierFacts (core45_nonseed_supplier_facts_of_weight_cutoff)
open OMA.Erdos1052Z11FiveLargeSupportDistribution (binary_normalized_dvd_iff eleven_normalized_dvd_iff)
open OMA.Erdos1052Z11ExteriorBinaryBudget (binary_weight_of_even_seed)
open OMA.Erdos1052Z11ShortElevenChainResidue (no_terminal_of_chain_of_residue)
open private weight_after_prefix_with_seed from Erdos1052Z11ShortElevenSmallWeightClosure
open private large_eleven_supplier_path_of_weight_budget from Erdos1052Z11SixLargeElevenSupplier
open private eleven_residue_at_exponent from Erdos1052Z11SixLargeRelativeElevenBound

set_option maxRecDepth 16500
set_option maxHeartbeats 9000000
set_option exponentiation.threshold 1600

/-- In a close profile with at most eighteen exterior simple primes and at
most six above `10 ^ 45`, the early eleven window has only this exponent pair. -/
theorem core45_near_only_early_eleven_pair_at_six_large {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcDvd : c ∣ n) (heHi : n.factorization 11 ≤ 1034) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 18 → G.card ≤ 6 → n.factorization 11 = 1006 ∧ padicValNat 2 n / 2 = 3041 := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ coreWith2179742219647188991 b
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let G := T.filter (fun p => 10 ^ 45 < p)
  let m := padicValNat 2 n
  let e := n.factorization 11
  let s := m / 2
  let X := (2 ^ m + 1) / 5
  let Y := (1 + 11 ^ e) / 122
  change T.card ≤ 18 → G.card ≤ 6 → e = 1006 ∧ s = 3041
  intro hCount hG
  obtain ⟨heCatalog, _, hBCard, hECard, _⟩ :=
    core45_early_eleven_large_support_profile h hS hm4 he4 hb hCore heHi hCount hG
  have hsCatalog := core45_early_binary_indices_at_six_large h hS hm4 he4 hb hCore hCount hG heHi
  have heMem : e ∈ ({838, 842, 898, 914, 1006} : Finset ℕ) := heCatalog
  have hmEven : 2 * s = m := by dsimp only [s, m]; omega
  obtain ⟨U, hU, hUCard, hUWeight, hUCatalog⟩ :=
    core45_near_ten_small_prefix_weight_le_726 h hS hm4 he4 hb hCore hc hcDvd hCount
  obtain ⟨hSCard, hSProd⟩ := core45_small_support_product_at_eighteen h hS hm4 he4 hb hCore hCount
  have hPrime (p : ℕ) (hp : p ∈ T) : p.Prime := Nat.prime_of_mem_primeFactors
    (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ (Finset.mem_sdiff.mp hp).1))
  have hNoY (p : ℕ) (hp : p ∈ U) : ¬ p ∣ Y := early_near_prime_not_dvd_eleven (hUCatalog p hp) heMem
  have hNoX (p : ℕ) (hp : p ∈ U) : ¬ p ∣ X := by
    have hpT := (Finset.mem_filter.mp (hU hp)).1
    dsimp only [X]
    rw [← hmEven]
    exact early_near_prime_not_dvd_binary (hUCatalog p hp) hsCatalog (hPrime p hpT)
  obtain ⟨hXY, hCoprime⟩ := core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore
  change X * Y ∣ ∏ p ∈ T, p at hXY
  change X.Coprime Y at hCoprime
  change (G.filter (fun p => p ∣ X)).card = 2 at hBCard
  change (G.filter (fun p => p ∣ Y)).card = 1 at hECard
  obtain ⟨hYLo, hYComp⟩ := early_normalized_eleven_seed_composite heMem
  have hsEq : s = 3041 := by
    by_contra hsNe
    obtain ⟨A, B, hAB, hALarge, hBLarge, hAComp, hBComp⟩ :=
      early_binary_sophie_composite_blocks hsCatalog hsNe
    change A * B = (2 ^ (2 * s) + 1) / 5 at hAB
    have hX : A * B = X := by
      dsimp only [X]
      rwa [← hmEven]
    have hABDvd : A * B * Y ∣ ∏ p ∈ T, p := hX.symm ▸ hXY
    have hABCard : (G.filter (fun p => p ∣ A * B)).card = 2 := by simpa only [hX] using hBCard
    obtain ⟨pA, hpA, pB, hpB, pY, hpY, hpAD, hpBD, hpYD, hpAB, hpAY, hpBY⟩ :=
      three_distinct_small_primes_of_composite_seed_blocks hPrime hABDvd hSProd
        hALarge hBLarge hAComp hBComp hYComp hYLo hABCard hECard
    have hpAOut : pA ∈ S \ U := Finset.mem_sdiff.mpr ⟨hpA, fun hIn =>
      hNoX pA hIn (hX ▸ hpAD.trans (dvd_mul_right A B))⟩
    have hpBOut : pB ∈ S \ U := Finset.mem_sdiff.mpr ⟨hpB, fun hIn =>
      hNoX pB hIn (hX ▸ hpBD.trans (dvd_mul_left B A))⟩
    have hpYOut : pY ∈ S \ U := Finset.mem_sdiff.mpr ⟨hpY, fun hIn => hNoY pY hIn hpYD⟩
    have hThree : ({pA, pB, pY} : Finset ℕ) ⊆ S \ U :=
      Finset.insert_subset hpAOut
        (Finset.insert_subset hpBOut (Finset.singleton_subset_iff.mpr hpYOut))
    have hThreeCard : ({pA, pB, pY} : Finset ℕ).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hpAB, hpAY]), Finset.card_pair hpBY]
    have hOutside := Finset.card_le_card hThree
    rw [hThreeCard, Finset.card_sdiff_of_subset hU, hUCard] at hOutside
    omega
  refine ⟨?_, hsEq⟩
  by_contra heNe
  have hmEq : m = 6082 := by omega
  have hRel : m < 3 * (455 + 7 * e / 4) :=
    core45_m_lt_relative_eleven_bound_at_six_large h hS hm4 he4 hb hCore hCount hG
  have he914 : e = 914 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at heMem
    omega
  have hYDvd : Y ∣ ∏ p ∈ T, p := (dvd_mul_left Y X).trans hXY
  obtain ⟨p, hpS, hpY⟩ := small_prime_of_composite_with_one_large hPrime hYLo hYComp hYDvd hECard
  have hpT := (Finset.mem_filter.mp hpS).1
  have hpTwo : p ≠ 2 :=
    (Finset.mem_erase.mp (Finset.mem_of_mem_filter _ (Finset.mem_sdiff.mp hpT).1)).1
  have h122 : 122 ∣ 1 + 11 ^ e := by rw [he914]; decide +kernel
  have hWeightP : padicValNat 2 (p + 1) = 1 := binary_weight_of_even_seed
    (hPrime p hpT) hpTwo (by omega : e % 2 = 0)
    (by simpa only [Nat.add_comm] using hpY.trans (Nat.div_dvd_of_dvd h122))
  have hWeight := weight_after_prefix_with_seed hU hSCard
    (fun q hq => (Finset.mem_filter.mp hq).2) hpS (fun hIn => hNoY p hIn hpY) hWeightP
  change (∑ p ∈ S, padicValNat 2 (p + 1)) ≤
    (∑ p ∈ U, padicValNat 2 (p + 1)) + 1 + (11 - U.card) * 149 at hWeight
  rw [hUCard] at hWeight
  have hSmallWeight : (∑ p ∈ S, padicValNat 2 (p + 1)) ≤ 876 := by omega
  obtain ⟨y, hy⟩ := Finset.card_pos.mp (show 0 < (G.filter (fun p => p ∣ Y)).card by omega)
  obtain ⟨hyG, hyY⟩ := Finset.mem_filter.mp hy
  have hGPrime (z : ℕ) (hz : z ∈ G) : z.Prime := hPrime z (Finset.mem_filter.mp hz).1
  have hGLo (z : ℕ) (hz : z ∈ G) : 122 < z :=
    (by decide : (122 : ℕ) ≤ 10 ^ 45).trans_lt (Finset.mem_filter.mp hz).2
  have hyRaw : y ∣ 1 + 11 ^ e := (eleven_normalized_dvd_iff he4 (hGPrime y hyG) (hGLo y hyG)).1 hyY
  have hyNoB : ¬ y ∣ 2 ^ m + 1 := by
    intro hRaw
    have hyX := (binary_normalized_dvd_iff hm4 (hGPrime y hyG) (by have := hGLo y hyG; omega)).2 hRaw
    exact ((hGPrime y hyG).coprime_iff_not_dvd.mp (hCoprime.coprime_dvd_right hyY).symm) hyX
  obtain ⟨hNE, hNCard, hBudget⟩ :=
    core45_six_large_nonseed_budget_of_small_weight (B := 876) (y := y)
      h hS hm4 he4 hb hCore hCount hG hyG hyRaw hyNoB hSmallWeight
  have hmHigh : 12 * (420 + 6) ≤ m := by omega
  obtain ⟨hP, hNext, hCannot, hCap⟩ :=
    core45_nonseed_supplier_facts_of_weight_cutoff (loss := 420) h hS hm4 he4 hb hCore hmHigh
  obtain ⟨r, _, z, hzG, hzRaw, hChain, hrWeight⟩ :=
    large_eleven_supplier_path_of_weight_budget (loss := 420) hmHigh hNE hNCard hBudget hP hNext hCannot hCap
  change m / 3 - 420 ≤ padicValNat 2 (r + 1) at hrWeight
  have hzY : z ∣ Y := (eleven_normalized_dvd_iff he4 (hGPrime z hzG) (hGLo z hzG)).2 hzRaw
  obtain ⟨hMo, hPos, hBound, hResidue⟩ := eleven_residue_at_exponent (by omega : 838 ≤ e) (by omega) he4
  have hrPow : (2 : ℕ) ^ (7 * e / 4 - 15) ∣ r + 1 :=
    (pow_dvd_pow 2 (show 7 * e / 4 - 15 ≤ padicValNat 2 (r + 1) from by omega)).trans pow_padicValNat_dvd
  exact no_terminal_of_chain_of_residue hMo hrPow hPos hBound hResidue hzY hChain

#print axioms core45_near_only_early_eleven_pair_at_six_large

end OMA.Erdos1052Z11NearEarlyElevenOnlyPair
