import Erdos1052Z11SixLargeEarlyElevenSupport
import Erdos1052Z11EarlyElevenBinaryIndices
import Erdos1052Z11EarlyNearSeedPrefixExclusion
import Erdos1052Z11EarlyBinarySophieComposites
import Erdos1052Z11SmallPrimesOfCompositeSeedBlocks
import Erdos1052Z11SixLargeSmallSupport
import Erdos1052Z11NearTenPrefixValuationBounds
import Erdos1052Z11Core45NoSmallSeedDivisor

namespace OMA.Erdos1052Z11NearEarlyPairTailData

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11SixLargeEarlyElevenSupport (core45_early_eleven_large_support_profile)
open OMA.Erdos1052Z11EarlyElevenBinaryIndices (early_normalized_eleven_seed_composite)
open OMA.Erdos1052Z11EarlyNearSeedPrefixExclusion
  (early_near_prime_not_dvd_eleven early_near_prime_not_dvd_binary)
open OMA.Erdos1052Z11EarlyBinarySophieComposites (binary_sophie_plus_composite_at_3041)
open OMA.Erdos1052Z11SmallPrimesOfCompositeSeedBlocks
  (binary_blocks_have_one_large_each small_prime_of_composite_with_one_large)
open OMA.Erdos1052Z11SixLargeSmallSupport (core45_small_support_product_at_eighteen)
open OMA.Erdos1052Z11NearTenPrefixValuationBounds (core45_near_ten_small_prefix_weight_le_726)
open OMA.Erdos1052Z11Core45NoSmallSeedDivisor (core45_no_small_normalized_seed_divisor)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11ExteriorBinaryBudget (binary_weight_of_even_seed)

set_option maxRecDepth 18000
set_option maxHeartbeats 8500000
set_option exponentiation.threshold 10000

/-- At the indicated exponent pair the two small exteriors outside the near
prefix have weight one, and the unique large eleven divisor has a bounded successor. -/
theorem core45_near_early_pair_tail_data {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcDvd : c ∣ n)
    (hmEq : padicValNat 2 n = 6082) (heEq : n.factorization 11 = 1006) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let Y := (1 + 11 ^ n.factorization 11) / 122
    T.card ≤ 18 → G.card ≤ 6 →
      ∃ y ∈ G, y ∣ Y ∧ (∀ q ∈ G, q ∣ Y → q = y) ∧ y + 1 ≤ 2 ^ 3411 ∧
        (∑ p ∈ S, padicValNat 2 (p + 1)) ≤ 728 := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ coreWith2179742219647188991 b
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let G := T.filter (fun p => 10 ^ 45 < p)
  let m := padicValNat 2 n
  let e := n.factorization 11
  let X := (2 ^ m + 1) / 5
  let Y := (1 + 11 ^ e) / 122
  let W (p : ℕ) := padicValNat 2 (p + 1)
  change m = 6082 at hmEq
  change e = 1006 at heEq
  change T.card ≤ 18 → G.card ≤ 6 →
      ∃ y ∈ G, y ∣ Y ∧ (∀ q ∈ G, q ∣ Y → q = y) ∧ y + 1 ≤ 2 ^ 3411 ∧
        (∑ p ∈ S, W p) ≤ 728
  intro hCount hG
  have heHi : e ≤ 1034 := by omega
  obtain ⟨heMem, _, hBCard, hECard, _⟩ :=
    core45_early_eleven_large_support_profile h hS hm4 he4 hb hCore heHi hCount hG
  change (G.filter (fun p => p ∣ X)).card = 2 at hBCard
  change (G.filter (fun p => p ∣ Y)).card = 1 at hECard
  obtain ⟨U, hU, hUCard, hUWeight, hUCatalog⟩ :=
    core45_near_ten_small_prefix_weight_le_726 h hS hm4 he4 hb hCore hc hcDvd hCount
  change (∑ p ∈ U, W p) ≤ 726 at hUWeight
  obtain ⟨hSCard, hSProd⟩ := core45_small_support_product_at_eighteen h hS hm4 he4 hb hCore hCount
  have hPrime (p : ℕ) (hp : p ∈ T) : p.Prime := Nat.prime_of_mem_primeFactors
    (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ (Finset.mem_sdiff.mp hp).1))
  have hNeTwo (p : ℕ) (hp : p ∈ T) : p ≠ 2 :=
    (Finset.mem_erase.mp (Finset.mem_of_mem_filter _ (Finset.mem_sdiff.mp hp).1)).1
  have hNoX (p : ℕ) (hp : p ∈ U) : ¬ p ∣ X := by
    have hm3041 : m = 2 * 3041 := hmEq
    dsimp only [X]
    rw [hm3041]
    exact early_near_prime_not_dvd_binary (hUCatalog p hp) (by decide +kernel)
      (hPrime p (Finset.mem_filter.mp (hU hp)).1)
  have hNoY (p : ℕ) (hp : p ∈ U) : ¬ p ∣ Y :=
    early_near_prime_not_dvd_eleven (hUCatalog p hp) heMem
  obtain ⟨hXY, hCoprime⟩ := core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore
  change X * Y ∣ ∏ p ∈ T, p at hXY
  change X.Coprime Y at hCoprime
  obtain ⟨A, B, hProduct, hALarge, hBLarge, hAComposite⟩ := binary_sophie_plus_composite_at_3041
  have hX : A * B = X := by simpa only [X, hmEq] using hProduct
  have hABDvd : A * B ∣ ∏ q ∈ T, q := hX.symm ▸ (dvd_mul_right X Y).trans hXY
  have hADvd : A ∣ ∏ q ∈ T, q := (dvd_mul_right A B).trans hABDvd
  have hYDvd : Y ∣ ∏ q ∈ T, q := (dvd_mul_left Y X).trans hXY
  have hABCard : (G.filter (fun p => p ∣ A * B)).card = 2 := by
    simpa only [hX] using hBCard
  obtain ⟨hACard, _⟩ :=
    binary_blocks_have_one_large_each hPrime hABDvd hSProd hALarge hBLarge hABCard
  obtain ⟨hYOne, hYComposite⟩ := early_normalized_eleven_seed_composite heMem
  obtain ⟨pA, hpAS, hpADvd⟩ := small_prime_of_composite_with_one_large hPrime
    ((by decide : (1 : ℕ) ≤ 10 ^ 361).trans_lt hALarge) hAComposite hADvd hACard
  obtain ⟨pY, hpYS, hpYDvd⟩ :=
    small_prime_of_composite_with_one_large hPrime hYOne hYComposite hYDvd hECard
  have hpAT := (Finset.mem_filter.mp hpAS).1
  have hpYT := (Finset.mem_filter.mp hpYS).1
  have hpAX : pA ∣ X := hX ▸ hpADvd.trans (dvd_mul_right A B)
  have hpNe : pA ≠ pY := fun hEq =>
    (hPrime pA hpAT).coprime_iff_not_dvd.mp (hCoprime.coprime_dvd_left hpAX)
      (hEq.symm ▸ hpYDvd)
  have hpAOut : pA ∈ S \ U := Finset.mem_sdiff.mpr ⟨hpAS, fun hpU => hNoX pA hpU hpAX⟩
  have hpYOut : pY ∈ S \ U := Finset.mem_sdiff.mpr ⟨hpYS, fun hpU => hNoY pY hpU hpYDvd⟩
  have hPair : ({pA, pY} : Finset ℕ) ⊆ S \ U :=
    Finset.insert_subset hpAOut (Finset.singleton_subset_iff.mpr hpYOut)
  have hOutsideCard : (S \ U).card ≤ 2 := by
    rw [Finset.card_sdiff_of_subset hU, hUCard]
    omega
  have hOutside : S \ U = ({pA, pY} : Finset ℕ) :=
    (Finset.eq_of_subset_of_card_le hPair (by
      rw [Finset.card_pair hpNe]
      exact hOutsideCard)).symm
  have hpARaw : pA ∣ 2 ^ m + 1 :=
    hpAX.trans (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4))
  have h122 : 122 ∣ 1 + 11 ^ e := by rw [heEq]; decide +kernel
  have hpYRaw : pY ∣ 11 ^ e + 1 := by
    simpa only [Nat.add_comm] using hpYDvd.trans (Nat.div_dvd_of_dvd h122)
  have hpAWeight : W pA = 1 := binary_weight_of_even_seed (hPrime pA hpAT) (hNeTwo pA hpAT)
    (by omega : m % 2 = 0) hpARaw
  have hpYWeight : W pY = 1 := binary_weight_of_even_seed (hPrime pY hpYT) (hNeTwo pY hpYT)
    (by omega : e % 2 = 0) hpYRaw
  have hSmallWeight : (∑ p ∈ S, W p) ≤ 728 := calc
    _ = (∑ p ∈ S \ U, W p) + (∑ p ∈ U, W p) := (Finset.sum_sdiff hU).symm
    _ ≤ 728 := by
      rw [hOutside, Finset.sum_pair hpNe, hpAWeight, hpYWeight]
      omega
  obtain ⟨y, hYSupport⟩ := Finset.card_eq_one.mp hECard
  have hyMember : y ∈ G.filter (fun q => q ∣ Y) :=
    hYSupport.symm ▸ Finset.mem_singleton_self y
  obtain ⟨hyG, hyY⟩ := Finset.mem_filter.mp hyMember
  have hUnique (q : ℕ) (hqG : q ∈ G) (hqY : q ∣ Y) : q = y := by
    have hqMem : q ∈ G.filter (fun p => p ∣ Y) := Finset.mem_filter.mpr ⟨hqG, hqY⟩
    exact Finset.mem_singleton.mp (hYSupport ▸ hqMem)
  have hpYFloor : 25364273089539473407 ≤ pY := le_of_not_gt fun hLow =>
    (core45_no_small_normalized_seed_divisor h hS hm4 he4 hb hCore
      (hPrime pY hpYT).one_lt hLow).2 hpYDvd
  have hyPrime := hPrime y (Finset.mem_filter.mp hyG).1
  have hpYNe : pY ≠ y := (Nat.lt_of_le_of_lt (Finset.mem_filter.mp hpYS).2
    (Finset.mem_filter.mp hyG).2).ne
  have hpYCoprime : pY.Coprime y := (hPrime pY hpYT).coprime_iff_not_dvd.mpr
    (fun hDiv => hpYNe ((Nat.prime_dvd_prime_iff_eq (hPrime pY hpYT) hyPrime).mp hDiv))
  have hPairDvd : pY * y ∣ Y := hpYCoprime.mul_dvd_of_dvd_of_dvd hpYDvd hyY
  have hyMul : y * 25364273089539473407 ≤ Y := calc
    _ ≤ y * pY := Nat.mul_le_mul_left y hpYFloor
    _ = pY * y := Nat.mul_comm _ _
    _ ≤ Y := Nat.le_of_dvd (Nat.zero_lt_of_lt hYOne) hPairDvd
  have hyQuotient : y ≤ Y / 25364273089539473407 :=
    (Nat.le_div_iff_mul_le (by decide : 0 < (25364273089539473407 : ℕ))).mpr hyMul
  have hyCap : y + 1 ≤ 2 ^ 3411 := calc
    _ ≤ Y / 25364273089539473407 + 1 := Nat.add_le_add_right hyQuotient 1
    _ ≤ 2 ^ 3411 := by dsimp only [Y]; rw [heEq]; decide +kernel
  exact ⟨y, hyG, hyY, hUnique, hyCap, hSmallWeight⟩

#print axioms core45_near_early_pair_tail_data

end OMA.Erdos1052Z11NearEarlyPairTailData
