import Erdos1052Z11NineAtLeastTwoLargeEleven
import Erdos1052Z11NineOneNonseedTwoElevenFactors
import Erdos1052Z11NineOneNonseedTwoElevenTightCofactors
import Erdos1052Z11NineOneNonseedHighTwoElevenArithmetic
import Erdos1052Z11NineOneNonseedHighTwoElevenResidues
import Erdos1052Z11NineOneNonseedLowBinaryCongruence
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineOneNonseedHighExcluded

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11NineAtLeastTwoLargeEleven (core45_nine_at_least_two_large_eleven)
open OMA.Erdos1052Z11NineTenLargeElevenCapsAtTwenty (core45_nine_ten_large_eleven_caps_at_twenty)
open OMA.Erdos1052Z11NineTenLargeElevenExponentConstants (nineTenLargeElevenCap)
open OMA.Erdos1052Z11NineTenLargeBinaryCapsAllEleven (core45_nine_ten_large_binary_le_at_twenty)
open OMA.Erdos1052Z11AtMostTenLargeAtTwenty (core45_nine_or_ten_large_profiles_at_twenty)
open OMA.Erdos1052Z11SevenLargeBinaryBoundAtTwenty (core45_at_twenty_seed_counts_of_six_large)
open OMA.Erdos1052Z11FarNineBinaryRemainingWindow (core45_nine_large_seed_support_at_twenty)
open OMA.Erdos1052Z11Core45FourLargeSuccessorsAtTwenty
  (core45_single_large_nonseed_no_binary_supplier_at_twenty)
open OMA.Erdos1052Z11NineSophieBinaryFactorCounts (normalized_sophie_prime_factor_partition)
open OMA.Erdos1052Z11NineCleanSophieBlock (core45_nine_clean_sophie_block_card)
open OMA.Erdos1052Z11NineOneNonseedTwoElevenFactors (core45_nine_one_nonseed_two_eleven_factors)
open OMA.Erdos1052Z11NineOneNonseedTwoElevenTightCofactors
  (core45_nine_one_nonseed_two_eleven_tight_cofactors)
open OMA.Erdos1052Z11NineOneNonseedHighTwoElevenArithmetic (one_nonseed_two_eleven_excluded_high)
open OMA.Erdos1052Z11NineOneNonseedHighTwoElevenResidues (nine_one_nonseed_high_two_eleven_upper_gap)
open OMA.Erdos1052Z11NineOneNonseedLowBinaryCongruence (nine_one_nonseed_low_binary_no_congruence)
open OMA.Erdos1052Z11NineDirectElevenNoSmallElevenCongruence (direct_eleven_no_small_congruence)
open private plusBlock minusBlock from Erdos1052Z11EarlyBinarySophieComposites
open private small_successor_sum_le from Erdos1052Z11AtTwentyMixedExponentBounds

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 5000

/-- A single large prime in neither seed forces a binary valuation below 8314
when nine exterior primes exceed the large-prime cutoff. -/
theorem core45_nine_one_nonseed_binary_lt_8314 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 20 → G.card = 9 → N.card = 1 → m < 8314 := by
  intro P T G m e N hCount hNine hN
  by_contra! hmLo
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
  let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
  let w (p : ℕ) := padicValNat 2 (p + 1)
  let j (p : ℕ) := padicValNat 11 (p + 1)
  let u := m / 2
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  have hu : 2503 ≤ u := by dsimp only [u]; omega
  have huOdd : Odd u := Nat.odd_iff.mpr (by dsimp only [u]; omega)
  have hmEq : 2 * u = m := by dsimp only [u]; omega
  have hSPrime {p : ℕ} (hp : p ∈ P) : p.Prime :=
    Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ hp))
  have hGP : G ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hBPrime (p : ℕ) (hp : p ∈ B) : p.Prime :=
    hSPrime (hGP (Finset.mem_of_mem_filter _ hp))
  have hProduct : (∏ p ∈ B, p) = (2 ^ (2 * u) + 1) / 5 := by
    rw [hmEq]
    exact (core45_nine_large_seed_support_at_twenty h hS hm4 he4 hb hCore hCount hNine).1
  have hPartition := (normalized_sophie_prime_factor_partition huOdd hu hBPrime hProduct).2
  have hClean (p : ℕ) (hp : p ∈ B) (q : ℕ) (hq : q ∈ G) : ¬ q ∣ p + 1 :=
    core45_single_large_nonseed_no_binary_supplier_at_twenty h hS hm4 he4 hb hCore
      hCount hN p hp q hq
  have hPlus : 3 ≤ (plusBlock u).primeFactors.card :=
    core45_nine_clean_sophie_block_card h hS hm4 he4 hb hCore true hCount hNine hmLo
      (fun p hp _ q hq => hClean p hp q hq)
  have hMinus : 3 ≤ (minusBlock u).primeFactors.card :=
    core45_nine_clean_sophie_block_card h hS hm4 he4 hb hCore false hCount hNine hmLo
      (fun p hp _ q hq => hClean p hp q hq)
  have hTotal := (core45_at_twenty_seed_counts_of_six_large h hS hm4 he4 hb hCore
    hCount (show 6 ≤ G.card by omega)).2.2.1
  change B.card + E.card + N.card = G.card at hTotal
  have hTwoLo : 2 ≤ E.card := core45_nine_at_least_two_large_eleven h hS hm4 he4 hb hCore hCount hNine
  have hTwo : E.card = 2 := by omega
  obtain ⟨r, hrN, y, z, _, hESet, hyz, hOrder, hCy, hCz, hCr, _, hBinarySplit, hjY, _, hRaw, _⟩ :=
    core45_nine_one_nonseed_two_eleven_factors h hS hm4 he4 hb hCore hCount hNine hTwo hN
  change E = {y,z} at hESet
  change j y = 2 at hjY
  change m = 387 + (∑ p ∈ S, w p) + w r at hBinarySplit
  obtain ⟨A, D, F, hA, hD, hF, hCap, hy, hz, hr⟩ :=
    core45_nine_one_nonseed_two_eleven_tight_cofactors h hS hm4 he4 hb hCore
      hCount hNine hN hESet hyz hrN hCy hCz hCr hmLo
  change y + 1 = 2 * 11 ^ j y * A * r at hy
  have hyShape : y + 1 = 242 * A * r := by
    simpa only [hjY, (by decide : (2 : ℕ) * 11 ^ 2 = 242)] using hy
  have hPosR : 0 < r := (hSPrime (hGP (Finset.mem_of_mem_filter _ hrN))).pos
  obtain ⟨_, _, hSCard, hSProd, _⟩ := core45_nine_or_ten_large_profiles_at_twenty
    h hS hm4 he4 hb hCore hCount hNine.ge
  change S.card = 20 - G.card at hSCard
  change (∏ p ∈ S, p) ≤ 10 ^ (45 * (10 - G.card) + 271) at hSProd
  rw [hNine] at hSProd
  have hSPos (p : ℕ) (hp : p ∈ S) : 0 < p :=
    (hSPrime (Finset.mem_sdiff.mp (Finset.mem_of_mem_filter _ hp)).1).pos
  have hSmallSum : (∑ p ∈ S, w p) ≤ 1060 :=
    small_successor_sum_le (size := 11) (show S.card ≤ 11 by omega)
      hSPos hSProd (by decide +kernel)
  have hmHi := (core45_nine_ten_large_binary_le_at_twenty h hS hm4 he4 hb hCore hCount hNine.ge).1
  change m ≤ (if G.card = 9 then 213670 else 394346) at hmHi
  rw [if_pos hNine] at hmHi
  have heHi := (core45_nine_ten_large_eleven_caps_at_twenty
    h hS hm4 he4 hb hCore hCount hNine.ge).2.2.2.1
  change e ≤ nineTenLargeElevenCap true G.card E.card at heHi
  rw [hNine, hTwo] at heHi
  change e ≤ 379078 at heHi
  change z + 1 = 2 * 11 ^ j z * D at hz
  have hzdvd : (11 : ℕ) ^ j z ∣ z + 1 := by
    rw [hz]
    exact ((dvd_refl _).mul_left 2).mul_right D
  have hzE := hESet.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self z)
  have hzPos : 0 < z := (hSPrime (hGP (Finset.mem_of_mem_filter _ hzE))).pos
  have hRel : r + 1 ≤ y := hOrder
  have hScaled := Nat.mul_le_mul_left 122 (Nat.le_mul_of_pos_left z (show 0 < y by omega))
  change 122 * (y * z) = 1 + 11 ^ e at hRaw
  rw [hRaw] at hScaled
  have hkLe : j z ≤ e := (Nat.pow_le_pow_iff_right (by decide : 1 < (11 : ℕ))).mp
    ((Nat.le_of_dvd (Nat.succ_pos z) hzdvd).trans (by omega))
  have hNoCong {v x y : ℕ} (hLo : 6867 ≤ v) (hHi : v ≤ 213670)
      (hx : 0 < x) (hxCap : x ≤ 244 * 10 ^ 508)
      (hy : 0 < y) (hyCap : y ≤ 244 * 10 ^ 508)
      (hMod : x * 2 ^ v ≡ y [MOD 11 ^ 1100]) : False := by
    by_cases hv : v ≤ 18399
    · exact nine_one_nonseed_low_binary_no_congruence hLo hv hx hxCap hy hyCap hMod
    · exact direct_eleven_no_small_congruence (by omega) hHi hx hxCap hy hyCap hMod
  exact one_nonseed_two_eleven_excluded_high hPosR hA hD hF hCap
    (show 6867 ≤ w r by omega) (show w r ≤ 213670 by omega) hkLe
    hRaw hyShape hz hr (nine_one_nonseed_high_two_eleven_upper_gap heHi he4) hNoCong

#print axioms core45_nine_one_nonseed_binary_lt_8314

end OMA.Erdos1052Z11NineOneNonseedHighExcluded
