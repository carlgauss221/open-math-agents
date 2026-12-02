import Erdos1052Z11NineOneNonseedAtMostThreeEleven
import Erdos1052Z11NineOneNonseedEarlyBlockData
import Erdos1052Z11NineOneNonseedEarlyCofactorCases
import Erdos1052Z11NineOneNonseedSmallCofactorArithmetic
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineAtLeastTwoLargeNonseeds

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45BinaryAtTwenty (core45_binary_half_ge_2657)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11ExteriorBinaryBudget (binary_weight_of_even_seed)
open OMA.Erdos1052OddIndexPowerDivisibility (pow_add_one_dvd_of_odd_index)
open OMA.Erdos1052Z11FiveLargeSupportDistribution (large_seed_support_partition)
open OMA.Erdos1052Z11SevenLargeBinaryBoundAtTwenty (core45_at_twenty_seed_counts_of_six_large)
open OMA.Erdos1052Z11NineAtLeastTwoLargeEleven (core45_nine_at_least_two_large_eleven)
open OMA.Erdos1052Z11NineOneNonseedAtMostThreeEleven (core45_nine_one_nonseed_at_most_three_eleven)
open OMA.Erdos1052Z11NineOneNonseedHighExcluded (core45_nine_one_nonseed_binary_lt_8314)
open OMA.Erdos1052Z11NineOneNonseedEarlyBlockData
  (core45_nine_one_nonseed_early_joint_cofactors core45_nine_early_sophie_block_products)
open OMA.Erdos1052Z11NineSophieEarlyCleanPairs (core45_nine_one_nonseed_early_sophie_low_pair)
open OMA.Erdos1052Z11NineOneNonseedEarlyCofactorCases (early_clean_block_cofactor_cases)
open OMA.Erdos1052Z11NineOneNonseedTwoElevenFactors (core45_nine_one_nonseed_two_eleven_factors)
open OMA.Erdos1052Z11NineOneNonseedSmallCofactorArithmetic (one_nonseed_two_eleven_excluded_small_cofactor)
open OMA.Erdos1052Z11NineTenLargeElevenCapsAtTwenty (core45_nine_ten_large_eleven_caps_at_twenty)
open OMA.Erdos1052Z11NineTenLargeElevenExponentConstants (nineTenLargeElevenCap)
open private plusBlock minusBlock from Erdos1052Z11EarlyBinarySophieComposites
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 5000

/-- When exactly nine exterior primes exceed the cutoff and there are
at most twenty exteriors, at least two large primes lie outside both seeds. -/
theorem core45_nine_at_least_two_large_nonseeds {n b : ℕ}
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
    T.card ≤ 20 → G.card = 9 → 2 ≤ N.card := by
  intro P T G m e N hCount hNine
  by_contra! hSmall
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
  let Y := (1 + 11 ^ e) / 122
  let E := G.filter (fun p => p ∣ Y)
  let C (p : ℕ) := G.filter (fun q => q ∣ p + 1)
  let w (p : ℕ) := padicValNat 2 (p + 1)
  let j (p : ℕ) := padicValNat 11 (p + 1)
  let u := m / 2
  let Q (sign : Bool) := if sign then plusBlock u else minusBlock u
  let F (sign : Bool) := (Q sign).primeFactors
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  obtain ⟨_, _, hTotal, _, _, hNPos⟩ :=
    core45_at_twenty_seed_counts_of_six_large h hS hm4 he4 hb hCore hCount
      (show 6 ≤ G.card by omega)
  change B.card + E.card + N.card = G.card at hTotal
  change 1 ≤ N.card at hNPos
  have hN : N.card = 1 := by omega
  have hmHi : m < 8314 := core45_nine_one_nonseed_binary_lt_8314 h hS hm4 he4 hb hCore hCount hNine hN
  have huLo : 2657 ≤ u := core45_binary_half_ge_2657 h hS hm4 he4 hb hCore
  have huHi : u ≤ 4156 := by dsimp only [u]; omega
  have huOdd : Odd u := Nat.odd_iff.mpr (by dsimp only [u]; omega)
  obtain ⟨hPrime, _, _⟩ := balance_of_n_with_core h hS hb hCore
  have hGP : G ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hBG : B ⊆ G := Finset.filter_subset _ _
  have hCoprime := (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).2
  obtain ⟨_, hBE, hBN, hEN⟩ := large_seed_support_partition
    (fun p hp => (hPrime p (hGP hp)).1)
    (fun p hp => (by decide : (122 : ℕ) ≤ 10 ^ 45).trans_lt (Finset.mem_filter.mp hp).2)
    hm4 he4 hCoprime
  change Disjoint B E at hBE
  change Disjoint B N at hBN
  change Disjoint E N at hEN
  obtain ⟨cf, hPositive, hBudget, hShape, hBinary⟩ :=
    core45_nine_one_nonseed_early_joint_cofactors h hS hm4 he4 hb hCore hCount hNine hN
  obtain ⟨hDisj, hUnion, hpProd, hmProd⟩ :=
    core45_nine_early_sophie_block_products h hS hm4 he4 hb hCore hCount hNine
      (show 2503 ≤ u by omega)
  have hProd (sign : Bool) : (∏ v ∈ F sign, v) = Q sign := by
    cases sign
    · exact hmProd
    · exact hpProd
  have hPairs (sign : Bool) : ∃ p q, p ∈ F sign ∧ q ∈ F sign ∧
      p ≠ q ∧ j p ≤ 3 ∧ j q ≤ 498 := by
    obtain ⟨p, q, hp, hq, _, _, hpq, hpJ, hqJ⟩ :=
      core45_nine_one_nonseed_early_sophie_low_pair h hS hm4 he4 hb hCore
        sign hCount hNine hN huLo huHi
    exact ⟨p, q, hp, hq, hpq, hpJ, hqJ⟩
  obtain ⟨hNotFive, hRemainingCap⟩ := early_clean_block_cofactor_cases huLo huHi huOdd
    hBG hPositive (fun v hv => (hPrime v (hGP (hBG hv))).1.pos) hBinary hBudget
    hDisj hUnion hProd hPairs
  have heMin : 2 ≤ E.card := core45_nine_at_least_two_large_eleven h hS hm4 he4 hb hCore hCount hNine
  have heMax : E.card ≤ 3 :=
    core45_nine_one_nonseed_at_most_three_eleven h hS hm4 he4 hb hCore hCount hNine hN
  have heTwo : E.card = 2 := by omega
  have hSix : B.card = 6 := by omega
  obtain ⟨r, hrN, y, z, _, hESet, hyz, hOrder, hCy, hCz, hCr,
      hwLo, hBinarySplit, hjY, _, hRaw, _⟩ :=
    core45_nine_one_nonseed_two_eleven_factors h hS hm4 he4 hb hCore hCount hNine heTwo hN
  change E = {y,z} at hESet
  change C y = {r} at hCy
  change C z = ∅ at hCz
  change C r = ∅ at hCr
  change j y = 2 at hjY
  change m = 387 + (∑ p ∈ S, w p) + w r at hBinarySplit
  have hyE : y ∈ E := hESet.symm ▸ Finset.mem_insert_self _ _
  have hzE : z ∈ E := hESet.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self z)
  have hyG : y ∈ G := Finset.mem_of_mem_filter _ hyE
  have hzG : z ∈ G := Finset.mem_of_mem_filter _ hzE
  have hrG : r ∈ G := Finset.mem_of_mem_filter _ hrN
  have hyr : y ≠ r := fun he => Finset.disjoint_left.mp hEN hyE (he.symm ▸ hrN)
  have hzr : z ≠ r := fun he => Finset.disjoint_left.mp hEN hzE (he.symm ▸ hrN)
  have hyOut : y ∉ ({z,r} : Finset ℕ) := by simp [hyz, hyr]
  have hyRest : y ∈ G \ B := Finset.mem_sdiff.mpr
    ⟨hyG, fun hyB => Finset.disjoint_left.mp hBE hyB hyE⟩
  have hzRest : z ∈ G \ B := Finset.mem_sdiff.mpr
    ⟨hzG, fun hzB => Finset.disjoint_left.mp hBE hzB hzE⟩
  have hrRest : r ∈ G \ B := Finset.mem_sdiff.mpr
    ⟨hrG, fun hrB => Finset.disjoint_left.mp hBN hrB hrN⟩
  have hSet : ({y,z,r} : Finset ℕ) ⊆ G \ B :=
    Finset.insert_subset hyRest (Finset.insert_subset hzRest (Finset.singleton_subset_iff.mpr hrRest))
  have hCap : cf y * cf z * cf r ≤ 2 ^ 638 := calc
    _ = ∏ p ∈ ({y,z,r} : Finset ℕ), cf p := by
      rw [Finset.prod_insert hyOut, Finset.prod_pair hzr, Nat.mul_assoc]
    _ ≤ ∏ p ∈ G \ B, cf p :=
      Finset.prod_le_prod_of_subset_of_one_le' hSet
        (fun p hp _ => Nat.succ_le_of_lt (hPositive p (Finset.mem_sdiff.mp hp).1))
    _ ≤ _ := hRemainingCap hSix
  have h122 : (122 : ℕ) ∣ 1 + 11 ^ e := by
    rw [Nat.add_comm 1]
    exact (by decide : 122 ∣ (11 : ℕ) ^ (2 * 1) + 1).trans
      (pow_add_one_dvd_of_odd_index he4 (by decide : Odd 1) (one_dvd _))
  have hEWeight {p : ℕ} (hp : p ∈ E) : w p = 1 := by
    have hDvd : p ∣ 1 + 11 ^ e :=
      (Finset.mem_filter.mp hp).2.trans (Nat.div_dvd_of_dvd h122)
    obtain ⟨hpPrime, hpTwo⟩ := hPrime p (hGP (Finset.mem_of_mem_filter _ hp))
    exact binary_weight_of_even_seed (a := 11) (j := e) hpPrime hpTwo (by omega)
      (by rwa [Nat.add_comm])
  have hyForm := hShape y hyG
  change y + 1 = 2 ^ w y * 11 ^ j y * cf y * ∏ q ∈ C y, q at hyForm
  have hySucc : y + 1 = 242 * cf y * r := by
    simpa only [hEWeight hyE, hjY, hCy, Finset.prod_singleton, pow_one,
      (by decide : (2 : ℕ) * 11 ^ 2 = 242)] using hyForm
  have hzForm := hShape z hzG
  change z + 1 = 2 ^ w z * 11 ^ j z * cf z * ∏ q ∈ C z, q at hzForm
  have hzSucc : z + 1 = 2 * 11 ^ j z * cf z := by
    simpa only [hEWeight hzE, hCz, Finset.prod_empty, pow_one, mul_one] using hzForm
  have hrForm := hShape r hrG
  change r + 1 = 2 ^ w r * 11 ^ j r * cf r * ∏ q ∈ C r, q at hrForm
  have hrSucc : r + 1 = 2 ^ w r * 11 ^ j r * cf r := by
    simpa only [hCr, Finset.prod_empty, mul_one] using hrForm
  have hzePower : (11 : ℕ) ^ j z ∣ z + 1 := by
    rw [hzSucc]
    exact ((dvd_refl _).mul_left 2).mul_right _
  have hzPos : 0 < z := (hPrime z (hGP hzG)).1.pos
  have hScaled := Nat.mul_le_mul_left 122 (Nat.le_mul_of_pos_left z (show 0 < y by omega))
  change 122 * (y * z) = 1 + 11 ^ e at hRaw
  rw [hRaw] at hScaled
  have hkLe : j z ≤ e := (Nat.pow_le_pow_iff_right (by decide : 1 < (11 : ℕ))).mp
    ((Nat.le_of_dvd (Nat.succ_pos z) hzePower).trans (by omega))
  have heHi := (core45_nine_ten_large_eleven_caps_at_twenty h hS hm4 he4 hb hCore
    hCount hNine.ge).2.2.2.1
  change e ≤ nineTenLargeElevenCap true G.card E.card at heHi
  rw [hNine, heTwo] at heHi
  exact one_nonseed_two_eleven_excluded_small_cofactor (hPrime r (hGP hrG)).1.pos
    (hPositive y hyG) (hPositive z hzG) (hPositive r hrG) hCap hwLo
    (show w r ≤ 8313 by omega) hkLe heHi he4 hRaw hySucc hzSucc hrSucc

#print axioms core45_nine_at_least_two_large_nonseeds

end OMA.Erdos1052Z11NineAtLeastTwoLargeNonseeds
