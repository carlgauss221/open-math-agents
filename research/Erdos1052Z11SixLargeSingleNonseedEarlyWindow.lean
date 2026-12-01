import Erdos1052Z11ElevenSupplierEarlyWindowGap
import Erdos1052Z11Core45NearSixLargeShortElevenLowerBound
import Erdos1052Z11Core45SixLargeIndexCases
import Erdos1052Z11NearBinaryIndexAt1138
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SixLargeSingleNonseedEarlyWindow

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991 closePrimes)
open OMA.Erdos1052Z11ElevenSupplierEarlyWindowGap
  (eleven_weight_lt_3467_below_2006)
open OMA.Erdos1052Z11Core45NearSixLargeShortElevenLowerBound (core45_six_large_eleven_ge_1138)
open OMA.Erdos1052Z11Core45SixLargeIndexCases (core45_six_large_at_twenty_index_cases)
open OMA.Erdos1052Z11FarSixteenElevenHalfIndexSieve
  (elevenSurvivors far_sixteen_eleven_half_index_survivors)
open OMA.Erdos1052Z11Core45NoSmallSeedDivisor (core45_no_small_normalized_seed_divisor)
open OMA.Erdos1052Z11FarSixLargeSmallBinaryWeight (core45_far_six_large_small_binary_weight_le_1278)
open OMA.Erdos1052Z11Core45SixLargeTwoNonseedPrefixBounds (core45_exterior_binary_weight_split)
open OMA.Erdos1052Z11Core45BinaryAtTwenty (core45_binary_half_ge_2657)
open OMA.Erdos1052Z11FiveLargeElevenSupplier (core45_large_nonseed_has_successor_supplier)
open OMA.Erdos1052Z11HighWeightNonseedSuppliers (high_weight_nonseed_supplier_not_binary)
open private near_eight_small_exterior_catalog from Erdos1052Z11NearBinaryIndexAt1138
open private binary_weight_le_of_bound from Erdos1052Z11LargeNonseedAtFourteen
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 16000
set_option maxHeartbeats 9500000

private theorem common_small_weight_le_1463 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 20 → G.card = 6 → (∑ p ∈ S, padicValNat 2 (p + 1)) ≤ 1463 := by
  intro P T S G hCount hG
  by_cases hNear : ∃ c ∈ closePrimes, c ∣ n
  · obtain ⟨c, hc, hcD⟩ := hNear
    obtain ⟨U, hUS, hUCard, _, hUWeight⟩ :=
      near_eight_small_exterior_catalog h hS hm4 he4 hb hCore hc hcD hCount hG
    let w (p : ℕ) := padicValNat 2 (p + 1)
    let R := S \ U
    have hParts : S.card + G.card = T.card := by
      simpa only [S, G, not_le] using
        Finset.card_filter_add_card_filter_not (s := T) (fun p => p ≤ (10 : ℕ) ^ 45)
    have hR : R.card ≤ 6 := by
      have hCountR : R.card + U.card = S.card := Finset.card_sdiff_add_card_eq_card hUS
      omega
    have hRWeight : (∑ p ∈ R, w p) ≤ 149 * R.card := calc
      _ ≤ ∑ _p ∈ R, (149 : ℕ) := by
        apply Finset.sum_le_sum
        intro p hp
        exact binary_weight_le_of_bound
          (Nat.lt_succ_of_le (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2) (by decide +kernel)
      _ = _ := by simp [Nat.mul_comm]
    have hSum := Finset.sum_sdiff (f := w) hUS
    change (∑ p ∈ R, w p) + (∑ p ∈ U, w p) = (∑ p ∈ S, w p) at hSum
    change (∑ p ∈ U, w p) ≤ 569 at hUWeight
    change (∑ p ∈ S, w p) ≤ 1463
    omega
  · have hAbsent (c : ℕ) (hc : c ∈ closePrimes) : ¬ c ∣ n := fun hcD => hNear ⟨c, hc, hcD⟩
    exact (core45_far_six_large_small_binary_weight_le_1278 h hS hm4 he4 hb hCore hAbsent
      hCount hG).trans (by decide)

/-- A unique large exterior outside both seeds forces eleven exponent
at least 2122. The lower exponent range is excluded by the successor
weight, and the remaining half-indices fall out of the checked sieve. -/
theorem core45_six_large_single_nonseed_eleven_ge_2122 {n b : ℕ}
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
    T.card ≤ 20 → G.card = 6 → N.card = 1 → 2122 ≤ e := by
  intro P T G m e N hCount hG hOne
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let w (p : ℕ) := padicValNat 2 (p + 1)
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  have hmLo : 5314 ≤ m := by
    have : 2657 ≤ m / 2 := core45_binary_half_ge_2657 h hS hm4 he4 hb hCore
    omega
  obtain ⟨r, hSingleton⟩ := Finset.card_eq_one.mp hOne
  have hrN : r ∈ N := hSingleton.symm ▸ Finset.mem_singleton_self r
  have hVal := core45_exterior_binary_weight_split h hS hm4 he4 hb hCore
  change m = (∑ p ∈ S, w p) + (G.card - N.card) + (∑ p ∈ N, w p) + 379 at hVal
  rw [hG, hOne, hSingleton, Finset.sum_singleton] at hVal
  have hW : (∑ p ∈ S, w p) ≤ 1463 := common_small_weight_le_1463 h hS hm4 he4 hb hCore hCount hG
  obtain ⟨y, hyG, hyAfter, hDiv⟩ :=
    core45_large_nonseed_has_successor_supplier h hS hb hCore hrN
  obtain ⟨hP, _, _⟩ := balance_of_n_with_core h hS hb hCore
  have hGP : G ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hrPos := (hP r (hGP (Finset.mem_of_mem_filter _ hrN))).1.pos
  have hyPrime := (hP y (hGP hyG)).1
  have hyNoBinary :=
    high_weight_nonseed_supplier_not_binary hm4 (by omega) hrPos hyPrime hDiv
      (show m / 4 + 6 ≤ w r by omega)
  have hySeed : y ∣ 1 + 11 ^ e := by
    by_contra hyNoEleven
    have hyN : y ∈ N := Finset.mem_filter.mpr ⟨hyG, hyNoBinary, hyNoEleven⟩
    have hyEq : y = r := Finset.mem_singleton.mp (hSingleton ▸ hyN)
    omega
  obtain ⟨d, hd⟩ := hySeed
  have hdY : d * y = 1 + 11 ^ e := by rw [hd, Nat.mul_comm]
  have heLower : 2006 ≤ e := by
    by_contra! heHi
    have heLo : 1138 ≤ e := core45_six_large_eleven_ge_1138 h hS hm4 he4 hb hCore hCount hG
    exact eleven_weight_lt_3467_below_2006 heLo heHi he4 hyPrime.pos hdY hDiv
      ((pow_dvd_pow 2 (show 3467 ≤ w r by omega)).trans pow_padicValNat_dvd)
  by_contra! heHi
  have htPrime : (e / 2).Prime := by
    rcases (core45_six_large_at_twenty_index_cases h hS hm4 he4 hb hCore hCount hG).2.2.1 with
      hPrime | h191 | h193
    · exact hPrime.2
    · change e / 2 = 191 ^ 2 at h191
      simp only [show (191 : ℕ) ^ 2 = 36481 from by decide] at h191
      omega
    · change e / 2 = 193 ^ 2 at h193
      simp only [show (193 : ℕ) ^ 2 = 37249 from by decide] at h193
      omega
  have htKeep : e / 2 ∈ elevenSurvivors := by
    rcases far_sixteen_eleven_half_index_survivors htPrime (by omega) (by omega) with hKeep | hSmall
    · exact hKeep
    · obtain ⟨d, hd, hdHi, hdDvd⟩ := hSmall
      rw [show 2 * (e / 2) = e by omega] at hdDvd
      exact ((core45_no_small_normalized_seed_divisor h hS hm4 he4 hb hCore hd
        (hdHi.trans (by decide +kernel))).2 hdDvd).elim
  have hWindow : e / 2 ∈ elevenSurvivors.filter (fun t => 1003 ≤ t ∧ t < 1061) :=
    Finset.mem_filter.mpr ⟨htKeep, by omega⟩
  rw [show elevenSurvivors.filter (fun t => 1003 ≤ t ∧ t < 1061) = ∅ by decide +kernel] at hWindow
  exact Finset.notMem_empty _ hWindow

#print axioms core45_six_large_single_nonseed_eleven_ge_2122

end OMA.Erdos1052Z11SixLargeSingleNonseedEarlyWindow
