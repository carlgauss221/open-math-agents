import Erdos1052Z11NineTenLargeElevenCapsAtTwenty
import Erdos1052Z11Core45NonseedAtTwenty
import Erdos1052Z11Core45ElevenPositiveCorrection
import Erdos1052Z11NineTenLargeSingleNonseedElevenResidues
import Erdos1052Z11Core45SixLargeTwoNonseedPrefixBounds
import Erdos1052Z11AtTwentyMixedExponentBounds
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineTenLargeSingleNonseed

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11AtMostTenLargeAtTwenty (core45_nine_or_ten_large_profiles_at_twenty)
open OMA.Erdos1052Z11SevenLargeBinaryBoundAtTwenty (core45_at_twenty_seed_counts_of_six_large)
open OMA.Erdos1052Z11NineTenLargeElevenCapsAtTwenty (core45_nine_ten_large_eleven_caps_at_twenty)
open OMA.Erdos1052Z11NineTenLargeElevenExponentConstants (nineTenLargeElevenCap)
open OMA.Erdos1052Z11Core45NonseedAtTwenty (core45_nonseed_and_eleven_supplier_at_twenty)
open OMA.Erdos1052Z11Core45ElevenPositiveCorrection
  (core45_eleven_positive_correction_of_supplier_of_small_product)
open OMA.Erdos1052Z11Core45SixLargeTwoNonseedPrefixBounds (core45_exterior_binary_weight_split)
open OMA.Erdos1052Z11Core45BinaryAtTwenty (core45_binary_half_ge_2657)
open OMA.Erdos1052Z11ElevenSeedPositiveCorrection (positive_correction_not_dvd)
open OMA.Erdos1052Z11NineTenLargeSingleNonseedElevenResidues
  (nine_ten_large_single_nonseed_eleven_residue)
open private small_successor_sum_le from Erdos1052Z11AtTwentyMixedExponentBounds

set_option maxRecDepth 18000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 5000

/-- At twenty exteriors with nine or ten above the cutoff, a single large
prime outside the seeds forces at least two large eleven factors. -/
theorem core45_nine_ten_large_single_nonseed_needs_two_eleven_factors {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 20 → 9 ≤ G.card → N.card = 1 → 2 ≤ E.card := by
  intro P T G m e E N hCount hG hN
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  obtain ⟨_, _, hSize, hSProd, _⟩ :=
    core45_nine_or_ten_large_profiles_at_twenty h hS hm4 he4 hb hCore hCount hG
  change S.card = 20 - G.card at hSize
  obtain ⟨hProfile, hELo, _, heNear, _⟩ :=
    core45_nine_ten_large_eleven_caps_at_twenty h hS hm4 he4 hb hCore hCount hG
  change G.card = 9 ∨ G.card = 10 at hProfile
  change 1 ≤ E.card at hELo
  by_contra! hEHi
  have hE : E.card = 1 := by omega
  change e ≤ nineTenLargeElevenCap true G.card E.card at heNear
  rw [hE] at heNear
  have heHi : e ≤ 461342 := by
    rcases hProfile with hNine | hTen
    · rw [hNine] at heNear
      exact heNear.trans (by decide)
    · rw [hTen] at heNear
      exact heNear
  have hSmallProd : (∏ p ∈ S, p) ≤ 10 ^ 316 :=
    hSProd.trans (Nat.pow_le_pow_right (by decide) (show 45 * (10 - G.card) + 271 ≤ 316 by omega))
  obtain ⟨r, hr, y, hy, _, hrDvd, hOnly, _⟩ :=
    (core45_nonseed_and_eleven_supplier_at_twenty h hS hm4 he4 hb hCore hCount).2 hN
  change r ∈ N at hr
  have hrG : r ∈ G := Finset.mem_of_mem_filter _ hr
  have hNSingle : N = {r} :=
    (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hr)
      (by simp [hN])).symm
  have hSPos (p : ℕ) (hp : p ∈ S) : 0 < p :=
    (Nat.prime_of_mem_primeFactors
      (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _
        (Finset.mem_sdiff.mp (Finset.mem_of_mem_filter _ hp)).1))).pos
  have hWS : (∑ p ∈ S, padicValNat 2 (p + 1)) ≤ 1060 :=
    small_successor_sum_le (size := 11) (show S.card ≤ 11 by omega) hSPos hSmallProd (by decide +kernel)
  have hMass := core45_exterior_binary_weight_split h hS hm4 he4 hb hCore
  change m = (∑ p ∈ S, padicValNat 2 (p + 1)) + (G.card - N.card) +
    (∑ p ∈ N, padicValNat 2 (p + 1)) + 379 at hMass
  rw [hN, hNSingle, Finset.sum_singleton] at hMass
  have hmHalf : 2657 ≤ m / 2 := core45_binary_half_ge_2657 h hS hm4 he4 hb hCore
  have hWeight : 3866 ≤ padicValNat 2 (r + 1) := by omega
  obtain ⟨c, hc, hcCap, hcDvd⟩ :=
    core45_eleven_positive_correction_of_supplier_of_small_product (k := 316)
      h hS hm4 he4 hb hCore hrG hy hE hrDvd hOnly hSmallProd
  change c ≤ 10 ^ 831 at hcCap
  have hcBound : c ≤ 10 ^ 921 := hcCap.trans (by decide +kernel)
  change e % 4 = 2 at he4
  have heEven : 2 * (e / 2) = e := by omega
  have hClear := nine_ten_large_single_nonseed_eleven_residue (show e / 2 ≤ 230671 by omega)
  rw [heEven] at hClear
  exact positive_correction_not_dvd hc hcBound hClear
    ((pow_dvd_pow 2 (show 3200 ≤ padicValNat 2 (r + 1) by omega)).trans hcDvd)

/-- With nine or ten large exteriors there are at most (G.card-3)
large binary factors. -/
theorem core45_nine_ten_large_binary_factor_count_at_twenty {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
    T.card ≤ 20 → 9 ≤ G.card → 2 ≤ B.card ∧ B.card ≤ G.card - 3 := by
  intro P T G m B hCount hG
  let e := n.factorization 11
  let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
  let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
  obtain ⟨_, _, hTotal, hBLo, hELo, hNLo⟩ :=
    core45_at_twenty_seed_counts_of_six_large h hS hm4 he4 hb hCore hCount
      (show 6 ≤ G.card by omega)
  change B.card + E.card + N.card = G.card at hTotal
  change 1 ≤ E.card at hELo
  change 1 ≤ N.card at hNLo
  have hOtherwise : 3 ≤ E.card + N.card := by
    by_cases hN : N.card = 1
    · have hE : 2 ≤ E.card :=
        core45_nine_ten_large_single_nonseed_needs_two_eleven_factors h hS hm4 he4 hb hCore hCount hG hN
      omega
    · omega
  exact ⟨hBLo, by omega⟩

#print axioms core45_nine_ten_large_single_nonseed_needs_two_eleven_factors
#print axioms core45_nine_ten_large_binary_factor_count_at_twenty

end OMA.Erdos1052Z11NineTenLargeSingleNonseed
