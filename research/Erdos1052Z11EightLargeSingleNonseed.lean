import Erdos1052Z11EightLargeElevenCapsAtTwenty
import Erdos1052Z11Core45NonseedAtTwenty
import Erdos1052Z11Core45ElevenPositiveCorrection
import Erdos1052Z11EightLargeSingleNonseedElevenResidues
import Erdos1052Z11Core45SixLargeTwoNonseedPrefixBounds
import Erdos1052Z11AtTwentyMixedExponentBounds
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11EightLargeSingleNonseed

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11EightLargeProfilesAtTwenty (core45_eight_large_profiles_at_twenty)
open OMA.Erdos1052Z11EightLargeElevenCapsAtTwenty (core45_eight_large_eleven_caps_at_twenty)
open OMA.Erdos1052Z11EightLargeElevenExponentConstants (eightLargeElevenCap)
open OMA.Erdos1052Z11Core45NonseedAtTwenty (core45_nonseed_and_eleven_supplier_at_twenty)
open OMA.Erdos1052Z11Core45ElevenPositiveCorrection
  (core45_eleven_positive_correction_of_supplier_of_small_product)
open OMA.Erdos1052Z11Core45SixLargeTwoNonseedPrefixBounds (core45_exterior_binary_weight_split)
open OMA.Erdos1052Z11Core45BinaryAtTwenty (core45_binary_half_ge_2657)
open OMA.Erdos1052Z11ElevenSeedPositiveCorrection (positive_correction_not_dvd)
open OMA.Erdos1052Z11EightLargeSingleNonseedElevenResidues
  (eight_large_single_nonseed_eleven_residue)
open private small_successor_sum_le from Erdos1052Z11AtTwentyMixedExponentBounds

set_option maxRecDepth 18000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 5000

/-- At twenty exteriors with eight above the cutoff, a single large
prime outside the seeds forces at least two large eleven factors. -/
theorem core45_eight_large_single_nonseed_needs_two_eleven_factors {n b : ℕ}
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
    T.card ≤ 20 → G.card = 8 → N.card = 1 → 2 ≤ E.card := by
  intro P T G m e E N hCount hG hN
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  obtain ⟨_, hSize, _, _, hELo, _, _, _, hSProd, _⟩ :=
    core45_eight_large_profiles_at_twenty h hS hm4 he4 hb hCore hCount hG
  change S.card = 12 at hSize
  change 1 ≤ E.card at hELo
  by_contra! hEHi
  have hE : E.card = 1 := by omega
  obtain ⟨_, _, _, _, heNear, _⟩ :=
    core45_eight_large_eleven_caps_at_twenty h hS hm4 he4 hb hCore hCount hG
  change e ≤ eightLargeElevenCap true E.card at heNear
  rw [hE] at heNear
  have heHi : e ≤ 137594 := heNear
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
  have hWS : (∑ p ∈ S, padicValNat 2 (p + 1)) ≤ 1211 :=
    small_successor_sum_le (size := 12) hSize.le hSPos hSProd (by decide +kernel)
  have hMass := core45_exterior_binary_weight_split h hS hm4 he4 hb hCore
  change m = (∑ p ∈ S, padicValNat 2 (p + 1)) + (G.card - N.card) +
    (∑ p ∈ N, padicValNat 2 (p + 1)) + 379 at hMass
  rw [hG, hN, hNSingle, Finset.sum_singleton] at hMass
  have hmHalf : 2657 ≤ m / 2 := core45_binary_half_ge_2657 h hS hm4 he4 hb hCore
  have hWeight : 3717 ≤ padicValNat 2 (r + 1) := by omega
  obtain ⟨c, hc, hcCap, hcDvd⟩ :=
    core45_eleven_positive_correction_of_supplier_of_small_product (k := 361)
      h hS hm4 he4 hb hCore hrG hy hE hrDvd hOnly hSProd
  change c ≤ 10 ^ 921 at hcCap
  change e % 4 = 2 at he4
  have heEven : 2 * (e / 2) = e := by omega
  have hClear := eight_large_single_nonseed_eleven_residue (show e / 2 ≤ 68797 by omega)
  rw [heEven] at hClear
  exact positive_correction_not_dvd hc hcCap hClear
    ((pow_dvd_pow 2 (show 3200 ≤ padicValNat 2 (r + 1) by omega)).trans hcDvd)

#print axioms core45_eight_large_single_nonseed_needs_two_eleven_factors

end OMA.Erdos1052Z11EightLargeSingleNonseed
