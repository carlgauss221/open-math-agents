import Erdos1052Z11NineSophieTripleFactors
import Erdos1052Z11NineSophieTripleCofactors
import Erdos1052Z11NineSophieTripleDifference
import Erdos1052Z11NineAtLeastFourLargeBinary
import Erdos1052Z11NineTenLargeSingleNonseed

namespace OMA.Erdos1052Z11NineExcludeOneElevenTwoNonseeds

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11NineSingleEleven6500Cut (core45_nine_two_nonseeds_binary_lower_after_eleven_cut)
open OMA.Erdos1052Z11NestedSophieDivisibility (sophiePlus sophieMinus)
open OMA.Erdos1052Z11NineSophieLowElevenFactor (raw_sophie_block_scale)
open OMA.Erdos1052Z11NineSophieTripleFactors (core45_nine_two_nonseeds_sophie_triples)
open OMA.Erdos1052Z11NineSophieTripleCofactors (core45_nine_two_nonseed_binary_triple_cofactors)
open OMA.Erdos1052Z11NineSophieTripleDifference
  (sophie_shift_gt_80_times_cofactor sophie_triple_large_pow_and_correction
    sophie_triple_corrections_incompatible)

open OMA.Erdos1052Z11SevenLargeBinaryBoundAtTwenty (core45_at_twenty_seed_counts_of_six_large)
open OMA.Erdos1052Z11NineAtLeastFourLargeBinary (core45_nine_at_least_four_large_binary)
open OMA.Erdos1052Z11NineTenLargeSingleNonseed (core45_nine_ten_large_single_nonseed_needs_two_eleven_factors)

set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 6000

/-- With at most twenty exteriors and nine large exteriors, a single large
eleven factor and two large nonseeds are incompatible. -/
theorem core45_nine_one_eleven_two_nonseeds_impossible {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let Y := (1 + 11 ^ e) / 122
    let E := G.filter (fun p => p ∣ Y)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 20 → G.card = 9 → E.card = 1 → N.card ≠ 2 := by
  intro P T G m e Y E N hCount hNine hOne hTwo
  let u := m / 2
  let H := (2 : ℕ) ^ ((u + 1) / 2)
  have hmLo : 19646 ≤ m :=
    (core45_nine_two_nonseeds_binary_lower_after_eleven_cut h hS hm4 he4 hb hCore hCount hNine hOne hTwo).1
  change m % 4 = 2 at hm4
  have huOdd : Odd u := Nat.odd_iff.mpr (by dsimp only [u]; omega)
  have huLo : 9823 ≤ u := by dsimp only [u]; omega
  have hCorrection (sign : Bool) :
      ∃ l D : ℕ, 4 * H < (11 : ℕ) ^ l ∧ D < H ∧
        (11 : ℕ) ^ l ∣ (if sign then sophiePlus u else sophieMinus u) + D := by
    obtain ⟨p, hp, q, hq, r, hr, hpq, hpr, hqr, hpWeight, hqWeight, hTriple⟩ :=
      core45_nine_two_nonseeds_sophie_triples h hS hm4 he4 hb hCore hCount hNine hOne hTwo sign
    obtain ⟨j, k, l, A, D, F, hj, hk, _, _, _, hF, hJoint, hpShape, hqShape, hrShape⟩ :=
      core45_nine_two_nonseed_binary_triple_cofactors h hS hm4 he4 hb hCore
        hCount hNine hOne hTwo hp hq hr hpq hpr hqr
    have hWeights : j + k ≤ 501 := Nat.add_le_add (hj.trans hpWeight) (hk.trans hqWeight)
    obtain ⟨c, hc, hScale⟩ := raw_sophie_block_scale huOdd sign
    exact ⟨l, c * p * q, sophie_triple_large_pow_and_correction huLo huOdd sign hc hScale
      hTriple hWeights hF hJoint (sophie_shift_gt_80_times_cofactor huLo) hpShape hqShape hrShape⟩
  obtain ⟨j, Dp, hj, hDp, hPlus⟩ := hCorrection true
  obtain ⟨k, Dm, hk, hDm, hMinus⟩ := hCorrection false
  exact sophie_triple_corrections_incompatible huLo hj hk hDp hDm hPlus hMinus

/-- One large eleven factor leaves two possible allocations of the nine large primes. -/
theorem core45_nine_one_eleven_remaining_counts {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let X := (2 ^ m + 1) / 5
    let Y := (1 + 11 ^ e) / 122
    let B := G.filter (fun p => p ∣ X)
    let E := G.filter (fun p => p ∣ Y)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 20 → G.card = 9 → E.card = 1 →
      (B.card = 5 ∧ N.card = 3) ∨ (B.card = 4 ∧ N.card = 4) := by
  intro P T G m e X Y B E N hCount hNine hOne
  obtain ⟨_, _, hPartition, _, _, hNPos⟩ := core45_at_twenty_seed_counts_of_six_large
    h hS hm4 he4 hb hCore hCount (show 6 ≤ G.card by omega)
  change B.card + E.card + N.card = G.card at hPartition
  change 1 ≤ N.card at hNPos
  have hNotOne : N.card ≠ 1 := by
    intro hSingle
    have hEleven := core45_nine_ten_large_single_nonseed_needs_two_eleven_factors
      h hS hm4 he4 hb hCore hCount hNine.ge hSingle
    change 2 ≤ E.card at hEleven
    omega
  have hNotTwo : N.card ≠ 2 := core45_nine_one_eleven_two_nonseeds_impossible
    h hS hm4 he4 hb hCore hCount hNine hOne
  have hB := (core45_nine_at_least_four_large_binary h hS hm4 he4 hb hCore hCount hNine).1
  change 4 ≤ B.card at hB
  omega

#print axioms core45_nine_one_eleven_two_nonseeds_impossible
#print axioms core45_nine_one_eleven_remaining_counts

end OMA.Erdos1052Z11NineExcludeOneElevenTwoNonseeds
