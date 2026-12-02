import Erdos1052Z11NineSingleEleven6500Cut
import Erdos1052Z11NineSophieBlockSize
import Erdos1052Z11NineSophieLowElevenResidues
import Erdos1052Z11NineSophieLowElevenFactor
import Erdos1052Z11NineTwoNonseedLowBinaryFactorCut
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineTwoNonseedSophieLowEleven

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991 closePrimes)
open OMA.Erdos1052Z11NineSingleEleven6500Cut (core45_nine_two_nonseeds_binary_lower_after_eleven_cut)
open OMA.Erdos1052Z11NineTenLargeBinaryCapsAllEleven (core45_nine_ten_large_binary_le_at_twenty)
open OMA.Erdos1052Z11NineExtendedBinaryRemainingWindow (core45_nine_binary_half_in_extended_window)
open OMA.Erdos1052Z11NearNormalizedSophieBlocks (normalized_sophie_blocks_large_product)
open OMA.Erdos1052Z11FarNineBinaryRemainingWindow (core45_nine_large_seed_support_at_twenty)
open OMA.Erdos1052Z11NineSophieBlockSize (normalized_sophie_block_gt_10_pow_512)
open OMA.Erdos1052Z11NineSophieLowElevenResidues (sophie_half_index_avoids_raw_residue)
open OMA.Erdos1052Z11NineSophieLowElevenFactor
  (low_eleven_prime_factor_of_sophie_residue divisor_prime_factors_of_prime_product)
open OMA.Erdos1052Z11NineTwoNonseedLowBinaryFactorCut
  (core45_nine_two_nonseed_low_binary_factor_cut)
open private plusBlock minusBlock from Erdos1052Z11EarlyBinarySophieComposites

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 15000000
set_option exponentiation.threshold 5000

/-- Each binary Sophie block contains a prime with small eleven successor weight
and a distinct prime, when the sole large eleven factor supplies both nonseeds. -/
theorem core45_nine_two_nonseeds_sophie_low_eleven_factors {n b : ℕ}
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
    T.card ≤ 20 → G.card = 9 → E.card = 1 → N.card = 2 →
      ∀ sign : Bool,
        let Q := if sign then plusBlock (m / 2) else minusBlock (m / 2)
        ∃ p ∈ B, p ∣ Q ∧ padicValNat 11 (p + 1) ≤ 3 ∧ p < 10 ^ 512 ∧
          ((∀ c ∈ closePrimes, ¬ c ∣ n) → p < 10 ^ 491) ∧
          ∃ q ∈ B, q ∣ Q ∧ q ≠ p := by
  intro P T G m e X Y B E N hCount hNine hOne hTwo sign Q
  have hmLo : 19646 ≤ m :=
    (core45_nine_two_nonseeds_binary_lower_after_eleven_cut
      h hS hm4 he4 hb hCore hCount hNine hOne hTwo).1
  have hmHi := (core45_nine_ten_large_binary_le_at_twenty h hS hm4 he4 hb hCore hCount hNine.ge).1
  change m ≤ (if G.card = 9 then 213670 else 394346) at hmHi
  rw [if_pos hNine] at hmHi
  let u := m / 2
  change m % 4 = 2 at hm4
  have huOdd : Odd u := Nat.odd_iff.mpr (by dsimp only [u]; omega)
  have huLo : 9823 ≤ u := by dsimp only [u]; omega
  have huHi : u ≤ 106835 := by dsimp only [u]; omega
  have hEven : 2 * u = m := by dsimp only [u]; omega
  have hIndex :=
    core45_nine_binary_half_in_extended_window h hS hm4 he4 hb hCore hCount hNine
  have hResidue := sophie_half_index_avoids_raw_residue hIndex huLo huHi huOdd sign
  have hProduct : (∏ p ∈ B, p) = X :=
    (core45_nine_large_seed_support_at_twenty h hS hm4 he4 hb hCore hCount hNine).1
  have hPrimes (p : ℕ) (hp : p ∈ B) : p.Prime :=
    Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _
      (Finset.mem_sdiff.mp (Finset.mem_of_mem_filter _ (Finset.mem_of_mem_filter _ hp))).1))
  have hProductU : (∏ p ∈ B, p) = (2 ^ (2 * u) + 1) / 5 := by
    rw [hEven]
    exact hProduct
  have huEnough : 2503 ≤ u := (by decide : 2503 ≤ 9823).trans huLo
  obtain ⟨p, hp, hpQ, hpVal⟩ :=
    low_eleven_prime_factor_of_sophie_residue huOdd huEnough hProductU hPrimes sign hResidue
  obtain ⟨hpBound, hpFar⟩ := core45_nine_two_nonseed_low_binary_factor_cut
    h hS hm4 he4 hb hCore hCount hNine hOne hTwo hp hpVal
  have hQSize : (10 : ℕ) ^ 512 < Q := normalized_sophie_block_gt_10_pow_512 huLo sign
  have hpLt := hpBound.trans hQSize
  have hBlocks := (normalized_sophie_blocks_large_product huOdd huEnough).1
  have hBlockProduct : plusBlock u * minusBlock u = ∏ p ∈ B, p := hBlocks.trans hProductU.symm
  have hQdvd : Q ∣ ∏ p ∈ B, p := by
    rw [← hBlockProduct]
    cases sign
    · exact dvd_mul_left _ _
    · exact dvd_mul_right _ _
  obtain ⟨hSubset, hNormProduct⟩ := divisor_prime_factors_of_prime_product hPrimes hQdvd
  have hpMem : p ∈ Q.primeFactors := Nat.mem_primeFactors.mpr
    ⟨hPrimes p hp, hpQ, (Nat.zero_lt_of_lt hpLt).ne'⟩
  refine ⟨p, hp, hpQ, hpVal, hpBound, hpFar, ?_⟩
  by_contra! hNone
  have hQSingle : Q.primeFactors = {p} := Finset.Subset.antisymm
    (fun q hq => Finset.mem_singleton.mpr (hNone q (hSubset hq) (Nat.mem_primeFactors.mp hq).2.1))
    (Finset.singleton_subset_iff.mpr hpMem)
  rw [hQSingle, Finset.prod_singleton] at hNormProduct
  exact hpLt.ne hNormProduct

#print axioms core45_nine_two_nonseeds_sophie_low_eleven_factors

end OMA.Erdos1052Z11NineTwoNonseedSophieLowEleven
