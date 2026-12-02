import Erdos1052Z11NineThreeNonseedSophieBlockCounts
import Erdos1052Z11NineThreeNonseedChildBinaryBound
import Erdos1052Z11NineSophieCompanionCofactors
import Erdos1052Z11NineSophieCompanionResidues
import Erdos1052Z11NineSophieCompanionBinaryResidue
import Erdos1052Z11NineSophieCompanionWeightCases
import Erdos1052Z11NineSophieCompanionLowArithmetic

import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineThreeNonseedHighCompanion

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11FarNineBinaryRemainingWindow (core45_nine_large_seed_support_at_twenty)
open OMA.Erdos1052Z11NearNormalizedSophieBlocks (normalized_sophie_blocks_large_product)
open OMA.Erdos1052Z11NineExcludeElevenChain (core45_nine_three_nonseed_direct_eleven_pair)
open private plusBlock minusBlock from Erdos1052Z11EarlyBinarySophieComposites
open OMA.Erdos1052Z11NineThreeNonseedSophieBlockCounts
open OMA.Erdos1052Z11NineThreeNonseedChildBinaryBound
open OMA.Erdos1052Z11NineSophieCompanionCofactors
open OMA.Erdos1052Z11NineSophieCompanionResidues
open OMA.Erdos1052Z11NineSophieCompanionBinaryResidue
open OMA.Erdos1052Z11NineSophieCompanionWeightCases
open OMA.Erdos1052Z11NineSophieCompanionLowArithmetic

open OMA.Erdos1052Z11NineSophieLowElevenFactor
open OMA.Erdos1052Z11NineSophieExtendedResiduesForThree
open OMA.Erdos1052Z11NineExtendedBinaryRemainingWindow
open OMA.Erdos1052Z11NineTenLargeBinaryCapsAllEleven
open OMA.Erdos1052Z11NestedSophieDivisibility (sophiePlus sophieMinus)

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 15000000
set_option exponentiation.threshold 20000

/-- The companion of the unique binary supplier has the high eleven weight. -/
theorem core45_nine_three_nonseed_high_sophie_companion {n b : ℕ}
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
    let C (p : ℕ) := G.filter (fun q => q ∣ p + 1)
    let Q (sign : Bool) := if sign then plusBlock (m / 2) else minusBlock (m / 2)
    T.card ≤ 20 → G.card = 9 → E.card = 1 → N.card = 3 →
      ∃ p ∈ B, ∃ q ∈ B, ∃ t ∈ N, ∃ sign : Bool,
        p ≠ q ∧ (Q sign).primeFactors = {p, q} ∧ C p = {t} ∧ C q = ∅ ∧ C t = ∅ ∧
          padicValNat 11 (p + 1) ≤ 3 ∧ 499 ≤ padicValNat 11 (q + 1) ∧
            padicValNat 11 (t + 1) ≤ 498 := by
  intro P T G m e X Y B E N C Q hCount hNine hOne hThree
  obtain ⟨hmLo, p, hpB, t, htN, sign, hCp, hCt, hpF, hTwo, _⟩ :=
    core45_nine_three_nonseed_sophie_block_counts h hS hm4 he4 hb hCore hCount hNine hOne hThree
  change p ∈ (Q sign).primeFactors at hpF
  change (Q sign).primeFactors.card = 2 at hTwo
  change C p = {t} at hCp
  obtain ⟨q, hpq, hPair⟩ : ∃ q, p ≠ q ∧ (Q sign).primeFactors = {p,q} := by
    obtain ⟨x, y, hxy, hxySet⟩ := Finset.card_eq_two.mp hTwo
    rcases Finset.mem_insert.mp (hxySet ▸ hpF : p ∈ ({x,y} : Finset ℕ)) with hpx | hpy
    · exact ⟨y, fun heq => hxy (hpx.symm.trans heq), by simpa only [hpx] using hxySet⟩
    · have hpy' := Finset.mem_singleton.mp hpy
      refine ⟨x, fun heq => hxy (heq.symm.trans hpy'), ?_⟩
      rw [hxySet, hpy']
      ext z
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact or_comm
  have hCqOfMem (hqB : q ∈ B) : C q = ∅ := by
    obtain ⟨_, _, _, p0, _, _, _, _, _, _, _, _, hOther, _, _, _, _⟩ :=
      core45_nine_three_nonseed_direct_eleven_pair h hS hm4 he4 hb hCore hCount hNine hOne hThree
    change ∀ x ∈ B, x ≠ p0 → C x = ∅ at hOther
    have hEq : p = p0 := by
      by_contra hNe
      have hChild : t ∈ C p := hCp.symm ▸ Finset.mem_singleton_self t
      rw [hOther p hpB hNe] at hChild
      exact Finset.notMem_empty _ hChild
    exact hOther q hqB (fun heq => hpq (hEq.trans heq.symm))
  let u := m / 2
  change m % 4 = 2 at hm4
  have hEven : 2 * u = m := by dsimp only [u]; omega
  have hLo : 9823 ≤ u := by dsimp only [u]; omega
  have hOdd : Odd u := Nat.odd_iff.mpr (by dsimp only [u]; omega)
  have hBase : 2503 ≤ u := by omega
  have hmCap := (core45_nine_ten_large_binary_le_at_twenty h hS hm4 he4 hb hCore hCount hNine.ge).1
  change m ≤ (if G.card = 9 then 213670 else 394346) at hmCap
  rw [if_pos hNine] at hmCap
  have hHi : u ≤ 106835 := by dsimp only [u]; omega
  have hPrimes (x : ℕ) (hx : x ∈ B) : x.Prime := by
    have hxG := Finset.mem_of_mem_filter _ hx
    have hxT := (Finset.mem_filter.mp hxG).1
    have hxP := (Finset.mem_sdiff.mp hxT).1
    exact Nat.prime_of_mem_primeFactors
      (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ hxP))
  have hProduct : (∏ x ∈ B, x) = (2 ^ (2 * u) + 1) / 5 := by
    rw [hEven]
    exact (core45_nine_large_seed_support_at_twenty h hS hm4 he4 hb hCore hCount hNine).1
  obtain ⟨hBlocks, _, _⟩ := normalized_sophie_blocks_large_product hOdd hBase
  have hDivBlock : Q sign ∣ ∏ x ∈ B, x := by
    rw [hProduct, ← hBlocks]
    cases sign
    · exact dvd_mul_left _ _
    · exact dvd_mul_right _ _
  obtain ⟨hSubset, hBlockProd⟩ := divisor_prime_factors_of_prime_product hPrimes hDivBlock
  have hqF : q ∈ (Q sign).primeFactors := by rw [hPair]; simp
  have hqB := hSubset hqF
  have hqC := hCqOfMem hqB
  have hQ : Q sign = p * q := by rw [← hBlockProd, hPair, Finset.prod_pair hpq]
  let R := if sign then sophiePlus u else sophieMinus u
  obtain ⟨c, hc, hScale⟩ := raw_sophie_block_scale hOdd sign
  change R = c * Q sign at hScale
  have hRaw : R = c * p * q := by rw [hScale, hQ, Nat.mul_assoc]
  have hIndex := core45_nine_binary_half_in_extended_window h hS hm4 he4 hb hCore hCount hNine
  have hRes := sophie_three_half_index_avoids_raw_residue hIndex
    (show 4157 ≤ u by omega) hHi hOdd sign
  obtain ⟨x, hxB, hxDvd, hxW⟩ :=
    low_eleven_prime_factor_of_sophie_residue hOdd hBase hProduct hPrimes sign hRes
  have hxF : x ∈ (Q sign).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hPrimes x hxB, hxDvd, (Nat.mem_primeFactors.mp hpF).2.2⟩
  have hLow : padicValNat 11 (p + 1) ≤ 3 ∨ padicValNat 11 (q + 1) ≤ 3 := by
    rw [hPair] at hxF
    rcases Finset.mem_insert.mp hxF with heq | hxq
    · exact Or.inl (heq ▸ hxW)
    · exact Or.inr (Finset.mem_singleton.mp hxq ▸ hxW)
  obtain ⟨D,F,J,hD,hF,hJ,hCap,hPShape,hQShape,hTShape⟩ :=
    core45_nine_sophie_companion_cofactors h hS hm4 he4 hb hCore hCount hNine
      hpB hqB hpq htN hCp hqC hCt
  have htW : padicValNat 2 (t + 1) ≤ 2 * u - 19644 := by
    rw [hEven]
    exact core45_nine_three_nonseed_child_binary_bound h hS hm4 he4 hb hCore
      hCount hNine hOne hThree hpB hCp
  have hGapLo : 10 ^ 513 ≤ R % 11 ^ 499 := sophie_companion_residue_lower hLo hHi hOdd sign
  have hGapHi : R % 11 ^ 499 + 10 ^ 513 < 11 ^ 499 :=
    OMA.Erdos1052Z11NineSophieSingletonResidues.sophie_singleton_residue_gap hLo hHi hOdd sign
  have hGapLarge : R % 11 ^ 1000 + 10 ^ 1032 < 11 ^ 1000 :=
    sophie_companion_residue_upper hLo hHi hOdd sign
  obtain ⟨hSize, hRB⟩ := nine_sophie_companion_binary_residue hLo sign
  rcases sophie_companion_weight_cases hRaw hc hLow hD hF hJ hCap
      hPShape hQShape hTShape hGapLo hGapHi with hSum | hWeights
  · exact (sophie_companion_low_arithmetic hLo htW hRaw hc hSize hSum hD hF hJ hCap
      hPShape hQShape hTShape hGapLarge hRB).elim
  · exact ⟨p,hpB,q,hqB,t,htN,sign,hpq,hPair,hCp,hqC,hCt,hWeights⟩

#print axioms core45_nine_three_nonseed_high_sophie_companion

end OMA.Erdos1052Z11NineThreeNonseedHighCompanion
