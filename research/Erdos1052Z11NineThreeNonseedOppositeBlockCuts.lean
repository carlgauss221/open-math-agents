import Erdos1052Z11NineThreeNonseedHighCompanion
import Erdos1052Z11NineThreeNonseedRelativeElevenPower
import Erdos1052Z11NineCleanSophieTriple
import Erdos1052Z11NineCleanSophieTripleCofactors
import Erdos1052Z11NineSuppliedSophiePairCorrection
import Erdos1052Z11NineOppositeBlockValuationCuts
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineThreeNonseedOppositeBlockCuts

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11FarNineBinaryRemainingWindow (core45_nine_large_seed_support_at_twenty)
open OMA.Erdos1052Z11NearNormalizedSophieBlocks (normalized_sophie_blocks_large_product)
open OMA.Erdos1052Z11NineExcludeElevenChain (core45_nine_three_nonseed_direct_eleven_pair)
open private plusBlock minusBlock from Erdos1052Z11EarlyBinarySophieComposites
open OMA.Erdos1052Z11NestedSophieDivisibility (sophiePlus sophieMinus)
open OMA.Erdos1052Z11NineThreeNonseedHighCompanion
open OMA.Erdos1052Z11NineThreeNonseedRelativeElevenPower
open OMA.Erdos1052Z11NineCleanSophieTriple
open OMA.Erdos1052Z11NineCleanSophieTripleCofactors
open OMA.Erdos1052Z11NineSuppliedSophiePairCorrection
open OMA.Erdos1052Z11NineOppositeBlockValuationCuts

open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open OMA.Erdos1052Z11NineThreeNonseedBinaryFloor
open OMA.Erdos1052Z11NineThreeNonseedChildBinaryBound
open OMA.Erdos1052Z11NineSophieBinaryFactorCounts
open OMA.Erdos1052Z11NineSophieCompanionCofactors
open OMA.Erdos1052Z11NineSophieTripleDifference
open OMA.Erdos1052Z11NineSophieLowElevenFactor
open OMA.Erdos1052Z11NineExcludeOneElevenTwoNonseeds
open OMA.Erdos1052Z11NineTenLargeBinaryCapsAllEleven
open private square_le_twenty_times_block from Erdos1052Z11NineSophieTripleDifference

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 15000000
set_option exponentiation.threshold 20000

/-- Opposite Sophie blocks give a lower binary valuation and upper eleven exponent. -/
theorem core45_nine_three_nonseed_opposite_block_cuts {n b : ℕ}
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
    T.card ≤ 20 → G.card = 9 → E.card = 1 → N.card = 3 →
      21622 ≤ m ∧ e ≤ 96366 ∧ ((∀ c ∈ closePrimes, ¬ c ∣ n) → e ≤ 92554) ∧
        ∃ p ∈ B, ∃ t ∈ N, C p = {t} ∧ (m / 2 + 1) / 2 < padicValNat 2 (t + 1) + 3430 := by
  intro P T G m e X Y B E N C hCount hNine hOne hThree
  let u := m / 2
  let Q (sign : Bool) := if sign then plusBlock u else minusBlock u
  obtain ⟨p,hpB,q,hqB,t,htN,sign,hpq,hPair,hCp,hCq,hCt,hJP,_,hLT⟩ :=
    core45_nine_three_nonseed_high_sophie_companion h hS hm4 he4 hb hCore hCount hNine hOne hThree
  change (Q sign).primeFactors = {p,q} at hPair
  change C p = {t} at hCp
  have hmLo : 19646 ≤ m :=
    core45_nine_three_nonseed_binary_floor h hS hm4 he4 hb hCore hCount hNine hOne hThree
  have hFive : B.card = 5 := by
    rcases core45_nine_one_eleven_remaining_counts h hS hm4 he4 hb hCore hCount hNine hOne with
      ⟨hFive, _⟩ | ⟨_, hFour⟩
    · exact hFive
    · change N.card = 4 at hFour
      omega
  change m % 4 = 2 at hm4
  have hEven : 2 * u = m := by dsimp only [u]; omega
  have hu : 9823 ≤ u := by dsimp only [u]; omega
  have hOdd : Odd u := Nat.odd_iff.mpr (by dsimp only [u]; omega)
  have hULo : 2503 ≤ u := by omega
  have hPrimes (x : ℕ) (hx : x ∈ B) : x.Prime := by
    have hxG := Finset.mem_of_mem_filter _ hx
    have hxT := (Finset.mem_filter.mp hxG).1
    have hxP := (Finset.mem_sdiff.mp hxT).1
    exact Nat.prime_of_mem_primeFactors
      (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ hxP))
  have hProduct : (∏ x ∈ B, x) = (2 ^ (2 * u) + 1) / 5 := by
    rw [hEven]
    exact (core45_nine_large_seed_support_at_twenty h hS hm4 he4 hb hCore hCount hNine).1
  obtain ⟨hDisjoint,hSum⟩ := normalized_sophie_prime_factor_partition hOdd hULo hPrimes hProduct
  have hSep : Disjoint (Q sign).primeFactors (Q (!sign)).primeFactors := by
    cases sign
    · exact hDisjoint.symm
    · exact hDisjoint
  have hTwo : (Q sign).primeFactors.card = 2 := by rw [hPair, Finset.card_pair hpq]
  have hTotal : (Q sign).primeFactors.card + (Q (!sign)).primeFactors.card = B.card := by
    cases sign
    · exact (Nat.add_comm _ _).trans hSum
    · exact hSum
  have hThreeClean : (Q (!sign)).primeFactors.card = 3 := by omega
  have hpPF : p ∈ (Q sign).primeFactors := by rw [hPair]; simp
  have hOther : ∀ x ∈ B, x ≠ p → C x = ∅ := by
    obtain ⟨_,_,_,p0,_,_,_,_,_,_,_,_,hNone,_,_,_,_⟩ :=
      core45_nine_three_nonseed_direct_eleven_pair h hS hm4 he4 hb hCore hCount hNine hOne hThree
    change ∀ x ∈ B, x ≠ p0 → C x = ∅ at hNone
    have hpEq : p = p0 := by
      by_contra hNe
      have hChild : t ∈ C p := hCp.symm ▸ Finset.mem_singleton_self t
      rw [hNone p hpB hNe] at hChild
      exact Finset.notMem_empty _ hChild
    simpa only [hpEq] using hNone
  obtain ⟨hBlocks,hPlus,hMinus⟩ := normalized_sophie_blocks_large_product hOdd hULo
  have hNZ : Q (!sign) ≠ 0 := by
    cases sign
    · exact (Nat.zero_lt_of_lt hPlus).ne'
    · exact (Nat.zero_lt_of_lt hMinus).ne'
  have hClean (x : ℕ) (hx : x ∈ B) (hxQ : x ∣ Q (!sign)) (a : ℕ) (ha : a ∈ G) :
      ¬ a ∣ x + 1 := by
    have hxPF := Nat.mem_primeFactors.mpr ⟨hPrimes x hx, hxQ, hNZ⟩
    have hxNe : x ≠ p := fun heq => Finset.disjoint_left.mp hSep hpPF (heq ▸ hxPF)
    intro haDvd
    have haC : a ∈ C x := Finset.mem_filter.mpr ⟨ha, haDvd⟩
    rw [hOther x hx hxNe] at haC
    exact Finset.notMem_empty _ haC
  have hEmpty {x : ℕ} (hx : x ∈ B) (hxQ : x ∈ (Q (!sign)).primeFactors) :
      C x = ∅ := by
    apply Finset.not_nonempty_iff_eq_empty.mp
    rintro ⟨a,ha⟩
    obtain ⟨haG, haDvd⟩ := Finset.mem_filter.mp ha
    exact hClean x hx (Nat.mem_primeFactors.mp hxQ).2.1 a haG haDvd
  obtain ⟨a,d,f,haB,hdB,hfB,had,haf,hdf,hTriple,haW,hdW,haQ,hdQ,hfQ⟩ :=
    core45_nine_clean_sophie_block_triple h hS hm4 he4 hb hCore (!sign)
      hCount hNine (show 8314 ≤ m by omega) hClean hThreeClean
  obtain ⟨A,D,F,_,_,hF,hCap,haForm,hdForm,hfForm⟩ :=
    core45_nine_clean_sophie_triple_cofactors h hS hm4 he4 hb hCore hCount hNine
      haB hdB hfB had haf hdf (hEmpty haB haQ) (hEmpty hdB hdQ) (hEmpty hfB hfQ)
  obtain ⟨c0,hc0,hScale0⟩ := raw_sophie_block_scale hOdd (!sign)
  have hWeight0 : padicValNat 11 (a + 1) + padicValNat 11 (d + 1) ≤ 501 :=
    Nat.add_le_add haW hdW
  obtain ⟨hPower0,hShort0,hDiv0⟩ := sophie_triple_large_pow_and_correction hu hOdd (!sign)
    hc0 hScale0 hTriple hWeight0 hF hCap (sophie_shift_gt_80_times_cofactor hu)
    haForm hdForm hfForm
  obtain ⟨I,J,K,hI,hJ,hK,hJoint,hpForm,hqForm,htForm⟩ :=
    core45_nine_sophie_companion_cofactors h hS hm4 he4 hb hCore hCount hNine
      hpB hqB hpq htN hCp hCq hCt
  have hDivBlock : Q sign ∣ ∏ x ∈ B, x := by
    rw [hProduct, ← hBlocks]
    cases sign
    · exact dvd_mul_left _ _
    · exact dvd_mul_right _ _
  have hBlockProd := (divisor_prime_factors_of_prime_product hPrimes hDivBlock).2
  have hPairProd : Q sign = p * q := by rw [← hBlockProd, hPair, Finset.prod_pair hpq]
  obtain ⟨c1,hc1,hScale1⟩ := raw_sophie_block_scale hOdd sign
  have hSquare := square_le_twenty_times_block hu hOdd sign hc1 hScale1
  change ((2 : ℕ) ^ ((u + 1) / 2)) ^ 2 ≤ 20 * Q sign at hSquare
  rw [hPairProd] at hSquare
  have hRaw : (if sign then sophiePlus u else sophieMinus u) = c1 * p * q := by
    change (if sign then sophiePlus u else sophieMinus u) = c1 * Q sign at hScale1
    rw [hScale1, hPairProd, Nat.mul_assoc]
  let H := (2 : ℕ) ^ ((u + 1) / 2)
  have hHPos : 0 < H := pow_pos (by decide : 0 < (2 : ℕ)) _
  have hWeight1 : padicValNat 11 (p + 1) + padicValNat 11 (t + 1) ≤ 501 :=
    Nat.add_le_add hJP hLT
  have hRel : (u + 1) / 2 < padicValNat 2 (t + 1) + 3430 := by
    by_contra! hSmall
    obtain ⟨hPower1,hShort1,hDiv1⟩ := supplied_sophie_pair_correction
      (H := H) rfl hSquare hc1 hRaw hHPos hI hJ hK hJoint hWeight1 hpForm hqForm htForm hSmall
    cases sign
    · exact sophie_triple_corrections_incompatible hu hPower0 hPower1 hShort0 hShort1 hDiv0 hDiv1
    · exact sophie_triple_corrections_incompatible hu hPower1 hPower0 hShort1 hShort0 hDiv1 hDiv0
  have hw := core45_nine_three_nonseed_child_binary_bound h hS hm4 he4 hb hCore
    hCount hNine hOne hThree hpB hCp
  have hPow := core45_nine_three_nonseed_relative_eleven_power h hS hm4 he4 hb hCore
    hCount hNine hOne hThree hpB hCp
  have hmCaps := core45_nine_ten_large_binary_le_at_twenty h hS hm4 he4 hb hCore hCount hNine.ge
  change m ≤ (if G.card = 9 then 213670 else 394346) ∧
    ((∀ c ∈ closePrimes, ¬ c ∣ n) → m ≤ (if G.card = 9 then 204882 else 376626)) at hmCaps
  rw [if_pos hNine, if_pos hNine] at hmCaps
  exact ⟨opposite_blocks_binary_floor hmLo hm4 hw hRel,
    opposite_blocks_eleven_cap hmCaps.1 hm4 he4 hRel hPow,
    fun hFar => opposite_blocks_far_eleven_cap (hmCaps.2 hFar) hm4 he4 hRel hPow,
    p,hpB,t,htN,hCp,hRel⟩

#print axioms core45_nine_three_nonseed_opposite_block_cuts

end OMA.Erdos1052Z11NineThreeNonseedOppositeBlockCuts
