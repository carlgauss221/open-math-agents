import Erdos1052Z11NineThreeElevenEarlySuccessorData
import Erdos1052Z11NineThreeElevenEarlyCleanPairCost
import Erdos1052Z11NineTwoElevenFinalCofactorData

namespace OMA.Erdos1052Z11NineThreeElevenEarlyCofactorData

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11FiveLargeSupportDistribution (large_seed_support_partition)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11FarNineBinaryRemainingWindow (core45_nine_large_seed_support_at_twenty)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

open OMA.Erdos1052Z11NineTwoElevenOccupiedPairCost
  (occupiedSophieRaw occupiedSophieNormalizer occupied_sophie_pair_cost)
open OMA.Erdos1052Z11NineTwoElevenOccupiedChildWeight (occupied_sophie_child_weight_le)
open OMA.Erdos1052Z11NineOneNonseedEarlyBlockData (core45_nine_early_sophie_block_products)
open OMA.Erdos1052Z11NineSophieLowElevenFactor (low_eleven_prime_factor_of_sophie_residue)
open OMA.Erdos1052Z11NearNormalizedSophieBlocks (normalized_sophie_blocks_large_product)
open private plusBlock minusBlock from Erdos1052Z11EarlyBinarySophieComposites

open OMA.Erdos1052Z11NineThreeElevenEarlySuccessorData (core45_nine_three_eleven_early_successor_data)
open OMA.Erdos1052Z11NineThreeElevenEarlyCleanPairCost (core45_nine_three_eleven_early_clean_pair_budget)
open OMA.Erdos1052Z11NineTwoElevenCleanTripleBudget (nineTwoElevenShortIndices)
open OMA.Erdos1052Z11NineTwoElevenShortBinaryIndex (nine_two_eleven_short_index_mem)
open OMA.Erdos1052Z11NineTwoElevenShortSophieRows
  (nine_two_eleven_short_sophie_cases nine_two_eleven_short_sophie_row)
open OMA.Erdos1052Z11NineSophieSingleLeafComposites (nine_sophie_single_leaf_block_not_prime)
open OMA.Erdos1052Z11BinaryHalfModEight (core45_binary_half_mod_eight_one_or_three)
open OMA.Erdos1052Z11Core45BetterBoundsAtTwenty (core45_binary_half_index_at_twenty)
open OMA.Erdos1052Z11Core45BinaryAtTwenty (core45_binary_half_ge_2657)
open OMA.Erdos1052Z11NineExtendedBinaryRemainingWindow (core45_nine_binary_half_in_extended_window)
open OMA.Erdos1052Z11Core45SeedDivisorSmallSuccessor (core45_seed_divisor_successor_no_small_prime)

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 16000000
set_option exponentiation.threshold 7600


private def earlyBlockCheck (u : ℕ) (sign : Bool) : Bool :=
  let Q := if sign then plusBlock u else minusBlock u
  let c := occupiedSophieNormalizer u sign
  let R := occupiedSophieRaw u sign
  let t := (2 : ℕ) ^ ((u - 1) / 2)
  decide (1 ≤ c ∧ c * Q = R ∧
    (R = 2 * t ^ 2 + 2 * t + 1 ∨ R + 2 * t = 2 * t ^ 2 + 1) ∧
    (((2 : ℕ) ^ ((u + 1) / 2) % 14641 + (if sign then 1 else 14640)) ^ 2 + 1) % 14641
      ∉ ([2, 10, 14639, 14631] : List ℕ))

private theorem earlyBlockChecks :
    (nineTwoElevenShortIndices.filter (fun u => decide (u ≤ 4156))).all
      (fun u => earlyBlockCheck u false && earlyBlockCheck u true) = true := by
  decide +kernel

private theorem early_block_check {u : ℕ} (hu : u ∈ nineTwoElevenShortIndices)
    (huHi : u ≤ 4156) (sign : Bool) : earlyBlockCheck u sign = true := by
  have hMem : u ∈ nineTwoElevenShortIndices.filter (fun v => decide (v ≤ 4156)) :=
    List.mem_filter.mpr ⟨hu, decide_eq_true huHi⟩
  have hCheck := Bool.and_eq_true_iff.mp (List.all_eq_true.mp earlyBlockChecks u hMem)
  cases sign
  · exact hCheck.1
  · exact hCheck.2

/-- The two Sophie pairs and the binary child bound the cofactor product
and the binary weight relevant to the eleven edge in each early window. -/
theorem core45_nine_three_eleven_early_cofactor_data {n b : ℕ}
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
    let w (p : ℕ) := padicValNat 2 (p + 1)
    let j (p : ℕ) := padicValNat 11 (p + 1)
    T.card ≤ 20 → G.card = 9 → E.card = 3 → N.card = 2 → m < 8314 →
    ∃ (r y z t A D H F : ℕ),
      0 < y ∧ 0 < z ∧ 0 < t ∧ 0 < A ∧ 0 < D ∧ 0 < H ∧ 0 < F ∧
      ((A * D * H * F ≤ 2 ^ 203 ∧ 2742 ≤ w r ∧ w r ≤ 5012) ∨
       (A * D * H * F ≤ 2 ^ 253 ∧ 3102 ≤ w r ∧ w r ≤ 7920)) ∧
      j t ≤ j z ∧ j y ≤ e ∧ j z ≤ e ∧ j t ≤ e ∧ e ≤ 442210 ∧
      122 * (y * z * t) = 1 + 11 ^ e ∧
      y + 1 = 2 * 11 ^ j y * A * r ∧ z + 1 = 2 * 11 ^ j z * D ∧
      t + 1 = 2 * 11 ^ j t * H ∧ r + 1 = 2 ^ w r * 11 ^ j r * F := by
  intro P T G m e E N w j hCount hNine hThreeE hTwoN hmHi
  let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
  let C (p : ℕ) := G.filter (fun q => q ∣ p + 1)
  let u := m / 2
  let Q (sign : Bool) := if sign then plusBlock u else minusBlock u
  let F (sign : Bool) := (Q sign).primeFactors
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  have huLo : 2657 ≤ u := core45_binary_half_ge_2657 h hS hm4 he4 hb hCore
  have huHi : u ≤ 4156 := by dsimp only [u]; omega
  have huPrime : u.Prime := (core45_binary_half_index_at_twenty h hS hm4 he4 hb hCore hCount).1
  have huOdd : Odd u := Nat.odd_iff.mpr (by dsimp only [u]; omega)
  have huEnough : 2503 ≤ u := by omega
  have hEven : 2 * u = m := by dsimp only [u]; omega
  have huMod : u % 8 = 1 ∨ u % 8 = 3 :=
    core45_binary_half_mod_eight_one_or_three h hS hm4 he4 hb hCore
  have huIndex := core45_nine_binary_half_in_extended_window h hS hm4 he4 hb hCore hCount hNine
  have huMem : u ∈ nineTwoElevenShortIndices :=
    nine_two_eleven_short_index_mem huIndex huLo (huHi.trans (by decide)) huMod
  have huCases := (by decide +kernel : ∀ v ∈ nineTwoElevenShortIndices, v ≤ 4156 →
      (v = 2657 ∨ v = 2659 ∨ v = 2699 ∨ 2897 ≤ v) ∧ v ≤ 4153) u huMem huHi
  obtain ⟨x, y, z, t, r, s, cf, hFourB, hxB, hESet, hyz, hyt, hzt, hNSet, hrs,
      hEdges, hPositive, hJoint, hShape, hwBinary, hxShape, hsShape, hRaw, hyShape,
      hzShape, htShape, hrShape, hOrder, hje, hke, hhe, heHi, hmBudget, hwBudget⟩ :=
    core45_nine_three_eleven_early_successor_data h hS hm4 he4 hb hCore hCount hNine
      hThreeE hTwoN
  change x ∈ B at hxB
  change B.card = 4 at hFourB
  change E = {y, z, t} at hESet
  change N = {r, s} at hNSet
  change m ≤ 1259 + w r + w s at hmBudget
  change w r + 386 ≤ m at hwBudget
  change x + 1 = 2 * 11 ^ j x * cf x * s at hxShape
  change s + 1 = 2 ^ w s * 11 ^ j s * cf s at hsShape
  change ∀ p ∈ G, C p = if p = x then {s} else if p = y then {r} else ∅ at hEdges
  change ∀ p ∈ G, p + 1 = 2 ^ w p * 11 ^ j p * cf p * ∏ q ∈ C p, q at hShape
  change ∀ p ∈ B, w p = 1 at hwBinary
  have hBG : B ⊆ G := Finset.filter_subset _ _
  have hEG : E ⊆ G := Finset.filter_subset _ _
  have hNG : N ⊆ G := Finset.filter_subset _ _
  have hGP : G ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hxG := hBG hxB
  have hyE : y ∈ E := hESet.symm ▸ Finset.mem_insert_self _ _
  have hzE : z ∈ E := hESet.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have htE : t ∈ E := hESet.symm ▸
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hrN : r ∈ N := hNSet.symm ▸ Finset.mem_insert_self _ _
  have hsN : s ∈ N := hNSet.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hyG := hEG hyE
  have hzG := hEG hzE
  have htG := hEG htE
  have hrG := hNG hrN
  have hsG := hNG hsN
  obtain ⟨hPrime, _, _⟩ := balance_of_n_with_core h hS hb hCore
  have hCoprime := (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).2
  obtain ⟨_, hBE, hBN, hEN⟩ := large_seed_support_partition
    (fun p hp => (hPrime p (hGP hp)).1)
    (fun p hp => (by decide : (122 : ℕ) ≤ 10 ^ 45).trans_lt (Finset.mem_filter.mp hp).2)
    hm4 he4 hCoprime
  change Disjoint B E at hBE
  change Disjoint B N at hBN
  change Disjoint E N at hEN
  obtain ⟨hBlockProd, hPlus, hMinus⟩ := normalized_sophie_blocks_large_product huOdd huEnough
  have hBlockDvd (sign : Bool) : Q sign ∣ (2 ^ m + 1) / 5 := by
    rw [← hEven, ← hBlockProd]
    cases sign
    · exact dvd_mul_left _ _
    · exact dvd_mul_right _ _
  have hBlockNotPrime (sign : Bool) : ¬ (Q sign).Prime := by
    rcases nine_two_eleven_short_sophie_cases huIndex huLo (huHi.trans (by decide)) huMod with hMid | hRow
    · exact nine_sophie_single_leaf_block_not_prime sign huPrime hMid.1 hMid.2
    rcases nine_two_eleven_short_sophie_row hRow sign with hComp | ⟨d, hd, hdTwo, hd11, hdSmall, hdDvd⟩
    · exact hComp
    intro hQPrime
    exact (core45_seed_divisor_successor_no_small_prime h hS hm4 he4 hb hCore
      hQPrime ((hBlockDvd sign).mul_right _) hd hdTwo hd11 hdSmall) hdDvd
  obtain ⟨hDisj, hUnion, hPlusProd, hMinusProd⟩ :=
    core45_nine_early_sophie_block_products h hS hm4 he4 hb hCore hCount hNine huEnough
  change Disjoint (F true) (F false) at hDisj
  change F true ∪ F false = B at hUnion
  have hFB (sgn : Bool) : F sgn ⊆ B := by
    cases sgn
    · exact hUnion ▸ Finset.subset_union_right
    · exact hUnion ▸ Finset.subset_union_left
  have hQProd (sgn : Bool) : (∏ p ∈ F sgn, p) = Q sgn := by
    cases sgn
    · exact hMinusProd
    · exact hPlusProd
  have hQGt (sgn : Bool) : 1 < Q sgn := by
    cases sgn
    · exact (by decide : (1 : ℕ) ≤ 10 ^ 45).trans_lt hMinus
    · exact (by decide : (1 : ℕ) ≤ 10 ^ 45).trans_lt hPlus
  have hAtLeastTwo (sgn : Bool) : 2 ≤ (F sgn).card := by
    by_contra! hShort
    rcases (show (F sgn).card = 0 ∨ (F sgn).card = 1 by omega) with hZero | hOne
    · have hEmpty := Finset.card_eq_zero.mp hZero
      have hProd := hQProd sgn
      rw [hEmpty, Finset.prod_empty] at hProd
      exact (hQGt sgn).ne hProd
    · obtain ⟨p, hpF⟩ := Finset.card_eq_one.mp hOne
      have hProd := hQProd sgn
      rw [hpF, Finset.prod_singleton] at hProd
      have hpB := hFB sgn (hpF.symm ▸ Finset.mem_singleton_self p)
      exact hBlockNotPrime sgn (hProd ▸ (hPrime p (hGP (hBG hpB))).1)
  have hSum : (F true).card + (F false).card = 4 := by
    rw [← Finset.card_union_of_disjoint hDisj, hUnion, hFourB]
  have hCardTwo (sgn : Bool) : (F sgn).card = 2 := by
    have ht := hAtLeastTwo true
    have hf := hAtLeastTwo false
    cases sgn <;> omega
  obtain ⟨sign, hxF⟩ : ∃ sgn : Bool, x ∈ F sgn := by
    rcases Finset.mem_union.mp (hUnion.symm ▸ hxB) with hP | hM
    · exact ⟨true, hP⟩
    · exact ⟨false, hM⟩
  let W := F (!sign)
  have hWB : W ⊆ B := hFB (!sign)
  have hWDisj : Disjoint (F sign) W := by
    cases sign
    · exact hDisj.symm
    · exact hDisj
  have hQCard : ((F sign).erase x).card = 1 := by
    rw [Finset.card_erase_of_mem hxF, hCardTwo sign]
  obtain ⟨q, hQErase⟩ := Finset.card_eq_one.mp hQCard
  obtain ⟨hqx, hqF⟩ := Finset.mem_erase.mp
    (hQErase.symm ▸ Finset.mem_singleton_self q : q ∈ (F sign).erase x)
  have hFPair : F sign = {x, q} := by rw [← Finset.insert_erase hxF, hQErase]
  have hqB := hFB sign hqF
  have hqG := hBG hqB
  have hQEq : Q sign = x * q := by
    rw [← hQProd sign, hFPair, Finset.prod_pair hqx.symm]
  have hCheck := early_block_check huMem huHi sign
  unfold earlyBlockCheck at hCheck
  obtain ⟨hc, hNorm, hRawShape, hResidue⟩ := of_decide_eq_true hCheck
  change occupiedSophieNormalizer u sign * Q sign = occupiedSophieRaw u sign at hNorm
  have hOccRaw : occupiedSophieNormalizer u sign * (x * q) = occupiedSophieRaw u sign :=
    hQEq ▸ hNorm
  have hNeBE {p q : ℕ} (hp : p ∈ B) (hq : q ∈ E) : p ≠ q :=
    fun heq => Finset.disjoint_left.mp hBE hp (heq.symm ▸ hq)
  have hqForm : q + 1 = 2 * 11 ^ j q * cf q := by
    simpa only [hwBinary q hqB, pow_one, hEdges q hqG, if_neg hqx, if_neg (hNeBE hqB hyE),
      Finset.prod_empty, mul_one] using hShape q hqG
  have hWForm (p : ℕ) (hp : p ∈ W) : p + 1 = 2 * 11 ^ j p * cf p := by
    have hpB := hWB hp
    have hpG := hBG hpB
    have hpx : p ≠ x := fun heq => Finset.disjoint_left.mp hWDisj hxF (heq ▸ hp)
    simpa only [hwBinary p hpB, pow_one, hEdges p hpG, if_neg hpx, if_neg (hNeBE hpB hyE),
      Finset.prod_empty, mul_one] using hShape p hpG
  have hRest := core45_nine_three_eleven_early_clean_pair_budget (cf := cf) h hS hm4 he4 hb hCore
    (!sign) hCount hNine huLo huHi huMem hPositive hJoint hWForm (hCardTwo (!sign))
  change (∏ p ∈ G \ W, cf p) ≤ 2 ^ (if u ≤ 2699 then 375 else 253) at hRest
  have hsWeight : w s ≤ (u - 1) / 2 - 15 := by
    let c := occupiedSophieNormalizer u sign
    have hSeed : (c * q) * x = occupiedSophieRaw u sign := by
      rw [← hOccRaw]
      dsimp only [c]
      ring
    have hLarge (p : ℕ) (hp : p ∈ G) : 10 ^ 45 < p := (Finset.mem_filter.mp hp).2
    have hd : (2 : ℕ) ^ 64 ≤ c * q :=
      (by decide +kernel : (2 : ℕ) ^ 64 ≤ 10 ^ 45).trans
        ((hLarge q hqG).le.trans (Nat.le_mul_of_pos_left _ (show 0 < c by omega)))
    have hxLo : 3 ≤ x := (by decide : (3 : ℕ) ≤ 10 ^ 45).trans (hLarge x hxG).le
    have hxOdd := (hPrime x (hGP hxG)).1.odd_of_ne_two (hPrime x (hGP hxG)).2
    have hsOdd := (hPrime s (hGP hsG)).1.odd_of_ne_two (hPrime s (hGP hsG)).2
    have hLink : s ∣ x + 1 := hxShape ▸ dvd_mul_left _ _
    have hPow : (2 : ℕ) ^ w s ∣ s + 1 := hsShape ▸ ((dvd_mul_right _ _).mul_right _)
    exact occupied_sophie_child_weight_le (by omega) hd hxLo hxOdd hsOdd hSeed hRawShape hLink hPow
  have hmWeight : m ≤ 1244 + m / 4 + w r := by omega
  let J := insert r E
  have hJSub : J ⊆ G \ W := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hpE
    · exact Finset.mem_sdiff.mpr ⟨hrG, fun hpW => Finset.disjoint_left.mp hBN (hWB hpW) hrN⟩
    · exact Finset.mem_sdiff.mpr ⟨hEG hpE, fun hpW => Finset.disjoint_left.mp hBE (hWB hpW) hpE⟩
  have hrNotE : r ∉ E := fun hp => Finset.disjoint_left.mp hEN hp hrN
  have hJCf : (∏ p ∈ J, cf p) = cf y * cf z * cf t * cf r := by
    rw [Finset.prod_insert hrNotE, hESet,
      Finset.prod_insert (show y ∉ ({z, t} : Finset ℕ) by simp [hyz, hyt]), Finset.prod_pair hzt]
    ring
  have hRestPositive (p : ℕ) (hp : p ∈ G \ W) : 1 ≤ cf p :=
    Nat.succ_le_of_lt (hPositive p (Finset.mem_sdiff.mp hp).1)
  refine ⟨r, y, z, t, cf y, cf z, cf t, cf r,
    (hPrime y (hGP hyG)).1.pos, (hPrime z (hGP hzG)).1.pos, (hPrime t (hGP htG)).1.pos,
    hPositive y hyG, hPositive z hzG, hPositive t htG, hPositive r hrG, ?_,
    hOrder, hje, hke, hhe, heHi, hRaw, hyShape, hzShape, htShape, hrShape⟩
  by_cases huEarly : u ≤ 2699
  · apply Or.inl
    refine ⟨?_, by omega, by omega⟩
    have huShort : u = 2657 ∨ u = 2659 ∨ u = 2699 := by omega
    have hBProduct : (∏ p ∈ B, p) = (2 ^ (2 * u) + 1) / 5 := by
      rw [hEven]
      exact (core45_nine_large_seed_support_at_twenty h hS hm4 he4 hb hCore hCount hNine).1
    obtain ⟨a, haB, haDiv, haVal⟩ := low_eleven_prime_factor_of_sophie_residue huOdd huEnough
      hBProduct (fun p hp => (hPrime p (hGP (hBG hp))).1) sign hResidue
    have haF : a ∈ F sign := Nat.mem_primeFactors.mpr
      ⟨(hPrime a (hGP (hBG haB))).1, haDiv, (Nat.zero_lt_of_lt (hQGt sign)).ne'⟩
    rw [hFPair, Finset.mem_insert, Finset.mem_singleton] at haF
    have hLow : j x ≤ 3 ∨ j q ≤ 3 := haF.elim
      (fun ha => Or.inl (ha ▸ haVal)) (fun ha => Or.inr (ha ▸ haVal))
    have hsOld : w s ≤ (u - 1) / 2 + 5 := by omega
    have hOccCost : (2 : ℕ) ^ 172 < cf x * cf q * cf s :=
      occupied_sophie_pair_cost sign huShort hOccRaw (hPositive x hxG) (hPositive q hqG)
        (hPositive s hsG) hxShape hqForm hsShape hsOld hLow
    let O := insert s (F sign)
    have hsNot : s ∉ F sign := fun hp => Finset.disjoint_left.mp hBN (hFB sign hp) hsN
    have hOSub : O ⊆ G \ W := by
      intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hpF
      · exact Finset.mem_sdiff.mpr ⟨hsG, fun hpW => Finset.disjoint_left.mp hBN (hWB hpW) hsN⟩
      · exact Finset.mem_sdiff.mpr ⟨hBG (hFB sign hpF),
          fun hpW => Finset.disjoint_left.mp hWDisj hpF hpW⟩
    have hOJ : Disjoint O J := by
      apply Finset.disjoint_left.mpr
      intro p hpO hpJ
      rcases Finset.mem_insert.mp hpO with rfl | hpF
      · rcases Finset.mem_insert.mp hpJ with heq | hsE
        · exact hrs heq.symm
        · exact Finset.disjoint_left.mp hEN hsE hsN
      · rcases Finset.mem_insert.mp hpJ with rfl | hpE
        · exact Finset.disjoint_left.mp hBN (hFB sign hpF) hrN
        · exact Finset.disjoint_left.mp hBE (hFB sign hpF) hpE
    have hOCf : (∏ p ∈ O, cf p) = cf x * cf q * cf s := by
      rw [Finset.prod_insert hsNot, hFPair, Finset.prod_pair hqx.symm]
      ring
    have hCombined : (cf x * cf q * cf s) * (cf y * cf z * cf t * cf r) ≤ 2 ^ 375 := calc
      _ = ∏ p ∈ O ∪ J, cf p := by rw [Finset.prod_union hOJ, hOCf, hJCf]
      _ ≤ ∏ p ∈ G \ W, cf p := Finset.prod_le_prod_of_subset_of_one_le'
        (Finset.union_subset hOSub hJSub) (fun p hp _ => hRestPositive p hp)
      _ ≤ _ := by simpa only [if_pos huEarly] using hRest
    by_contra! hAbove
    have hTooLarge : (2 : ℕ) ^ 375 < (cf x * cf q * cf s) * (cf y * cf z * cf t * cf r) := calc
      _ = 2 ^ 172 * 2 ^ 203 := (pow_add (2 : ℕ) 172 203).symm
      _ < (cf x * cf q * cf s) * 2 ^ 203 := Nat.mul_lt_mul_of_pos_right hOccCost (by decide)
      _ ≤ _ := Nat.mul_le_mul_left _ hAbove.le
    exact hTooLarge.not_ge hCombined
  · apply Or.inr
    refine ⟨?_, by omega, by omega⟩
    calc
      cf y * cf z * cf t * cf r = ∏ p ∈ J, cf p := hJCf.symm
      _ ≤ ∏ p ∈ G \ W, cf p := Finset.prod_le_prod_of_subset_of_one_le'
        hJSub (fun p hp _ => hRestPositive p hp)
      _ ≤ _ := by simpa only [if_neg huEarly] using hRest

#print axioms core45_nine_three_eleven_early_cofactor_data

end OMA.Erdos1052Z11NineThreeElevenEarlyCofactorData
