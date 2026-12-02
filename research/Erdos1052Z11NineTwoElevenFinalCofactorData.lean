import Erdos1052Z11NineTwoElevenAsymCut
import Erdos1052Z11NineTwoElevenOccupiedPairCost
import Erdos1052Z11NineTwoElevenOccupiedChildWeight
import Erdos1052Z11NineTwoElevenFinalCleanTripleCost

namespace OMA.Erdos1052Z11NineTwoElevenFinalCofactorData

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11NineBothSeedsSupplyLarge (core45_nine_two_nonseeds_direct_seed_sources)
open OMA.Erdos1052Z11NineJointCofactorData (core45_nine_joint_cofactor_data)
open OMA.Erdos1052Z11Core45SixLargeTwoNonseedPrefixBounds (core45_exterior_binary_weight_split)
open OMA.Erdos1052Z11NineTenLargeElevenCapsAtTwenty (core45_nine_ten_large_eleven_caps_at_twenty)
open OMA.Erdos1052Z11NineTenLargeElevenExponentConstants (nineTenLargeElevenCap)
open OMA.Erdos1052Z11FiveLargeSupportDistribution (large_seed_support_partition)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11FarNineBinaryRemainingWindow (core45_nine_large_seed_support_at_twenty)
open OMA.Erdos1052Z11ExteriorBinaryBudget (binary_weight_of_even_seed)
open OMA.Erdos1052Z11FarElevenWeightBudget (core45_eleven_weight_eq)
open OMA.Erdos1052OddIndexPowerDivisibility (pow_add_one_dvd_of_odd_index)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

open OMA.Erdos1052Z11NineTwoElevenOccupiedPairCost
  (occupiedSophieRaw occupiedSophieNormalizer occupied_sophie_pair_cost)
open OMA.Erdos1052Z11NineTwoElevenOccupiedChildWeight (occupied_sophie_child_weight_le)
open OMA.Erdos1052Z11NineTwoElevenFinalCleanTripleCost
  (finalCleanTripleCost core45_nine_two_eleven_final_clean_triple_cost)
open OMA.Erdos1052Z11NineTwoElevenSophiePairTriple (core45_nine_two_eleven_sophie_pair_triple)
open OMA.Erdos1052Z11NineOneNonseedEarlyBlockData (core45_nine_early_sophie_block_products)
open OMA.Erdos1052Z11NineSophieLowElevenFactor (low_eleven_prime_factor_of_sophie_residue)
open OMA.Erdos1052Z11NearNormalizedSophieBlocks (normalized_sophie_blocks_large_product)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052Z11ExteriorBinaryBudget (binary_weight_of_even_seed)
open OMA.Erdos1052Z11NineSmallSuccessorWeight (core45_nine_small_successor_weight_le_873)
open private plusBlock minusBlock from Erdos1052Z11EarlyBinarySophieComposites

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 16000000
set_option exponentiation.threshold 7600

/-- The cofactor budget on the eleven side at each remaining binary half-index. -/
def finalElevenCofactorExponent (u : ℕ) : ℕ :=
  if u = 2657 then 867 else if u = 2659 then 866 else 855

private theorem occupied_block_checks {u : ℕ} (hu : u = 2657 ∨ u = 2659 ∨ u = 2699)
    (sign : Bool) :
    let Q := if sign then plusBlock u else minusBlock u
    let c := occupiedSophieNormalizer u sign
    let R := occupiedSophieRaw u sign
    let t := (2 : ℕ) ^ ((u - 1) / 2)
    1 ≤ c ∧ c * Q = R ∧ (R = 2 * t ^ 2 + 2 * t + 1 ∨ R + 2 * t = 2 * t ^ 2 + 1) ∧
    (((2 : ℕ) ^ ((u + 1) / 2) % 14641 + (if sign then 1 else 14640)) ^ 2 + 1) % 14641
      ∉ ([2, 10, 14639, 14631] : List ℕ) := by
  rcases hu with rfl | rfl | rfl <;> cases sign <;> decide +kernel

private theorem final_budget_identity {u : ℕ} (hu : u = 2657 ∨ u = 2659 ∨ u = 2699) :
    (3 : ℕ) * 2 ^ 1686 = 2 ^ 172 * finalCleanTripleCost u * 2 ^ finalElevenCofactorExponent u := by
  rcases hu with rfl | rfl | rfl <;> decide +kernel

/-- The six primes on the binary side consume enough cofactor budget to
bound the three eleven-side cofactors at each of the last three indices. -/
theorem core45_nine_two_eleven_final_cofactor_data {n b : ℕ}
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
    let u := m / 2
    let w (p : ℕ) := padicValNat 2 (p + 1)
    let j (p : ℕ) := padicValNat 11 (p + 1)
    T.card ≤ 20 → G.card = 9 → E.card = 2 → N.card = 2 →
    (u = 2657 ∨ u = 2659 ∨ u = 2699) →
    ∃ (r y z A D H : ℕ),
      0 < r ∧ 0 < A ∧ 0 < D ∧ 0 < H ∧ A * D * H ≤ 2 ^ finalElevenCofactorExponent u ∧
      m ≤ 1244 + m / 4 + w r ∧ w r + 386 ≤ m ∧ j y ≤ e ∧ j z ≤ e ∧ e ≤ 379078 ∧
      122 * (y * z) = 1 + 11 ^ e ∧
      y + 1 = 2 * 11 ^ j y * A * r ∧ z + 1 = 2 * 11 ^ j z * D ∧
      r + 1 = 2 ^ w r * 11 ^ j r * H := by
  intro P T G m e E N u w j hCount hNine hTwoE hTwoN huCases
  let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
  let C (p : ℕ) := G.filter (fun q => q ∣ p + 1)
  let Q (sign : Bool) := if sign then plusBlock u else minusBlock u
  let F (sign : Bool) := (Q sign).primeFactors
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  have huLo : 2657 ≤ u := by omega
  have huOdd : Odd u := Nat.odd_iff.mpr (by dsimp only [u]; omega)
  have huEnough : 2503 ≤ u := by omega
  have hEven : 2 * u = m := by dsimp only [u]; omega
  obtain ⟨x, hxB, y, hyE, r, s, hNSet, hrs, hxy, hEdges, hsOld, _, _⟩ :=
    core45_nine_two_nonseeds_direct_seed_sources h hS hm4 he4 hb hCore hCount hNine hTwoN
  change x ∈ B at hxB
  change y ∈ E at hyE
  change N = {r, s} at hNSet
  change ∀ p ∈ G, C p = if p = x then {s} else if p = y then {r} else ∅ at hEdges
  change w s ≤ m / 4 + 5 at hsOld
  have hrN : r ∈ N := hNSet.symm ▸ Finset.mem_insert_self _ _
  have hsN : s ∈ N := hNSet.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self s)
  have hZCard : (E.erase y).card = 1 := by rw [Finset.card_erase_of_mem hyE, hTwoE]
  obtain ⟨z, hZErase⟩ := Finset.card_eq_one.mp hZCard
  obtain ⟨hzy, hzE⟩ := Finset.mem_erase.mp
    (hZErase.symm ▸ Finset.mem_singleton_self z : z ∈ E.erase y)
  have hESet : E = {y, z} := by rw [← Finset.insert_erase hyE, hZErase]
  have hBG : B ⊆ G := Finset.filter_subset _ _
  have hEG : E ⊆ G := Finset.filter_subset _ _
  have hNG : N ⊆ G := Finset.filter_subset _ _
  have hGP : G ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hxG := hBG hxB
  have hyG := hEG hyE
  have hzG := hEG hzE
  have hrG := hNG hrN
  have hsG := hNG hsN
  obtain ⟨hPrime, hBalance, _⟩ := balance_of_n_with_core h hS hb hCore
  have hCoprime := (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).2
  obtain ⟨_, hBE, hBN, hEN⟩ := large_seed_support_partition
    (fun p hp => (hPrime p (hGP hp)).1)
    (fun p hp => (by decide : (122 : ℕ) ≤ 10 ^ 45).trans_lt (Finset.mem_filter.mp hp).2)
    hm4 he4 hCoprime
  change Disjoint B E at hBE
  change Disjoint B N at hBN
  change Disjoint E N at hEN
  obtain ⟨cf, hPositive, hJoint, hShape⟩ :=
    core45_nine_joint_cofactor_data h hS hm4 he4 hb hCore hCount hNine
  change ∀ p ∈ G, p + 1 = 2 ^ w p * 11 ^ j p * cf p * ∏ q ∈ C p, q at hShape
  obtain ⟨p, hpB, hpC, sign, hpF, hPair, hTriple⟩ :=
    core45_nine_two_eleven_sophie_pair_triple h hS hm4 he4 hb hCore hCount hNine hTwoE hTwoN
  change p ∈ B at hpB
  change (C p).Nonempty at hpC
  change p ∈ F sign at hpF
  have hpEq : p = x := by
    by_contra hpx
    have hpy : p ≠ y := fun hEq => Finset.disjoint_left.mp hBE hpB (hEq.symm ▸ hyE)
    rw [hEdges p (hBG hpB), if_neg hpx, if_neg hpy] at hpC
    exact Finset.not_nonempty_empty hpC
  subst p
  let W := F (!sign)
  change (F sign).card = 2 at hPair
  change W.card = 3 at hTriple
  obtain ⟨hDisj, hUnion, hPlusProd, hMinusProd⟩ :=
    core45_nine_early_sophie_block_products h hS hm4 he4 hb hCore hCount hNine huEnough
  change Disjoint (F true) (F false) at hDisj
  change F true ∪ F false = B at hUnion
  have hFB (sgn : Bool) : F sgn ⊆ B := by
    cases sgn
    · exact hUnion ▸ Finset.subset_union_right
    · exact hUnion ▸ Finset.subset_union_left
  have hWB : W ⊆ B := hFB (!sign)
  have hWDisj : Disjoint (F sign) W := by
    cases sign
    · exact hDisj.symm
    · exact hDisj
  have hOccProd : (∏ p ∈ F sign, p) = Q sign := by
    cases sign
    · exact hMinusProd
    · exact hPlusProd
  have hQCard : ((F sign).erase x).card = 1 := by rw [Finset.card_erase_of_mem hpF, hPair]
  obtain ⟨q, hQErase⟩ := Finset.card_eq_one.mp hQCard
  obtain ⟨hqx, hqF⟩ := Finset.mem_erase.mp
    (hQErase.symm ▸ Finset.mem_singleton_self q : q ∈ (F sign).erase x)
  have hFPair : F sign = {x, q} := by rw [← Finset.insert_erase hpF, hQErase]
  have hqB := hFB sign hqF
  have hqG := hBG hqB
  have hQEq : Q sign = x * q := by
    rw [← hOccProd, hFPair, Finset.prod_pair hqx.symm]
  obtain ⟨hc, hNorm, hRawShape, hResidue⟩ := occupied_block_checks huCases sign
  change occupiedSophieNormalizer u sign * Q sign = occupiedSophieRaw u sign at hNorm
  have hOccRaw : occupiedSophieNormalizer u sign * (x * q) = occupiedSophieRaw u sign :=
    hQEq ▸ hNorm
  have hBProduct : (∏ p ∈ B, p) = (2 ^ (2 * u) + 1) / 5 := by
    rw [hEven]
    exact (core45_nine_large_seed_support_at_twenty h hS hm4 he4 hb hCore hCount hNine).1
  obtain ⟨a, haB, haDiv, haVal⟩ := low_eleven_prime_factor_of_sophie_residue huOdd huEnough
    hBProduct (fun p hp => (hPrime p (hGP (hBG hp))).1) sign hResidue
  obtain ⟨_, hPlus, hMinus⟩ := normalized_sophie_blocks_large_product huOdd huEnough
  have hQNZ : Q sign ≠ 0 := by
    cases sign
    · exact (Nat.zero_lt_of_lt hMinus).ne'
    · exact (Nat.zero_lt_of_lt hPlus).ne'
  have haF : a ∈ F sign := Nat.mem_primeFactors.mpr
    ⟨(hPrime a (hGP (hBG haB))).1, haDiv, hQNZ⟩
  rw [hFPair, Finset.mem_insert, Finset.mem_singleton] at haF
  have hLow : j x ≤ 3 ∨ j q ≤ 3 := haF.elim
    (fun ha => Or.inl (ha ▸ haVal)) (fun ha => Or.inr (ha ▸ haVal))
  have hBw {p : ℕ} (hp : p ∈ B) : w p = 1 := by
    have hpRaw : p ∣ 2 ^ m + 1 :=
      (Finset.mem_filter.mp hp).2.trans (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4))
    obtain ⟨hpPrime, hpTwo⟩ := hPrime p (hGP (hBG hp))
    exact binary_weight_of_even_seed hpPrime hpTwo (by omega) hpRaw
  have hNeBE {p q : ℕ} (hp : p ∈ B) (hq : q ∈ E) : p ≠ q :=
    fun heq => Finset.disjoint_left.mp hBE hp (heq.symm ▸ hq)
  have hNeBN {p q : ℕ} (hp : p ∈ B) (hq : q ∈ N) : p ≠ q :=
    fun heq => Finset.disjoint_left.mp hBN hp (heq.symm ▸ hq)
  have hNeEN {p q : ℕ} (hp : p ∈ E) (hq : q ∈ N) : p ≠ q :=
    fun heq => Finset.disjoint_left.mp hEN hp (heq.symm ▸ hq)
  have hxC : C x = {s} := by rw [hEdges x hxG, if_pos rfl]
  have hxForm : x + 1 = 2 * 11 ^ j x * cf x * s := by
    simpa only [hBw hxB, pow_one, hxC, Finset.prod_singleton] using hShape x hxG
  have hqForm : q + 1 = 2 * 11 ^ j q * cf q := by
    simpa only [hBw hqB, pow_one, hEdges q hqG, if_neg hqx, if_neg (hNeBE hqB hyE),
      Finset.prod_empty, mul_one] using hShape q hqG
  have hsForm : s + 1 = 2 ^ w s * 11 ^ j s * cf s := by
    simpa only [hEdges s hsG, if_neg (hNeBN hxB hsN).symm, if_neg (hNeEN hyE hsN).symm,
      Finset.prod_empty, mul_one] using hShape s hsG
  have hWForm (p : ℕ) (hp : p ∈ W) : p + 1 = 2 * 11 ^ j p * cf p := by
    have hpB := hWB hp
    have hpG := hBG hpB
    have hpx : p ≠ x := fun heq => Finset.disjoint_left.mp hWDisj hpF (heq ▸ hp)
    simpa only [hBw hpB, pow_one, hEdges p hpG, if_neg hpx, if_neg (hNeBE hpB hyE),
      Finset.prod_empty, mul_one] using hShape p hpG
  have hOccCost : (2 : ℕ) ^ 172 < cf x * cf q * cf s :=
    occupied_sophie_pair_cost sign huCases hOccRaw (hPositive x hxG) (hPositive q hqG)
      (hPositive s hsG) hxForm hqForm hsForm (by omega) hLow
  have hCleanCost : finalCleanTripleCost u < ∏ p ∈ W, cf p :=
    core45_nine_two_eleven_final_clean_triple_cost (cf := cf) h hS hm4 he4 hb hCore
      (!sign) hCount hNine huCases hTriple hWForm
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
    have hLink : s ∣ x + 1 := hxForm ▸ dvd_mul_left _ _
    have hPow : (2 : ℕ) ^ w s ∣ s + 1 := hsForm ▸ ((dvd_mul_right _ _).mul_right _)
    exact occupied_sophie_child_weight_le (by omega) hd hxLo hxOdd hsOdd hSeed hRawShape hLink hPow
  let Y := (1 + 11 ^ e) / 122
  have hCy : C y = {r} := by simpa only [hxy.symm, if_false, if_true] using hEdges y hyG
  have hCz : C z = ∅ := by
    simpa only [if_neg (hNeBE hxB hzE).symm, if_neg hzy] using hEdges z hzG
  have hCr : C r = ∅ := by
    simpa only [if_neg (hNeBN hxB hrN).symm, if_neg (hNeEN hyE hrN).symm] using hEdges r hrG
  have h122 : (122 : ℕ) ∣ 1 + 11 ^ e := by
    rw [Nat.add_comm 1]
    exact (by decide : 122 ∣ (11 : ℕ) ^ (2 * 1) + 1).trans
      (pow_add_one_dvd_of_odd_index he4 (by decide : Odd 1) (one_dvd _))
  have hYRaw : 122 * Y = 1 + 11 ^ e := Nat.mul_div_cancel' h122
  have hYDvd : Y ∣ 1 + 11 ^ e := by
    rw [← hYRaw]
    exact dvd_mul_left Y 122
  have hEProd : (∏ p ∈ E, p) = Y :=
    (core45_nine_large_seed_support_at_twenty h hS hm4 he4 hb hCore hCount hNine).2
  rw [hESet, Finset.prod_pair hzy.symm] at hEProd
  have hRaw : 122 * (y * z) = 1 + 11 ^ e := by rw [hEProd, hYRaw]
  have hwEleven {p : ℕ} (hpE : p ∈ E) : w p = 1 := by
    have hpP := hGP (Finset.mem_of_mem_filter _ hpE)
    have hRawDvd : p ∣ 1 + 11 ^ e := (Finset.mem_filter.mp hpE).2.trans hYDvd
    exact binary_weight_of_even_seed (a := 11) (j := e)
      (hPrime p hpP).1 (hPrime p hpP).2 (by omega)
      (by simpa only [Nat.add_comm] using hRawDvd)
  have hyShape : y + 1 = 2 * 11 ^ j y * cf y * r := by
    simpa only [hwEleven hyE, pow_one, hCy, Finset.prod_singleton] using hShape y hyG
  have hzShape : z + 1 = 2 * 11 ^ j z * cf z := by
    simpa only [hwEleven hzE, pow_one, hCz, Finset.prod_empty, mul_one] using hShape z hzG
  have hrShape : r + 1 = 2 ^ w r * 11 ^ j r * cf r := by
    simpa only [hCr, Finset.prod_empty, mul_one] using hShape r hrG
  have hBudget11 : e = ∑ p ∈ P, j p := core45_eleven_weight_eq hPrime hBalance hm4 he4
  have hjBound {p : ℕ} (hpG : p ∈ G) : j p ≤ e := by
    rw [hBudget11]
    exact Finset.single_le_sum (f := j) (fun _ _ => Nat.zero_le _) (hGP hpG)
  obtain ⟨_, _, _, heBound, _⟩ := core45_nine_ten_large_eleven_caps_at_twenty
    h hS hm4 he4 hb hCore hCount hNine.ge
  change e ≤ nineTenLargeElevenCap true G.card E.card at heBound
  rw [hNine, hTwoE] at heBound
  have heHi : e ≤ 379078 := heBound
  let O := insert s (F sign)
  let J := insert r E
  have hOSub : O ⊆ G := Finset.insert_subset hsG ((hFB sign).trans hBG)
  have hJSub : J ⊆ G := Finset.insert_subset hrG hEG
  have hsNot {U : Finset ℕ} (hUB : U ⊆ B) : s ∉ U :=
    fun hs => Finset.disjoint_left.mp hBN (hUB hs) hsN
  have hrNotE : r ∉ E := fun h => Finset.disjoint_left.mp hEN h hrN
  have hOW : Disjoint O W := by
    apply Finset.disjoint_left.mpr
    intro p hpO hpW
    rcases Finset.mem_insert.mp hpO with rfl | hpF'
    · exact hsNot hWB hpW
    · exact Finset.disjoint_left.mp hWDisj hpF' hpW
  have hOWJ : Disjoint (O ∪ W) J := by
    apply Finset.disjoint_left.mpr
    intro p hpL hpJ
    have hpLeft : p = s ∨ p ∈ B := by
      rcases Finset.mem_union.mp hpL with hpO | hpW
      · exact (Finset.mem_insert.mp hpO).elim Or.inl (fun hpF' => Or.inr (hFB sign hpF'))
      · exact Or.inr (hWB hpW)
    rcases hpLeft with rfl | hpB
    · rcases Finset.mem_insert.mp hpJ with heq | hsE
      · exact hrs heq.symm
      · exact Finset.disjoint_left.mp hEN hsE hsN
    · rcases Finset.mem_insert.mp hpJ with rfl | hpE
      · exact Finset.disjoint_left.mp hBN hpB hrN
      · exact Finset.disjoint_left.mp hBE hpB hpE
  have hTotal : (∏ p ∈ O, cf p) * (∏ p ∈ W, cf p) * (∏ p ∈ J, cf p) ≤ 10 ^ 508 := calc
    _ = ∏ p ∈ (O ∪ W) ∪ J, cf p := by rw [Finset.prod_union hOWJ, Finset.prod_union hOW]
    _ ≤ ∏ p ∈ G, cf p := Finset.prod_le_prod_of_subset_of_one_le'
      (Finset.union_subset (Finset.union_subset hOSub (hWB.trans hBG)) hJSub)
      (fun p hp _ => Nat.succ_le_of_lt (hPositive p hp))
    _ ≤ _ := hJoint
  have hOCf : (∏ p ∈ O, cf p) = cf x * cf q * cf s := by
    rw [Finset.prod_insert (hsNot (hFB sign)), hFPair, Finset.prod_pair hqx.symm]
    ring
  have hJCf : (∏ p ∈ J, cf p) = cf y * cf z * cf r := by
    rw [Finset.prod_insert hrNotE, hESet, Finset.prod_pair hzy.symm]
    ring
  rw [hOCf, hJCf] at hTotal
  have hCap : cf y * cf z * cf r ≤ 2 ^ finalElevenCofactorExponent u := by
    by_contra! hAbove
    have hLarge := (final_budget_identity huCases).trans_le
      (Nat.mul_le_mul (Nat.mul_le_mul hOccCost.le hCleanCost.le) hAbove.le)
    exact (by decide +kernel : (10 : ℕ) ^ 508 < 3 * 2 ^ 1686).not_ge (hLarge.trans hTotal)
  have hSmall := core45_nine_small_successor_weight_le_873 h hS hm4 he4 hb hCore hCount hNine
  change (∑ p ∈ S, w p) ≤ 873 at hSmall
  have hSplit := core45_exterior_binary_weight_split h hS hm4 he4 hb hCore
  change m = (∑ p ∈ S, w p) + (G.card - N.card) + (∑ p ∈ N, w p) + 379 at hSplit
  rw [hNine, hTwoN, hNSet, Finset.sum_pair hrs] at hSplit
  exact ⟨r, y, z, cf y, cf z, cf r, (hPrime r (hGP hrG)).1.pos,
    hPositive y hyG, hPositive z hzG, hPositive r hrG, hCap, (by omega), (by omega),
    hjBound hyG, hjBound hzG, heHi, hRaw, hyShape, hzShape, hrShape⟩

#print axioms core45_nine_two_eleven_final_cofactor_data

end OMA.Erdos1052Z11NineTwoElevenFinalCofactorData
