import Erdos1052Z11NineBothSeedsSupplyLarge
import Erdos1052Z11NineJointCofactorData
import Erdos1052Z11NineEarlyCleanPairBudget
import Erdos1052Z11NineTwoElevenGap2722
import Erdos1052Z11NineTwoElevenLowNoCongruence
import Erdos1052Z11NineTwoElevenCleanPairArithmetic
import Erdos1052Z11NineTenLargeElevenCapsAtTwenty
import Erdos1052Z11FarElevenWeightBudget
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineTwoElevenCleanOppositeBlock

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11NineBothSeedsSupplyLarge (core45_nine_two_nonseeds_direct_seed_sources)
open OMA.Erdos1052Z11NineJointCofactorData (core45_nine_joint_cofactor_data)
open OMA.Erdos1052Z11NineEarlyCleanPairBudget (core45_nine_early_clean_pair_budget)
open OMA.Erdos1052Z11NineTwoElevenGap2722 (nine_two_eleven_upper_gap_2722)
open OMA.Erdos1052Z11NineTwoElevenLowNoCongruence (nine_two_eleven_low_no_congruence)
open OMA.Erdos1052Z11NineTwoElevenCleanPairArithmetic (two_eleven_clean_pair_arithmetic)
open OMA.Erdos1052Z11NineCleanSophieBlock (core45_nine_clean_sophie_block_card)
open OMA.Erdos1052Z11NineOneNonseedEarlyBlockData (core45_nine_early_sophie_block_products)
open OMA.Erdos1052Z11Core45BinaryAtTwenty (core45_binary_half_ge_2657)
open OMA.Erdos1052Z11NearNormalizedSophieBlocks (normalized_sophie_blocks_large_product)
open OMA.Erdos1052Z11NineTenLargeElevenCapsAtTwenty (core45_nine_ten_large_eleven_caps_at_twenty)
open OMA.Erdos1052Z11NineTenLargeElevenExponentConstants (nineTenLargeElevenCap)
open OMA.Erdos1052Z11FiveLargeSupportDistribution (large_seed_support_partition)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052Z11FarNineBinaryRemainingWindow (core45_nine_large_seed_support_at_twenty)
open OMA.Erdos1052Z11Core45SixLargeTwoNonseedPrefixBounds (core45_exterior_binary_weight_split)
open OMA.Erdos1052Z11ExteriorBinaryBudget (binary_weight_of_even_seed)
open OMA.Erdos1052Z11FarElevenWeightBudget (core45_eleven_weight_eq)
open OMA.Erdos1052OddIndexPowerDivisibility (pow_add_one_dvd_of_odd_index)
open private plusBlock minusBlock from Erdos1052Z11EarlyBinarySophieComposites
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 17000000
set_option exponentiation.threshold 5000

/-- In the two-eleven, two-nonseed allocation, the Sophie block opposite
the unique binary source has at least three prime factors. -/
theorem core45_nine_two_eleven_clean_opposite_block_ge_three {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
    let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    let C (p : ℕ) := G.filter (fun q => q ∣ p + 1)
    let Q (sign : Bool) := if sign then plusBlock (m / 2) else minusBlock (m / 2)
    T.card ≤ 20 → G.card = 9 → E.card = 2 → N.card = 2 →
      ∀ x ∈ B, (C x).Nonempty → ∀ sign : Bool, x ∈ (Q sign).primeFactors →
        3 ≤ (Q (!sign)).primeFactors.card := by
  intro P T G m e B E N C Q hCount hNine hTwoE hTwoN x hxB hxC sign hxF
  let u := m / 2
  let F (tag : Bool) := (Q tag).primeFactors
  let W := F (!sign)
  let w (p : ℕ) := padicValNat 2 (p + 1)
  let j (p : ℕ) := padicValNat 11 (p + 1)
  let Y := (1 + 11 ^ e) / 122
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  change x ∈ F sign at hxF
  change 3 ≤ W.card
  obtain ⟨x₀, hx₀B, y, hyE, r, s, hN, hrs, hxy, hEdges, _, _, hwLo⟩ :=
    core45_nine_two_nonseeds_direct_seed_sources h hS hm4 he4 hb hCore hCount hNine hTwoN
  change y ∈ E at hyE
  change N = {r,s} at hN
  change ∀ p ∈ G, C p = if p = x₀ then {s} else if p = y then {r} else ∅ at hEdges
  have hGP : G ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hBG : B ⊆ G := Finset.filter_subset _ _
  have hEG : E ⊆ G := Finset.filter_subset _ _
  obtain ⟨hPrime, hBalance, _⟩ := balance_of_n_with_core h hS hb hCore
  have hLarge (p : ℕ) (hp : p ∈ G) : 122 < p :=
    (by decide : (122 : ℕ) ≤ 10 ^ 45).trans_lt (Finset.mem_filter.mp hp).2
  have hCoprime := (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).2
  obtain ⟨_, hBE, hBN, hEN⟩ := large_seed_support_partition
    (fun p hp => (hPrime p (hGP hp)).1) hLarge hm4 he4 hCoprime
  change Disjoint B E at hBE
  change Disjoint B N at hBN
  change Disjoint E N at hEN
  have hBNotY {p : ℕ} (hp : p ∈ B) : p ≠ y := fun heq =>
    Finset.disjoint_left.mp hBE hp (heq.symm ▸ hyE)
  have hxEq : x = x₀ := by
    by_contra hNe
    rw [hEdges x (hBG hxB), if_neg hNe, if_neg (hBNotY hxB)] at hxC
    exact Finset.not_nonempty_empty hxC
  subst x
  have huLo : 2657 ≤ u := core45_binary_half_ge_2657 h hS hm4 he4 hb hCore
  have huOdd : Odd u := Nat.odd_iff.mpr (by dsimp only [u]; omega)
  have huEnough : 2503 ≤ u := by omega
  obtain ⟨hDisj, hUnion, _, _⟩ :=
    core45_nine_early_sophie_block_products h hS hm4 he4 hb hCore hCount hNine huEnough
  change Disjoint (F true) (F false) at hDisj
  change F true ∪ F false = B at hUnion
  have hFB (tag : Bool) : F tag ⊆ B := by
    cases tag
    · exact hUnion ▸ Finset.subset_union_right
    · exact hUnion ▸ Finset.subset_union_left
  have hWB : W ⊆ B := hFB (!sign)
  have hWDisj : Disjoint (F sign) W := by
    cases sign
    · exact hDisj.symm
    · exact hDisj
  have hWEmpty (p : ℕ) (hp : p ∈ W) : C p = ∅ := by
    have hpB := hWB hp
    have hpX : p ≠ x₀ := fun heq => Finset.disjoint_left.mp hWDisj hxF (heq ▸ hp)
    rw [hEdges p (hBG hpB), if_neg hpX, if_neg (hBNotY hpB)]
  by_cases hmHigh : 8314 ≤ m
  · apply core45_nine_clean_sophie_block_card h hS hm4 he4 hb hCore (!sign) hCount hNine hmHigh
    intro p hpB hpQ q hqG hd
    obtain ⟨_, hPlus, hMinus⟩ := normalized_sophie_blocks_large_product huOdd huEnough
    have hQPos (tag : Bool) : Q tag ≠ 0 := by
      cases tag
      · exact (Nat.zero_lt_of_lt hMinus).ne'
      · exact (Nat.zero_lt_of_lt hPlus).ne'
    have hpW : p ∈ W := Nat.mem_primeFactors.mpr
      ⟨(hPrime p (hGP (hBG hpB))).1, hpQ, hQPos (!sign)⟩
    have hqC : q ∈ C p := Finset.mem_filter.mpr ⟨hqG, hd⟩
    rw [hWEmpty p hpW] at hqC
    exact Finset.notMem_empty q hqC
  have huHi : u ≤ 4156 := by dsimp only [u]; omega
  by_contra! hWCard
  obtain ⟨cf, hPositive, hJoint, hShape⟩ :=
    core45_nine_joint_cofactor_data h hS hm4 he4 hb hCore hCount hNine
  change ∀ p ∈ G, p + 1 = 2 ^ w p * 11 ^ j p * cf p * ∏ q ∈ C p, q at hShape
  have hWForm (p : ℕ) (hp : p ∈ W) : p + 1 = 2 * 11 ^ j p * cf p := by
    have hpB := hWB hp
    have hpRaw : p ∣ 2 ^ m + 1 :=
      (Finset.mem_filter.mp hpB).2.trans (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4))
    obtain ⟨hpPrime, hpTwo⟩ := hPrime p (hGP (hBG hpB))
    have hwOne : w p = 1 := binary_weight_of_even_seed hpPrime hpTwo (by omega) hpRaw
    simpa only [hwOne, hWEmpty p hp, Finset.prod_empty, pow_one, mul_one] using
      hShape p (hBG hpB)
  have hRest := (core45_nine_early_clean_pair_budget (cf := cf) h hS hm4 he4 hb hCore
    (!sign) hCount hNine huLo huHi hPositive hJoint hWForm (show W.card ≤ 2 by omega)).1
  change (∏ p ∈ G \ W, cf p) ≤ 2 ^ 638 at hRest
  have hrN : r ∈ N := hN.symm ▸ Finset.mem_insert_self _ _
  have hrG : r ∈ G := Finset.mem_of_mem_filter _ hrN
  have hyG := hEG hyE
  have hEraseCard : (E.erase y).card = 1 := by
    rw [Finset.card_erase_of_mem hyE, hTwoE]
  obtain ⟨z, hErase⟩ := Finset.card_eq_one.mp hEraseCard
  have hzErase : z ∈ E.erase y := hErase.symm ▸ Finset.mem_singleton_self _
  obtain ⟨hzy, hzE⟩ := Finset.mem_erase.mp hzErase
  have hyz := hzy.symm
  have hzG := hEG hzE
  have hESet : E = {y,z} := by rw [← Finset.insert_erase hyE, hErase]
  have hyr : y ≠ r := fun heq => Finset.disjoint_left.mp hEN hyE (heq.symm ▸ hrN)
  have hzr : z ≠ r := fun heq => Finset.disjoint_left.mp hEN hzE (heq.symm ▸ hrN)
  have hYRest {p : ℕ} (hp : p ∈ E) : p ∈ G \ W :=
    Finset.mem_sdiff.mpr ⟨hEG hp, fun hW => Finset.disjoint_left.mp hBE (hWB hW) hp⟩
  have hrRest : r ∈ G \ W :=
    Finset.mem_sdiff.mpr ⟨hrG, fun hW => Finset.disjoint_left.mp hBN (hWB hW) hrN⟩
  have hISub : ({y,z,r} : Finset ℕ) ⊆ G \ W :=
    Finset.insert_subset (hYRest hyE)
      (Finset.insert_subset (hYRest hzE) (Finset.singleton_subset_iff.mpr hrRest))
  have hCap : cf y * cf z * cf r ≤ 2 ^ 638 := calc
    _ = ∏ p ∈ ({y,z,r} : Finset ℕ), cf p := by
      rw [Finset.prod_insert (show y ∉ ({z,r} : Finset ℕ) by simp [hyz, hyr]),
        Finset.prod_pair hzr, Nat.mul_assoc]
    _ ≤ ∏ p ∈ G \ W, cf p :=
      Finset.prod_le_prod_of_subset_of_one_le' hISub
        (fun p hp _ => Nat.succ_le_of_lt (hPositive p (Finset.mem_sdiff.mp hp).1))
    _ ≤ _ := hRest
  have h122 : (122 : ℕ) ∣ 1 + 11 ^ e := by
    rw [Nat.add_comm 1]
    exact (by decide : 122 ∣ (11 : ℕ) ^ (2 * 1) + 1).trans
      (pow_add_one_dvd_of_odd_index he4 (by decide : Odd 1) (one_dvd _))
  have hYRaw : 122 * Y = 1 + 11 ^ e := Nat.mul_div_cancel' h122
  have hEProd : (∏ p ∈ E, p) = Y :=
    (core45_nine_large_seed_support_at_twenty h hS hm4 he4 hb hCore hCount hNine).2
  rw [hESet, Finset.prod_pair hyz] at hEProd
  have hRaw : 122 * (y * z) = 1 + 11 ^ e := by rw [hEProd, hYRaw]
  have hwE {p : ℕ} (hp : p ∈ E) : w p = 1 := by
    have hpD : p ∣ 1 + 11 ^ e :=
      (Finset.mem_filter.mp hp).2.trans (Nat.div_dvd_of_dvd h122)
    obtain ⟨hpPrime, hpTwo⟩ := hPrime p (hGP (hEG hp))
    exact binary_weight_of_even_seed (a := 11) (j := e) hpPrime hpTwo (by omega)
      (by simpa only [Nat.add_comm] using hpD)
  have hyChild : C y = {r} := by
    rw [hEdges y hyG, if_neg hxy.symm, if_pos rfl]
  have hzNotX : z ≠ x₀ := fun heq =>
    Finset.disjoint_left.mp hBE hx₀B (heq ▸ hzE)
  have hrNotX : r ≠ x₀ := fun heq =>
    Finset.disjoint_left.mp hBN hx₀B (heq ▸ hrN)
  have hzChild : C z = ∅ := by rw [hEdges z hzG, if_neg hzNotX, if_neg hzy]
  have hrChild : C r = ∅ := by rw [hEdges r hrG, if_neg hrNotX, if_neg hyr.symm]
  have hySucc : y + 1 = 2 * 11 ^ j y * cf y * r := by
    simpa only [hwE hyE, pow_one, hyChild, Finset.prod_singleton] using hShape y hyG
  have hzSucc : z + 1 = 2 * 11 ^ j z * cf z := by
    simpa only [hwE hzE, pow_one, hzChild, Finset.prod_empty, mul_one] using hShape z hzG
  have hrSucc : r + 1 = 2 ^ w r * 11 ^ j r * cf r := by
    simpa only [hrChild, Finset.prod_empty, mul_one] using hShape r hrG
  have heWeight : e = ∑ p ∈ P, j p := core45_eleven_weight_eq hPrime hBalance hm4 he4
  have hjCap {p : ℕ} (hp : p ∈ G) : j p ≤ e := by
    rw [heWeight]
    exact Finset.single_le_sum (f := j) (fun _ _ => Nat.zero_le _) (hGP hp)
  have hmSplit := core45_exterior_binary_weight_split h hS hm4 he4 hb hCore
  change m = (∑ p ∈ T.filter (fun p => p ≤ 10 ^ 45), w p) +
    (G.card - N.card) + (∑ p ∈ N, w p) + 379 at hmSplit
  have hwLe : w r ≤ ∑ p ∈ N, w p :=
    Finset.single_le_sum (f := w) (fun _ _ => Nat.zero_le _) hrN
  have hwHi : w r ≤ 8313 := by omega
  obtain ⟨_, _, _, heBound, _⟩ := core45_nine_ten_large_eleven_caps_at_twenty
    h hS hm4 he4 hb hCore hCount hNine.ge
  change e ≤ nineTenLargeElevenCap true G.card E.card at heBound
  rw [hNine, hTwoE] at heBound
  have heHi : e ≤ 379078 := heBound
  exact two_eleven_clean_pair_arithmetic (hPrime r (hGP hrG)).1.pos
    (hPositive y hyG) (hPositive z hzG) (hPositive r hrG) hCap hwLo hwHi
    (hjCap hyG) (hjCap hzG) rfl hRaw hySucc hzSucc hrSucc
    (nine_two_eleven_upper_gap_2722 heHi he4) nine_two_eleven_low_no_congruence

#print axioms core45_nine_two_eleven_clean_opposite_block_ge_three

end OMA.Erdos1052Z11NineTwoElevenCleanOppositeBlock
