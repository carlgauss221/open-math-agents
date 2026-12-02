import Erdos1052Z11NineTwoElevenSophiePairTriple
import Erdos1052Z11NineTwoElevenShortBinaryIndex
import Erdos1052Z11NineTwoElevenCleanTripleBudget
import Erdos1052Z11NineTwoElevenJointSuccessorData
import Erdos1052Z11NineTwoElevenGap3721
import Erdos1052Z11NineTwoElevenMidNoCongruence
import Erdos1052Z11NineTwoElevenCleanTripleArithmetic
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineTwoElevenCleanTripleCut

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11NineTwoElevenSophiePairTriple (core45_nine_two_eleven_sophie_pair_triple)
open OMA.Erdos1052Z11NineTwoElevenShortBinaryIndex (nine_two_eleven_short_index_mem)
open OMA.Erdos1052Z11NineTwoElevenCleanTripleBudget
  (nineTwoElevenShortIndices core45_nine_two_eleven_clean_triple_cofactor_gt)
open OMA.Erdos1052Z11NineTwoElevenJointSuccessorData (core45_nine_two_eleven_joint_successor_data)
open OMA.Erdos1052Z11NineTwoElevenGap3721 (nine_two_eleven_upper_gap_3721)
open OMA.Erdos1052Z11NineTwoElevenMidNoCongruence (nine_two_eleven_mid_no_congruence)
open OMA.Erdos1052Z11NineTwoElevenCleanTripleArithmetic (two_eleven_clean_triple_arithmetic)
open OMA.Erdos1052Z11NineTwoElevenTwoNonseedsHighExcluded
  (core45_nine_two_eleven_two_nonseeds_m_lt_11322)
open OMA.Erdos1052Z11NineExtendedBinaryRemainingWindow (core45_nine_binary_half_in_extended_window)
open OMA.Erdos1052Z11BinaryHalfModEight (core45_binary_half_mod_eight_one_or_three)
open OMA.Erdos1052Z11Core45BinaryAtTwenty (core45_binary_half_ge_2657)
open OMA.Erdos1052Z11NineOneNonseedEarlyBlockData (core45_nine_early_sophie_block_products)
open OMA.Erdos1052Z11FiveLargeSupportDistribution (large_seed_support_partition)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052Z11ExteriorBinaryBudget (binary_weight_of_even_seed)
open private plusBlock minusBlock from Erdos1052Z11EarlyBinarySophieComposites
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 6000

/-- With two large eleven factors and two large nonseeds, the clean Sophie
triple forces the binary valuation to be at most 6514. -/
theorem core45_nine_two_eleven_two_nonseeds_m_le_6514 {n b : ℕ}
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
    T.card ≤ 20 → G.card = 9 → E.card = 2 → N.card = 2 → m ≤ 6514 := by
  intro P T G m e E N hCount hNine hTwoE hTwoN
  let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
  let C (p : ℕ) := G.filter (fun q => q ∣ p + 1)
  let w (p : ℕ) := padicValNat 2 (p + 1)
  let j (p : ℕ) := padicValNat 11 (p + 1)
  let u := m / 2
  let Q (sign : Bool) := if sign then plusBlock u else minusBlock u
  let F (sign : Bool) := (Q sign).primeFactors
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  have hmHi : m < 11322 :=
    core45_nine_two_eleven_two_nonseeds_m_lt_11322 h hS hm4 he4 hb hCore
      hCount hNine hTwoE hTwoN
  have huLo : 2657 ≤ u := core45_binary_half_ge_2657 h hS hm4 he4 hb hCore
  have huHi : u ≤ 5659 := by dsimp only [u]; omega
  have huMod : u % 8 = 1 ∨ u % 8 = 3 :=
    core45_binary_half_mod_eight_one_or_three h hS hm4 he4 hb hCore
  have huIndex := core45_nine_binary_half_in_extended_window h hS hm4 he4 hb hCore hCount hNine
  have huMem : u ∈ nineTwoElevenShortIndices :=
    nine_two_eleven_short_index_mem huIndex huLo huHi huMod
  have huCases := (by decide +kernel : ∀ t ∈ nineTwoElevenShortIndices,
    t ≤ 3257 ∨ 3323 ≤ t) u huMem
  rcases huCases with huLast | huHigh
  · dsimp only [u] at huLast
    omega
  exfalso
  have hmLo : 6646 ≤ m := by dsimp only [u] at huHigh; omega
  obtain ⟨x, y, z, r, cf, hxB, _, hyE, hzE, hrN, hyz, hPositive, hJoint, hShape,
      hOther, hBinary, hwLe, hje, hke, heHi, hRaw, hySucc, hzSucc, hrSucc⟩ :=
    core45_nine_two_eleven_joint_successor_data h hS hm4 he4 hb hCore
      hCount hNine hTwoE hTwoN
  change x ∈ B at hxB
  change y ∈ E at hyE
  change z ∈ E at hzE
  change r ∈ N at hrN
  change ∀ p ∈ B, p ≠ x → C p = ∅ at hOther
  change ∀ p ∈ G, p + 1 = 2 ^ w p * 11 ^ j p * cf p * ∏ q ∈ C p, q at hShape
  change m ≤ 1264 + m / 4 + w r at hBinary
  change w r ≤ m at hwLe
  obtain ⟨p, hpB, hpC, sign, hpF, _, hTriple⟩ :=
    core45_nine_two_eleven_sophie_pair_triple h hS hm4 he4 hb hCore hCount hNine hTwoE hTwoN
  change p ∈ B at hpB
  change (C p).Nonempty at hpC
  change p ∈ F sign at hpF
  let W := F (!sign)
  change W.card = 3 at hTriple
  have hpEq : p = x := by
    by_contra hNe
    rw [hOther p hpB hNe] at hpC
    exact Finset.not_nonempty_empty hpC
  subst p
  obtain ⟨hDisj, hUnion, _, _⟩ :=
    core45_nine_early_sophie_block_products h hS hm4 he4 hb hCore hCount hNine
      (show 2503 ≤ u by omega)
  change Disjoint (F true) (F false) at hDisj
  change F true ∪ F false = B at hUnion
  have hWB : W ⊆ B := by
    cases sign
    · exact hUnion ▸ Finset.subset_union_left
    · exact hUnion ▸ Finset.subset_union_right
  have hWDisj : Disjoint (F sign) W := by
    cases sign
    · exact hDisj.symm
    · exact hDisj
  have hBG : B ⊆ G := Finset.filter_subset _ _
  have hWG : W ⊆ G := hWB.trans hBG
  have hEG : E ⊆ G := Finset.filter_subset _ _
  have hGP : G ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  obtain ⟨hPrime, _, _⟩ := balance_of_n_with_core h hS hb hCore
  have hWForm (p : ℕ) (hp : p ∈ W) : p + 1 = 2 * 11 ^ j p * cf p := by
    have hpB := hWB hp
    have hpX : p ≠ x := fun heq => Finset.disjoint_left.mp hWDisj hpF (heq ▸ hp)
    have hpRaw : p ∣ 2 ^ m + 1 :=
      (Finset.mem_filter.mp hpB).2.trans (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4))
    obtain ⟨hpPrime, hpTwo⟩ := hPrime p (hGP (hWG hp))
    have hwOne : w p = 1 := binary_weight_of_even_seed hpPrime hpTwo (by omega) hpRaw
    simpa only [hwOne, hOther p hpB hpX, Finset.prod_empty, pow_one, mul_one] using
      hShape p (hWG hp)
  have hTripleCost :=
    core45_nine_two_eleven_clean_triple_cofactor_gt (cf := cf) h hS hm4 he4 hb hCore
      (!sign) hCount hNine huMem huHigh hTriple hWForm
  change (2 : ℕ) ^ 814 < ∏ p ∈ W, cf p at hTripleCost
  have hRest : (∏ p ∈ G \ W, cf p) ≤ 2 ^ 874 := by
    by_contra! hAbove
    have hTooBig : (2 : ℕ) ^ 1688 < ∏ p ∈ G, cf p := calc
      _ = 2 ^ 874 * 2 ^ 814 := (pow_add (2 : ℕ) 874 814).symm
      _ < (∏ p ∈ G \ W, cf p) * 2 ^ 814 := Nat.mul_lt_mul_of_pos_right hAbove (by decide)
      _ ≤ (∏ p ∈ G \ W, cf p) * ∏ p ∈ W, cf p :=
        Nat.mul_le_mul_left _ hTripleCost.le
      _ = _ := Finset.prod_sdiff hWG
    exact hTooBig.not_ge (hJoint.trans (by decide +kernel : (10 : ℕ) ^ 508 ≤ 2 ^ 1688))
  have hLarge (p : ℕ) (hp : p ∈ G) : 122 < p :=
    (by decide : (122 : ℕ) ≤ 10 ^ 45).trans_lt (Finset.mem_filter.mp hp).2
  have hCoprime := (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).2
  obtain ⟨_, hBE, hBN, hEN⟩ := large_seed_support_partition
    (fun p hp => (hPrime p (hGP hp)).1) hLarge hm4 he4 hCoprime
  change Disjoint B E at hBE
  change Disjoint B N at hBN
  change Disjoint E N at hEN
  have hyG := hEG hyE
  have hzG := hEG hzE
  have hrG : r ∈ G := Finset.mem_of_mem_filter _ hrN
  have hyr : y ≠ r := fun heq => Finset.disjoint_left.mp hEN hyE (heq.symm ▸ hrN)
  have hzr : z ≠ r := fun heq => Finset.disjoint_left.mp hEN hzE (heq.symm ▸ hrN)
  have hERest {p : ℕ} (hp : p ∈ E) : p ∈ G \ W :=
    Finset.mem_sdiff.mpr ⟨hEG hp, fun hW => Finset.disjoint_left.mp hBE (hWB hW) hp⟩
  have hrRest : r ∈ G \ W :=
    Finset.mem_sdiff.mpr ⟨hrG, fun hW => Finset.disjoint_left.mp hBN (hWB hW) hrN⟩
  have hSubset : ({y,z,r} : Finset ℕ) ⊆ G \ W :=
    Finset.insert_subset (hERest hyE)
      (Finset.insert_subset (hERest hzE) (Finset.singleton_subset_iff.mpr hrRest))
  have hCap : cf y * cf z * cf r ≤ 2 ^ 874 := calc
    _ = ∏ p ∈ ({y,z,r} : Finset ℕ), cf p := by
      rw [Finset.prod_insert (show y ∉ ({z,r} : Finset ℕ) by simp [hyz, hyr]),
        Finset.prod_pair hzr, Nat.mul_assoc]
    _ ≤ ∏ p ∈ G \ W, cf p :=
      Finset.prod_le_prod_of_subset_of_one_le' hSubset
        (fun p hp _ => Nat.succ_le_of_lt (hPositive p (Finset.mem_sdiff.mp hp).1))
    _ ≤ _ := hRest
  have hwLo : 3721 ≤ w r := by omega
  have hwHi : w r ≤ 11318 := by omega
  exact two_eleven_clean_triple_arithmetic (hPrime r (hGP hrG)).1.pos
    (hPositive y hyG) (hPositive z hzG) (hPositive r hrG) hCap hwLo hwHi
    hje hke rfl heHi he4 hRaw hySucc hzSucc hrSucc
    (nine_two_eleven_upper_gap_3721 heHi he4) nine_two_eleven_mid_no_congruence

#print axioms core45_nine_two_eleven_two_nonseeds_m_le_6514

end OMA.Erdos1052Z11NineTwoElevenCleanTripleCut
