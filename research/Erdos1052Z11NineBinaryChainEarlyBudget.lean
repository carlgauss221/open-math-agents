import Erdos1052Z11NineEarlySophiePairs
import Erdos1052Z11NineOneNonseedEarlyBlockData
import Erdos1052Z11NineThreeElevenEarlyCleanPairCost
import Erdos1052Z11NineSophieLowElevenFactor
import Erdos1052Z11FiveLargeSupportDistribution
import Erdos1052Z11ExteriorSeedFactors
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineBinaryChainEarlyBudget

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11FiveLargeSupportDistribution (large_seed_support_partition)
open OMA.Erdos1052Z11NestedSophieDivisibility (sophiePlus sophieMinus)
open OMA.Erdos1052Z11NineEarlySophiePairs (core45_nine_early_sophie_pairs)
open OMA.Erdos1052Z11NineOneNonseedEarlyBlockData (core45_nine_early_sophie_block_products)
open OMA.Erdos1052Z11NineSophieLowElevenFactor (raw_sophie_block_scale)
open OMA.Erdos1052Z11NineThreeElevenEarlyCleanPairCost (core45_nine_three_eleven_early_clean_pair_budget)
open private plusBlock minusBlock from Erdos1052Z11EarlyBinarySophieComposites

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 15000000

/-- In the early binary window the unique binary supplier has a large
companion in its Sophie block. The clean block bounds the three eleven-side
cofactors. -/
theorem core45_nine_unique_binary_early_companion_and_budget
    {n b x y z r : ℕ} {cf : ℕ → ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let u := m / 2
    let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
    let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    let C (p : ℕ) := G.filter (fun q => q ∣ p + 1)
    let w (p : ℕ) := padicValNat 2 (p + 1)
    let j (p : ℕ) := padicValNat 11 (p + 1)
    T.card ≤ 20 → G.card = 9 → B.card = 4 → m < 8314 →
    x ∈ B → y ∈ E → z ∈ E → y ≠ z → r ∈ N →
    (∀ p ∈ B, p ≠ x → C p = ∅) →
    (∀ p ∈ G, 0 < cf p) → (∏ p ∈ G, cf p) ≤ 10 ^ 508 →
    (∀ p ∈ B, w p = 1) →
    (∀ p ∈ G, p + 1 = 2 ^ w p * 11 ^ j p * cf p * ∏ q ∈ C p, q) →
    2657 ≤ u ∧ u ≤ 4153 ∧ (u ≤ 2699 ∨ 2897 ≤ u) ∧
      ∃ (sign : Bool) (q : ℕ), 10 ^ 45 < q ∧
        x * q ≤ (if sign then sophiePlus u else sophieMinus u) ∧
        cf y * cf z * cf r ≤ 2 ^ (if u ≤ 2699 then 375 else 253) := by
  intro P T G m e u B E N C w j hCount hNine hFourB hmShort hxB hyE hzE hyz hrN
    hOther hPositive hJoint hwBinary hShape
  let Q (sign : Bool) := if sign then plusBlock u else minusBlock u
  let F (sign : Bool) := (Q sign).primeFactors
  change m % 4 = 2 at hm4
  have huOdd : Odd u := Nat.odd_iff.mpr (by dsimp only [u]; omega)
  obtain ⟨huLo, huHi, huRange, huMem, hDisj, hUnion, hCardTwo, _⟩ :=
    core45_nine_early_sophie_pairs h hS hm4 he4 hb hCore hCount hNine hFourB hmShort
  change F true ∪ F false = B at hUnion
  change Disjoint (F true) (F false) at hDisj
  change ∀ sign, (F sign).card = 2 at hCardTwo
  obtain ⟨_, _, hPlus, hMinus⟩ :=
    core45_nine_early_sophie_block_products h hS hm4 he4 hb hCore hCount hNine
      (show 2503 ≤ u by omega)
  have hQProd (sign : Bool) : (∏ p ∈ F sign, p) = Q sign := by
    cases sign
    · exact hMinus
    · exact hPlus
  have hFB (sign : Bool) : F sign ⊆ B := by
    cases sign
    · exact hUnion ▸ Finset.subset_union_right
    · exact hUnion ▸ Finset.subset_union_left
  have hBG : B ⊆ G := Finset.filter_subset _ _
  obtain ⟨sign, hxF⟩ : ∃ sign : Bool, x ∈ F sign := by
    rw [← hUnion] at hxB
    exact (Finset.mem_union.mp hxB).elim (fun hx => ⟨true, hx⟩) (fun hx => ⟨false, hx⟩)
  have hEraseCard : ((F sign).erase x).card = 1 := by
    rw [Finset.card_erase_of_mem hxF, hCardTwo sign]
  obtain ⟨q, hErase⟩ := Finset.card_eq_one.mp hEraseCard
  have hqErase : q ∈ (F sign).erase x := hErase.symm ▸ Finset.mem_singleton_self _
  obtain ⟨hqx, hqF⟩ := Finset.mem_erase.mp hqErase
  have hPair : F sign = {x, q} := by rw [← Finset.insert_erase hxF, hErase]
  have hQ : Q sign = x * q := by rw [← hQProd sign, hPair, Finset.prod_pair hqx.symm]
  have hqLarge : 10 ^ 45 < q := (Finset.mem_filter.mp (hBG (hFB sign hqF))).2
  obtain ⟨c, hc, hRaw⟩ := raw_sophie_block_scale huOdd sign
  change (if sign then sophiePlus u else sophieMinus u) = c * Q sign at hRaw
  have hRawBound : x * q ≤ (if sign then sophiePlus u else sophieMinus u) := by
    rw [hRaw, hQ]
    exact Nat.le_mul_of_pos_left _ (by omega)
  let W := F (!sign)
  have hWB : W ⊆ B := hFB (!sign)
  have hWDisj : Disjoint (F sign) W := by
    cases sign
    · exact hDisj.symm
    · exact hDisj
  have hClean (p : ℕ) (hp : p ∈ W) : p + 1 = 2 * 11 ^ j p * cf p := by
    have hpB := hWB hp
    have hpx : p ≠ x := fun heq => Finset.disjoint_left.mp hWDisj hxF (heq ▸ hp)
    simpa only [hwBinary p hpB, pow_one, hOther p hpB hpx, Finset.prod_empty, mul_one]
      using hShape p (hBG hpB)
  have hRest := core45_nine_three_eleven_early_clean_pair_budget (cf := cf)
    h hS hm4 he4 hb hCore (!sign) hCount hNine huLo (huHi.trans (by decide)) huMem
    hPositive hJoint hClean (hCardTwo (!sign))
  change (∏ p ∈ G \ W, cf p) ≤ 2 ^ (if u ≤ 2699 then 375 else 253) at hRest
  have hGP : G ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hCoprime := (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).2
  obtain ⟨_, hBE, hBN, hEN⟩ := large_seed_support_partition
    (fun p hp => Nat.prime_of_mem_primeFactors
      (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ (hGP hp))))
    (fun p hp => (by decide : (122 : ℕ) ≤ 10 ^ 45).trans_lt (Finset.mem_filter.mp hp).2)
    hm4 he4 hCoprime
  change Disjoint B E at hBE
  change Disjoint B N at hBN
  change Disjoint E N at hEN
  have hElevenOutside {p : ℕ} (hp : p ∈ E) : p ∈ G \ W :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_of_mem_filter _ hp,
      fun hpW => Finset.disjoint_left.mp hBE (hWB hpW) hp⟩
  have hrOutside : r ∈ G \ W :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_of_mem_filter _ hrN,
      fun hrW => Finset.disjoint_left.mp hBN (hWB hrW) hrN⟩
  have hSub : ({y, z, r} : Finset ℕ) ⊆ G \ W :=
    Finset.insert_subset (hElevenOutside hyE)
      (Finset.insert_subset (hElevenOutside hzE) (Finset.singleton_subset_iff.mpr hrOutside))
  have hyr : y ≠ r := fun heq => Finset.disjoint_left.mp hEN hyE (heq ▸ hrN)
  have hzr : z ≠ r := fun heq => Finset.disjoint_left.mp hEN hzE (heq ▸ hrN)
  have hCap : cf y * cf z * cf r ≤ 2 ^ (if u ≤ 2699 then 375 else 253) := calc
    _ = ∏ p ∈ ({y, z, r} : Finset ℕ), cf p := by
      rw [Finset.prod_insert (show y ∉ ({z, r} : Finset ℕ) by simp [hyz, hyr]),
        Finset.prod_pair hzr, Nat.mul_assoc]
    _ ≤ ∏ p ∈ G \ W, cf p := Finset.prod_le_prod_of_subset_of_one_le' hSub
      (fun p hp _ => Nat.succ_le_of_lt (hPositive p (Finset.mem_sdiff.mp hp).1))
    _ ≤ _ := hRest
  exact ⟨huLo, huHi, huRange, sign, q, hqLarge, hRawBound, hCap⟩

#print axioms core45_nine_unique_binary_early_companion_and_budget

end OMA.Erdos1052Z11NineBinaryChainEarlyBudget
