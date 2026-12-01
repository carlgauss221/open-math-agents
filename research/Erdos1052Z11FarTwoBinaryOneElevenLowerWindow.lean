import Erdos1052Z11FarBinarySupplyOutsidePrefix
import Erdos1052Z11FarLowerBinaryFloor
import Erdos1052Z11FarThreeNonseedWeightBudget
import Erdos1052Z11FarShortElevenRefinement
import Erdos1052Z11FarHighBinaryClosure
import Erdos1052Z11FarHeavyThirdNonseed
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarTwoBinaryOneElevenLowerWindow

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarBinarySupplyOutsidePrefix (core45_far_two_binary_supply_outside_prefix)
open OMA.Erdos1052Z11FarLowerBinaryFloor (core45_binary_seeds_gt_of_small_seed_product)
open OMA.Erdos1052Z11FarSevenLargeAndElevenSmall (core45_far_seven_large_and_eleven_small)
open OMA.Erdos1052Z11FarEighteenDenominatorModel (core45_far_eighteen_denominator_model)
open OMA.Erdos1052Z11MixedDenominatorGap (exists_mixed_denominator_prefix)
open OMA.Erdos1052Z11FarSmallSeedSupport (core45_far_small_seed_support_le_two)
open OMA.Erdos1052Z11FarSingleLargeElevenWeight (core45_far_single_large_eleven_cofactor)
open OMA.Erdos1052Z11FarThreeNonseedWeightBudget (core45_far_binary_weight_after_large_nonseeds)
open OMA.Erdos1052Z11FarHeavyThirdNonseed (binary_successor_weight_le_of_binary_supplier)
open OMA.Erdos1052Z11FarShortElevenRefinement (core45_far_short_eleven_refinement_of_exp_bound)
open OMA.Erdos1052Z11FarHighBinaryClosure (core45_far_no_single_large_eleven_of_refined_half)
open OMA.Erdos1052Z11ShortDivisorOfCompositeEleven (core45_short_divisor_of_composite_eleven)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11FiveLargeSupportDistribution (large_seed_support_partition)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private W from Erdos1052Z11Without240283
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private supported_eleven from Erdos1052Z11UniqueSource862117

set_option maxRecDepth 19500
set_option maxHeartbeats 11000000
set_option exponentiation.threshold 21000

/-- With two large binary factors and one large eleven factor, the
three-denominator prefix forces the short eleven-exponent window. -/
theorem core45_far_e_lt_1919_of_two_binary_one_eleven_at_16694 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
    let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
    T.card ≤ 18 → 16694 ≤ m → B.card = 2 → E.card = 1 → e < 1919 := by
  intro P T G m e B E hCount hm hB hE
  by_contra! he
  let C := coreWith2179742219647188991 b
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let X := (2 ^ m + 1) / 5
  let Y := (1 + 11 ^ e) / 122
  let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
  let w (p : ℕ) := padicValNat 2 (p + 1)
  let L := (10 : ℕ) ^ 1928
  change m % 4 = 2 at hm4
  obtain ⟨hP, hBalance, _⟩ := balance_of_n_with_core h hS hb hCore
  have hGP : G ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hPrimeG (p : ℕ) (hp : p ∈ G) : p.Prime := (hP p (hGP hp)).1
  have hBig (p : ℕ) (hp : p ∈ G) : 122 < p :=
    (by decide : (122 : ℕ) ≤ 10 ^ 45).trans_lt (Finset.mem_filter.mp hp).2
  have hCoprime : X.Coprime Y := (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).2
  obtain ⟨hPart, hBE, hBN, hEN⟩ := large_seed_support_partition hPrimeG hBig hm4 he4 hCoprime
  change G = (B ∪ E) ∪ N at hPart
  have hG : G.card = 7 :=
    (core45_far_seven_large_and_eleven_small h hS hm4 he4 hb hCore hAbsent hCount).2.1
  have hCard := congrArg Finset.card hPart
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hBN, hEN⟩),
    Finset.card_union_of_disjoint hBE] at hCard
  change G.card = B.card + E.card + N.card at hCard
  have hN : N.card = 4 := by omega
  have hK := (core45_far_small_seed_support_le_two h hS hm4 he4 hb hCore hAbsent hCount).2.1
  have hBFloor : ∀ p ∈ B, L < p :=
    core45_binary_seeds_gt_of_small_seed_product h hS hm4 he4 hb hCore hCount hK hB
      (by omega) (by positivity)
      ((by decide +kernel : 5 * (10 ^ 68 * L) < (2 : ℕ) ^ 8346).trans_le
        (Nat.pow_le_pow_right Nat.zero_lt_two (by omega)))
  obtain ⟨y, hESingle⟩ := Finset.card_eq_one.mp hE
  have hyE : y ∈ E := hESingle.symm ▸ Finset.mem_singleton_self y
  have hElevenFloor : 122 * 10 ^ 68 * L < 1 + 11 ^ e :=
    (by decide +kernel : (122 : ℕ) * 10 ^ 68 * L < 1 + 11 ^ 1919).trans_le
      (Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) he) 1)
  obtain ⟨_, hCo, _, hRaw, _⟩ :=
    core45_far_single_large_eleven_cofactor h hS hm4 he4 hb hCore hAbsent hCount hE hyE
  have hyBig : L < y := by
    by_contra! hy
    exact hElevenFloor.not_ge (hRaw.trans_le (Nat.mul_le_mul (Nat.mul_le_mul_left 122 hCo) hy))
  have hmBig : L < (2 : ℕ) ^ m :=
    (by decide +kernel : L < (2 : ℕ) ^ 6405).trans_le
      (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))
  have heBig : L < (11 : ℕ) ^ e :=
    (by decide +kernel : L < (11 : ℕ) ^ 1919).trans_le
      (Nat.pow_le_pow_right (by decide) he)
  let R := ∏ p ∈ C ∪ S, W p
  let D := insert (2 ^ m) (insert (11 ^ e) G)
  have hModel := core45_far_eighteen_denominator_model h hS hm4 he4 hb hCore hAbsent hCount
  change D.card = 9 ∧ (∀ p ∈ D, 0 < p) ∧ 0 ≤ R ∧ R.den ≤ 10 ^ 478 ∧
    R * (∏ p ∈ D, W p) = 2 at hModel
  obtain ⟨hDCard, hDPos, hR, hRDen, hRBalance⟩ := hModel
  obtain ⟨U, hUD, hUCard, hUCut, hUProd⟩ :=
    exists_mixed_denominator_prefix (k := 3) hDCard.le (by omega) hDPos hR hRDen hRBalance
  change ∀ p ∈ U, p < L at hUCut
  change (∏ p ∈ U, p) ≤ 10 ^ 3374 at hUProd
  have hUG : U ⊆ G := by
    intro p hp
    rcases Finset.mem_insert.mp (hUD hp) with hpM | hpD
    · exact False.elim ((hUCut p hp).not_ge (hpM.symm ▸ hmBig.le))
    rcases Finset.mem_insert.mp hpD with hpE | hpG
    · exact False.elim ((hUCut p hp).not_ge (hpE.symm ▸ heBig.le))
    · exact hpG
  have hUN : U ⊆ N := by
    intro p hp
    rcases Finset.mem_union.mp (hPart ▸ hUG hp) with hpSeed | hpN
    · rcases Finset.mem_union.mp hpSeed with hpB | hpE
      · exact False.elim ((hUCut p hp).not_ge (hBFloor p hpB).le)
      · have hpY : p = y := Finset.mem_singleton.mp (hESingle ▸ hpE)
        exact False.elim ((hUCut p hp).not_ge (hpY.symm ▸ hyBig.le))
    · exact hpN
  obtain ⟨p, hpB, q, hqOutside, hqDvd⟩ :=
    core45_far_two_binary_supply_outside_prefix h hS hm4 he4 hb hCore hAbsent
      hCount (by omega) hB hUG hUProd
  change p ∈ B at hpB
  change q ∈ G \ U at hqOutside
  obtain ⟨hqG, hqOut⟩ := Finset.mem_sdiff.mp hqOutside
  have hpG := Finset.mem_of_mem_filter _ hpB
  have hpRaw : p ∣ 2 ^ m + 1 := (Finset.mem_filter.mp hpB).2.trans
    (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4))
  obtain ⟨_, _, _, hNoB, _, _, _, hNoE⟩ := facts hP (supported_eleven (e := e)) hBalance
  obtain ⟨hqPrime, hqTwo⟩ := hP q (hGP hqG)
  have hqEleven := (Finset.mem_filter.mp (hGP hqG)).2
  have hqN : q ∈ N := Finset.mem_filter.mpr ⟨hqG,
    fun hD => hNoB q hqPrime hqTwo hqEleven hD p (hGP hpG) hqDvd,
    fun hD => hNoE q hqPrime hqTwo hqEleven hD p (hGP hpG) hqDvd⟩
  have hCardOutside : (N \ U).card = 1 := by rw [Finset.card_sdiff_of_subset hUN, hN, hUCard]
  have hOutside : N \ U = {q} :=
    (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mpr ⟨hqN, hqOut⟩))
      (by rw [hCardOutside, Finset.card_singleton])).symm
  have hqWeight : w q ≤ m / 4 + 5 :=
    binary_successor_weight_le_of_binary_supplier hm4 (by omega) (hPrimeG p hpG) hqPrime.pos hpRaw hqDvd
  have hUPow : (2 : ℕ) ^ (∑ p ∈ U, w p) ∣ ∏ p ∈ U, (p + 1) := by
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun _ _ => pow_padicValNat_dvd
  have hUWeight : (∑ p ∈ U, w p) ≤ 11211 := by
    have hProduct : (∏ p ∈ U, (p + 1)) < 2 ^ 11212 := calc
      _ ≤ ∏ p ∈ U, 2 * p := Finset.prod_le_prod' fun p hp => by
        have := (hPrimeG p (hUG hp)).pos
        omega
      _ = 2 ^ 3 * ∏ p ∈ U, p := by rw [Finset.prod_mul_distrib, Finset.prod_const, hUCard]
      _ ≤ 2 ^ 3 * 10 ^ 3374 := Nat.mul_le_mul_left _ hUProd
      _ < _ := by decide +kernel
    by_contra! hHigh
    exact hProduct.not_ge ((Nat.pow_le_pow_right Nat.zero_lt_two hHigh).trans
      (Nat.le_of_dvd (Finset.prod_pos fun p _ => Nat.succ_pos p) hUPow))
  have hBudget := core45_far_binary_weight_after_large_nonseeds h hS hm4 he4 hb hCore hAbsent hCount
  change m ≤ 1304 + ∑ p ∈ N, w p at hBudget
  have hTotal := Finset.sum_sdiff (f := w) hUN
  rw [hOutside, Finset.sum_singleton] at hTotal
  omega

/-- Two large binary factors and one large eleven factor force the
two-valuation at most 16690 in the far profiles. -/
theorem core45_far_m_le_16690_of_two_binary_one_eleven {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
    let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
    T.card ≤ 18 → B.card = 2 → E.card = 1 → m ≤ 16690 := by
  intro P T G m e B E hCount hB hE
  change m % 4 = 2 at hm4
  by_contra! hLarge
  have hm : 16694 ≤ m := by omega
  have he := core45_far_e_lt_1919_of_two_binary_one_eleven_at_16694
    h hS hm4 he4 hb hCore hAbsent hCount hm hB hE
  change e < 1919 at he
  have htPrime : (e / 2).Prime := by
    by_contra hComposite
    have heLarge := (core45_short_divisor_of_composite_eleven h hS hm4 he4 hb hCore
      (show e < 122779 by omega) hComposite).1
    change 72962 ≤ e at heLarge
    omega
  have ht := core45_far_short_eleven_refinement_of_exp_bound h hS hm4 he4 hb hCore he htPrime
  exact core45_far_no_single_large_eleven_of_refined_half h hS hm4 he4 hb hCore hAbsent hCount hE htPrime ht

#print axioms core45_far_e_lt_1919_of_two_binary_one_eleven_at_16694
#print axioms core45_far_m_le_16690_of_two_binary_one_eleven

end OMA.Erdos1052Z11FarTwoBinaryOneElevenLowerWindow
