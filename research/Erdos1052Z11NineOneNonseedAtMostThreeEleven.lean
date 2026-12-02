import Erdos1052Z11NineOneNonseedHighExcluded
import Erdos1052Z11NineAtLeastFourLargeBinary
import Erdos1052Z11NineSophieEarlyCleanPairs
import Erdos1052Z11NineJointSuccessorSupport
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineOneNonseedAtMostThreeEleven

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45BinaryAtTwenty (core45_binary_half_ge_2657)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052Z11ExteriorBinaryBudget (binary_weight_of_even_seed)
open OMA.Erdos1052Z11NineOneNonseedHighExcluded (core45_nine_one_nonseed_binary_lt_8314)
open OMA.Erdos1052Z11NineAtLeastFourLargeBinary (core45_nine_at_least_four_large_binary)
open OMA.Erdos1052Z11NineSophieEarlyCleanPairs (core45_nine_one_nonseed_early_sophie_low_pair)
open OMA.Erdos1052Z11NineSophieBinaryFactorCounts (normalized_sophie_prime_factor_partition)
open OMA.Erdos1052Z11FarNineBinaryRemainingWindow (core45_nine_large_seed_support_at_twenty)
open OMA.Erdos1052Z11SevenLargeBinaryBoundAtTwenty (core45_at_twenty_seed_counts_of_six_large)
open OMA.Erdos1052Z11Core45FourLargeSuccessorsAtTwenty
  (core45_single_large_nonseed_no_binary_supplier_at_twenty)
open OMA.Erdos1052Z11NineJointSuccessorSupport (core45_nine_joint_successor_support)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private plusBlock minusBlock from Erdos1052Z11EarlyBinarySophieComposites

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 6000

private theorem joint_weight_cut :
    80 * (11 : ℕ) ^ 1002 * 10 ^ 508 < 2 ^ 5314 := by
  decide +kernel

/-- With nine large exterior primes and one of them in neither seed,
at most three divide the normalized eleven seed. -/
theorem core45_nine_one_nonseed_at_most_three_eleven {n b : ℕ}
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
    T.card ≤ 20 → G.card = 9 → N.card = 1 → E.card ≤ 3 := by
  intro P T G m e E N hCount hNine hN
  by_contra! hMany
  let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
  let u := m / 2
  let Qp := (plusBlock u).primeFactors
  let Qm := (minusBlock u).primeFactors
  have hTotal := (core45_at_twenty_seed_counts_of_six_large h hS hm4 he4 hb hCore
    hCount (show 6 ≤ G.card by omega)).2.2.1
  change B.card + E.card + N.card = G.card at hTotal
  have hBLo : 4 ≤ B.card :=
    (core45_nine_at_least_four_large_binary h hS hm4 he4 hb hCore hCount hNine).1
  have hBCard : B.card = 4 := by omega
  change m % 4 = 2 at hm4
  have huLo : 2657 ≤ u := core45_binary_half_ge_2657 h hS hm4 he4 hb hCore
  have hmHi : m < 8314 := core45_nine_one_nonseed_binary_lt_8314 h hS hm4 he4 hb hCore hCount hNine hN
  have huHi : u ≤ 4156 := by dsimp only [u]; omega
  have huOdd : Odd u := Nat.odd_iff.mpr (by dsimp only [u]; omega)
  have hmEq : 2 * u = m := by dsimp only [u]; omega
  have hMLo : 5314 ≤ m := by omega
  have hProduct : (∏ p ∈ B, p) = (2 ^ (2 * u) + 1) / 5 := by
    rw [hmEq]
    exact (core45_nine_large_seed_support_at_twenty h hS hm4 he4 hb hCore hCount hNine).1
  obtain ⟨hPrime, _, _⟩ := balance_of_n_with_core h hS hb hCore
  have hBG : B ⊆ G := Finset.filter_subset _ _
  have hGP : G ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hBP : B ⊆ P := hBG.trans hGP
  obtain ⟨hDisjoint, hSum⟩ := normalized_sophie_prime_factor_partition huOdd
    (show 2503 ≤ u by omega) (fun p hp => (hPrime p (hBP hp)).1) hProduct
  change Disjoint Qp Qm at hDisjoint
  change Qp.card + Qm.card = B.card at hSum
  obtain ⟨p, q, hpQ, hqQ, hpB, hqB, hpq, hpWeight, hqWeight⟩ :=
    core45_nine_one_nonseed_early_sophie_low_pair h hS hm4 he4 hb hCore true hCount hNine hN huLo huHi
  obtain ⟨r, s, hrQ, hsQ, hrB, hsB, hrs, hrWeight, hsWeight⟩ :=
    core45_nine_one_nonseed_early_sophie_low_pair h hS hm4 he4 hb hCore false hCount hNine hN huLo huHi
  have hPlusSub : ({p, q} : Finset ℕ) ⊆ Qp :=
    Finset.insert_subset hpQ (Finset.singleton_subset_iff.mpr hqQ)
  have hMinusSub : ({r, s} : Finset ℕ) ⊆ Qm :=
    Finset.insert_subset hrQ (Finset.singleton_subset_iff.mpr hsQ)
  have hPlusCard := Finset.card_le_card hPlusSub
  have hMinusCard := Finset.card_le_card hMinusSub
  rw [Finset.card_pair hpq] at hPlusCard
  rw [Finset.card_pair hrs] at hMinusCard
  have hPlus : Qp = {p, q} :=
    (Finset.eq_of_subset_of_card_le hPlusSub (by rw [Finset.card_pair hpq]; omega)).symm
  have hMinus : Qm = {r, s} :=
    (Finset.eq_of_subset_of_card_le hMinusSub (by rw [Finset.card_pair hrs]; omega)).symm
  have hUnion : Qp ∪ Qm = B := by
    apply Finset.eq_of_subset_of_card_le
    · rw [hPlus, hMinus]
      exact Finset.union_subset (Finset.insert_subset hpB (Finset.singleton_subset_iff.mpr hqB))
        (Finset.insert_subset hrB (Finset.singleton_subset_iff.mpr hsB))
    · rw [Finset.card_union_of_disjoint hDisjoint, hSum]
  have hWeightSum : (∑ v ∈ B, padicValNat 11 (v + 1)) ≤ 1002 := by
    rw [← hUnion, Finset.sum_union hDisjoint, hPlus, hMinus,
      Finset.sum_pair hpq, Finset.sum_pair hrs]
    omega
  obtain ⟨j, D, hEach, hCofactors⟩ := core45_nine_joint_successor_support (I := B)
    h hS hm4 he4 hb hCore hCount hNine hBG
  have hFive : (5 : ℕ) ∣ 2 ^ m + 1 := five_dvd_binary_seed hm4
  have hEven : m % 2 = 0 := by omega
  have hShape (v : ℕ) (hv : v ∈ B) :
      v + 1 = 2 * 11 ^ j v * (∏ a ∈ D v, a) := by
    have hvRaw : v ∣ 2 ^ m + 1 :=
      (Finset.mem_filter.mp hv).2.trans (Nat.div_dvd_of_dvd hFive)
    obtain ⟨hvPrime, hvTwo⟩ := hPrime v (hBP hv)
    have hvWeight := binary_weight_of_even_seed hvPrime hvTwo hEven hvRaw
    have hNoChild : G.filter (fun q => q ∣ v + 1) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro a ha
      obtain ⟨haG, haDvd⟩ := Finset.mem_filter.mp ha
      exact core45_single_large_nonseed_no_binary_supplier_at_twenty h hS hm4 he4 hb hCore
        hCount hN v hv a haG haDvd
    have hRawShape := (hEach v hv).2.2
    change v + 1 = 2 ^ padicValNat 2 (v + 1) * 11 ^ j v * (∏ a ∈ D v, a) *
      (∏ a ∈ G.filter (fun q => q ∣ v + 1), a) at hRawShape
    simpa only [hNoChild, Finset.prod_empty, hvWeight, pow_one, mul_one] using hRawShape
  let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
  have hJ (v : ℕ) (hv : v ∈ B) : j v ≤ padicValNat 11 (v + 1) := by
    have hDvd : (11 : ℕ) ^ j v ∣ v + 1 := by
      rw [hShape v hv]
      exact ((dvd_refl _).mul_left 2).mul_right _
    exact (Nat.pow_dvd_iff_le_padicValNat (by decide : (11 : ℕ) ≠ 1)
      (Nat.succ_ne_zero v)).mp hDvd
  have hjSum : (∑ v ∈ B, j v) ≤ 1002 :=
    (Finset.sum_le_sum hJ).trans hWeightSum
  have hSuccessorProduct : (∏ v ∈ B, (v + 1)) =
      2 ^ B.card * 11 ^ (∑ v ∈ B, j v) * (∏ v ∈ B, ∏ a ∈ D v, a) := calc
    _ = ∏ v ∈ B, (2 * 11 ^ j v * (∏ a ∈ D v, a)) := Finset.prod_congr rfl hShape
    _ = _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib,
        Finset.prod_const, Finset.prod_pow_eq_pow_sum]
  have hSuccessorBound : (∏ v ∈ B, (v + 1)) ≤ 16 * 11 ^ 1002 * 10 ^ 508 := by
    rw [hSuccessorProduct, hBCard, (by decide : (2 : ℕ) ^ 4 = 16)]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hjSum))
      hCofactors
  have hRaw : 5 * (∏ v ∈ B, v) = 2 ^ m + 1 := by
    rw [hProduct, hmEq]
    exact Nat.mul_div_cancel' hFive
  have hBound : 2 ^ m + 1 ≤ 80 * 11 ^ 1002 * 10 ^ 508 := calc
    _ = 5 * (∏ v ∈ B, v) := hRaw.symm
    _ ≤ 5 * (∏ v ∈ B, (v + 1)) :=
      Nat.mul_le_mul_left _ (Finset.prod_le_prod' fun v _ => (show v ≤ v + 1 from Nat.le_succ v))
    _ ≤ 5 * (16 * 11 ^ 1002 * 10 ^ 508) := Nat.mul_le_mul_left _ hSuccessorBound
    _ = _ := by rw [← Nat.mul_assoc, ← Nat.mul_assoc, (by decide : (5 : ℕ) * 16 = 80)]
  have hFloor : (2 : ℕ) ^ 5314 ≤ 2 ^ m + 1 :=
    (Nat.pow_le_pow_right Nat.zero_lt_two hMLo).trans (Nat.le_succ _)
  exact joint_weight_cut.not_ge (hFloor.trans hBound)

#print axioms core45_nine_one_nonseed_at_most_three_eleven

end OMA.Erdos1052Z11NineOneNonseedAtMostThreeEleven
