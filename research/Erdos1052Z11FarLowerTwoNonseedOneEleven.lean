import Erdos1052Z11FarLowerOneNonseedOneEleven
import Erdos1052Z11FarTwoNonseedOneElevenResidueChecks
import Erdos1052Z11FarMiddleElevenSingle
import Erdos1052Z11FarHeavyThirdNonseed
import Erdos1052Z11TwoStepSophieLowerThreshold
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarLowerTwoNonseedOneEleven

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarLowerBinaryCatalog (farLowerBinaryHalfIndices core45_far_lower_binary_catalog_and_bound)
open OMA.Erdos1052Z11FarLowerOneNonseedOneEleven (terminal_corrections_of_seed_magnitude)
open OMA.Erdos1052Z11FarMiddleElevenSingle (core45_far_two_large_eleven_of_le_2842)
open OMA.Erdos1052Z11FarHeavyThirdNonseed (binary_successor_weight_le_of_binary_supplier)
open OMA.Erdos1052Z11FarThreeNonseedWeightBudget
  (core45_far_binary_weight_after_large_nonseeds core45_far_eleven_weight_with_one_large_eleven)
open OMA.Erdos1052Z11FarSevenLargeAndElevenSmall (core45_far_seven_large_and_eleven_small)
open OMA.Erdos1052Z11FiveLargeElevenSupplier (core45_large_nonseed_has_successor_supplier)
open OMA.Erdos1052Z11HighWeightNonseedSuppliers (high_weight_nonseed_supplier_not_binary)
open OMA.Erdos1052Z11NearExactTwelveBinarySplit (binary_seed_two_factor_bounds_with_mod)
open OMA.Erdos1052Z11TwoStepSophieLowerThreshold (no_two_step_sophie_supplier_at_5304)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052Z11FiveLargeSupportDistribution (large_seed_support_partition eleven_normalized_dvd_iff)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11FiveLargeBinarySupport (core45_binary_support_at_eighteen)
open OMA.Erdos1052Z11TwoLargeNonseedElevenBound (binary_supplier_joint_weight_pow_le)
open OMA.Erdos1052Z11FarElevenWeightBudget (core45_eleven_weight_eq)
open OMA.Erdos1052Z11FarTightElevenDirectResidue (least_pos_correction_le_of_dvd_add)
open OMA.Erdos1052Z11FarTwoNonseedOneElevenResidueChecks (core45_far_two_nonseed_one_eleven_residue_gap)
open OMA.Erdos1052OddIndexPowerDivisibility (pow_add_one_dvd_of_odd_index)
open private successor_two_eleven_power_le from Erdos1052Z11TwoLargeNonseedElevenBound
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 18000
set_option maxHeartbeats 9500000
set_option exponentiation.threshold 28000

/-- The joint budget spent by the binary supplier leaves a fixed bound for
the correction coming from the other nonseed and its eleven supplier. -/
private theorem terminal_budget_of_binary_supplier {m e A r s y Y : ℕ}
    (hmHi : m ≤ 26518) (hrPos : 0 < r)
    (hmBudget : m ≤ 1304 + padicValNat 2 (r + 1) + padicValNat 2 (s + 1))
    (hJoint : (2 : ℕ) ^ padicValNat 2 (s + 1) * 11 ^ A ≤ 2 ^ (m + 3))
    (heBudget : e ≤ 422 + A + padicValNat 11 (r + 1))
    (hRWeight : padicValNat 11 (r + 1) ≤ e)
    (hSeed : 122 * Y = 1 + 11 ^ e) (hy : y ∣ Y)
    (hrBefore : r + 1 ≤ y) (hrDvd : r ∣ y + 1) :
    (m ≤ 5318 → e ≤ 2760) ∧ e ≤ 8888 ∧
      ∃ δ : ℕ, 0 < δ ∧ δ < 2 ^ 2771 ∧ 2 ^ padicValNat 2 (r + 1) ∣ (1 + 11 ^ e) + δ := by
  let w := padicValNat 2 (r + 1)
  let v := padicValNat 2 (s + 1)
  let j := padicValNat 11 (r + 1)
  let K := (11 : ℕ) ^ 422 * 2 ^ 1307
  change m ≤ 1304 + w + v at hmBudget
  change (2 : ℕ) ^ v * 11 ^ A ≤ 2 ^ (m + 3) at hJoint
  change e ≤ 422 + A + j at heBudget
  have hAPower : (11 : ℕ) ^ A ≤ 2 ^ (m + 3) :=
    (Nat.le_mul_of_pos_left _ (Nat.pow_pos Nat.zero_lt_two)).trans hJoint
  have hACap : A ≤ 7666 := by
    by_contra! hLarge
    have hUpper : (11 : ℕ) ^ 7667 ≤ 2 ^ 26521 :=
      ((Nat.pow_le_pow_right (by decide : 0 < (11 : ℕ)) hLarge).trans hAPower).trans
        (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))
    exact (by decide +kernel : (2 : ℕ) ^ 26521 < 11 ^ 7667).not_ge hUpper
  have hASmall (hmSmall : m ≤ 5318) : A ≤ 1538 := by
    by_contra! hLarge
    have hUpper : (11 : ℕ) ^ 1539 ≤ 2 ^ 5321 :=
      ((Nat.pow_le_pow_right (by decide : 0 < (11 : ℕ)) hLarge).trans hAPower).trans
        (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))
    exact (by decide +kernel : (2 : ℕ) ^ 5321 < 11 ^ 1539).not_ge hUpper
  have hJointBound : (2 : ℕ) ^ v * 11 ^ A ≤ 2 ^ v * 2 ^ (1307 + w) := calc
    _ ≤ 2 ^ (m + 3) := hJoint
    _ ≤ 2 ^ (v + (1307 + w)) := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
    _ = _ := pow_add _ _ _
  have hABound : (11 : ℕ) ^ A ≤ 2 ^ (1307 + w) :=
    Nat.le_of_mul_le_mul_left hJointBound (Nat.pow_pos Nat.zero_lt_two)
  have hMagnitude : (11 : ℕ) ^ e ≤ K * (r + 1) := calc
    _ ≤ 11 ^ (422 + A + j) := Nat.pow_le_pow_right (by decide) heBudget
    _ = 11 ^ 422 * 11 ^ A * 11 ^ j := by rw [pow_add, pow_add]
    _ ≤ 11 ^ 422 * 2 ^ (1307 + w) * 11 ^ j :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hABound)
    _ = K * (2 ^ w * 11 ^ j) := by dsimp only [K]; rw [pow_add]; ac_rfl
    _ ≤ K * (r + 1) := Nat.mul_le_mul_left K (successor_two_eleven_power_le r)
  obtain ⟨hTerminal, δ, hδ, hδHi, hDvd⟩ := terminal_corrections_of_seed_magnitude
    hrPos hrBefore hrDvd hSeed hy hRWeight
    (show (2 : ℕ) ^ w ∣ r + 1 from pow_padicValNat_dvd) hMagnitude
  change 11 ^ j - 1 ≤ 8 * K at hTerminal
  have hJCap : j ≤ 800 := by
    by_contra! hLarge
    have hLo : (11 : ℕ) ^ 801 - 1 ≤ 11 ^ j - 1 :=
      Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) hLarge) 1
    exact (by decide +kernel : 8 * K < (11 : ℕ) ^ 801 - 1).not_ge (hLo.trans hTerminal)
  refine ⟨fun hm => ?_, by omega, δ, hδ, hδHi.trans_lt (by decide +kernel : 8 * K < 2 ^ 2771), hDvd⟩
  have hASmall := hASmall hm
  omega

/-- With one large eleven factor and two large nonseeds, a binary supplier
for either nonseed forces a bounded positive correction to the eleven seed. -/
theorem core45_far_binary_supplied_nonseed_correction {n b : ℕ}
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
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 18 → E.card = 1 → N.card = 2 → (∃ s ∈ N, ∃ p ∈ B, s ∣ p + 1) →
      2842 < e ∧ e ≤ 8888 ∧ ∃ δ : ℕ, 0 < δ ∧ δ < 2 ^ 2771 ∧ 2 ^ 3037 ∣ (1 + 11 ^ e) + δ := by
  intro P T G m e B E N hCount hE hN hSupply
  let X := (2 ^ m + 1) / 5
  let Y := (1 + 11 ^ e) / 122
  let Q := T.filter (fun p => p ∣ X)
  let w (p : ℕ) := padicValNat 2 (p + 1)
  let W (p : ℕ) := padicValNat 11 (p + 1)
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  obtain ⟨hmIndex, hmHi⟩ := core45_far_lower_binary_catalog_and_bound h hS hm4 he4 hb hCore hAbsent hCount
  change m / 2 ∈ farLowerBinaryHalfIndices at hmIndex
  change m ≤ 26518 at hmHi
  have hIndexCheck : farLowerBinaryHalfIndices.all
      (fun a => decide (2657 ≤ a ∧ (a ≤ 2659 ∨ 2897 ≤ a))) = true := by decide +kernel
  obtain ⟨hmFloor, hIndexRange⟩ :=
    of_decide_eq_true (List.all_eq_true.mp hIndexCheck (m / 2) hmIndex)
  have hmLo : 5314 ≤ m := by omega
  have hmRanges : m ≤ 5318 ∨ 5794 ≤ m := by rcases hIndexRange with hSmall | hLarge <;> omega
  have heLo : 2842 < e := by
    by_contra! heSmall
    have hTwo : 2 ≤ E.card :=
      core45_far_two_large_eleven_of_le_2842 h hS hm4 he4 hb hCore hAbsent hCount heSmall
    omega
  obtain ⟨hP, hBalance, _⟩ := balance_of_n_with_core h hS hb hCore
  have hTP : T ⊆ P := Finset.sdiff_subset
  have hGT : G ⊆ T := Finset.filter_subset _ _
  have hNG : N ⊆ G := Finset.filter_subset _ _
  have hBG : B ⊆ G := Finset.filter_subset _ _
  have hPrimeT (p : ℕ) (hp : p ∈ T) : p.Prime := (hP p (hTP hp)).1
  have hPrimeG (p : ℕ) (hp : p ∈ G) : p.Prime := hPrimeT p (hGT hp)
  have hSizeG (p : ℕ) (hp : p ∈ G) : 122 < p :=
    (by decide : (122 : ℕ) ≤ 10 ^ 45).trans_lt (Finset.mem_filter.mp hp).2
  have hCoprime := (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).2
  obtain ⟨hPart, hBE, hBN, hEN⟩ := large_seed_support_partition hPrimeG hSizeG hm4 he4 hCoprime
  change G = (B ∪ E) ∪ N at hPart
  have hGCard : G.card = 7 :=
    (core45_far_seven_large_and_eleven_small h hS hm4 he4 hb hCore hAbsent hCount).2.1
  have hBCard : B.card = 4 := by
    have hCounts := congrArg Finset.card hPart
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hBN, hEN⟩),
      Finset.card_union_of_disjoint hBE] at hCounts
    change G.card = B.card + E.card + N.card at hCounts
    omega
  obtain ⟨s, hsN, p, hpB, hsDvd⟩ := hSupply
  have hEraseCard : (N.erase s).card = 1 := by rw [Finset.card_erase_of_mem hsN, hN]
  obtain ⟨r, hErase⟩ := Finset.card_eq_one.mp hEraseCard
  have hrErase : r ∈ N.erase s := hErase ▸ Finset.mem_singleton_self r
  obtain ⟨hrs, hrN⟩ := Finset.mem_erase.mp hrErase
  have hNSet : N = {r, s} := by
    calc
      N = insert s (N.erase s) := (Finset.insert_erase hsN).symm
      _ = {r, s} := by rw [hErase, Finset.pair_comm]
  have hpPrime := hPrimeG p (hBG hpB)
  have hrPos := (hPrimeG r (hNG hrN)).pos
  have hsPrime := hPrimeG s (hNG hsN)
  have hs11 : s ≠ 11 := by have := hSizeG s (hNG hsN); omega
  have hpRaw : p ∣ 2 ^ m + 1 :=
    (Finset.mem_filter.mp hpB).2.trans (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4))
  have hsWeight : w s ≤ m / 4 + 5 :=
    binary_successor_weight_le_of_binary_supplier hm4 (by omega) hpPrime hsPrime.pos hpRaw hsDvd
  have hmBudget := core45_far_binary_weight_after_large_nonseeds h hS hm4 he4 hb hCore hAbsent hCount
  change m ≤ 1304 + ∑ q ∈ N, w q at hmBudget
  rw [hNSet, Finset.sum_pair hrs, ← Nat.add_assoc] at hmBudget
  have hrNotThroughS : ¬ r ∣ s + 1 := by
    have hrPow : (2 : ℕ) ^ (m / 2 - 1320) ∣ r + 1 :=
      (pow_dvd_pow 2 (show m / 2 - 1320 ≤ w r by omega)).trans pow_padicValNat_dvd
    obtain ⟨F, J, hRaw, _, _, hFHi, hJHi, hFMod, hJMod⟩ :=
      binary_seed_two_factor_bounds_with_mod hm4 (by omega)
    rw [hRaw] at hpRaw
    rcases hpPrime.dvd_mul.mp hpRaw with hpF | hpJ
    · exact no_two_step_sophie_supplier_at_5304 (by omega) hpPrime.pos hsPrime.pos hrPos
        hFHi hFMod hpF hsDvd hrPow
    · exact no_two_step_sophie_supplier_at_5304 (by omega) hpPrime.pos hsPrime.pos hrPos
        hJHi hJMod hpJ hsDvd hrPow
  obtain ⟨y, hyG, hrBefore, hrDvd⟩ := core45_large_nonseed_has_successor_supplier h hS hb hCore hrN
  change y ∈ G at hyG
  have hyNoBinary := high_weight_nonseed_supplier_not_binary hm4 (by omega : 5006 ≤ m)
    hrPos (hPrimeG y hyG) hrDvd (show m / 4 + 6 ≤ w r by omega)
  have hyRaw : y ∣ 1 + 11 ^ e := by
    by_contra hyNoEleven
    have hyN : y ∈ N := Finset.mem_filter.mpr ⟨hyG, hyNoBinary, hyNoEleven⟩
    have hyIn : y = r ∨ y = s := by simpa only [hNSet, Finset.mem_insert, Finset.mem_singleton] using hyN
    rcases hyIn with hyR | hyS
    · omega
    · exact hrNotThroughS (hyS ▸ hrDvd)
  have hyY : y ∣ Y := (eleven_normalized_dvd_iff he4 (hPrimeG y hyG) (hSizeG y hyG)).mpr hyRaw
  have hSeed : 122 * Y = 1 + 11 ^ e := by
    apply Nat.mul_div_cancel'
    rw [Nat.add_comm 1]
    exact (by decide : 122 ∣ (11 : ℕ) ^ (2 * 1) + 1).trans
      (pow_add_one_dvd_of_odd_index he4 (by decide : Odd 1) (one_dvd _))
  have hQProd : (∏ q ∈ Q, q) = X := (core45_binary_support_at_eighteen h hS hm4 he4 hb hCore hCount).1
  have hBQ : B ⊆ Q := fun q hq => Finset.mem_filter.mpr ⟨hGT (hBG hq), (Finset.mem_filter.mp hq).2⟩
  have hXBound : X ≤ 2 ^ (m - 2) := by
    dsimp only [X]
    apply Nat.div_le_of_le_mul
    have hPos : 0 < (2 : ℕ) ^ (m - 2) := Nat.pow_pos Nat.zero_lt_two
    have hPower : (2 : ℕ) ^ m = 2 ^ (m - 2) * 4 := calc
      _ = 2 ^ (m - 2 + 2) := congrArg (fun a : ℕ => (2 : ℕ) ^ a) (by omega)
      _ = _ := pow_add _ _ _
    omega
  have hBProd : (∏ q ∈ B, q) ≤ 2 ^ (m - 2) := calc
    _ ≤ ∏ q ∈ Q, q := Finset.prod_le_prod_of_subset_of_one_le' hBQ fun q hq _ =>
      (hPrimeT q (Finset.mem_of_mem_filter _ hq)).pos
    _ = X := hQProd
    _ ≤ _ := hXBound
  let A := W s + ∑ q ∈ B, W q
  have hJoint : (2 : ℕ) ^ w s * 11 ^ A ≤ 2 ^ (m + 3) := by
    have hBound := binary_supplier_joint_weight_pow_le (fun q hq => hPrimeG q (hBG hq))
      hBProd hpB hsPrime hs11 hsDvd
    change (2 : ℕ) ^ w s * 11 ^ A ≤ 2 ^ (m - 2 + B.card + 1) at hBound
    rwa [hBCard, show m - 2 + 4 + 1 = m + 3 by omega] at hBound
  have heBudget := core45_far_eleven_weight_with_one_large_eleven h hS hm4 he4 hb hCore hAbsent hCount hE
  change e ≤ 422 + (∑ q ∈ B, W q) + ∑ q ∈ N, W q at heBudget
  rw [hNSet, Finset.sum_pair hrs] at heBudget
  have heBudget' : e ≤ 422 + A + W r := by dsimp only [A]; omega
  have heEq : e = ∑ q ∈ P, W q := core45_eleven_weight_eq hP hBalance hm4 he4
  have hrEleven : W r ≤ e := by
    rw [heEq]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (hTP (hGT (hNG hrN)))
  obtain ⟨hSmallE, heHi, δ, hδ, hδHi, hDvd⟩ := terminal_budget_of_binary_supplier
    hmHi hrPos hmBudget hJoint heBudget' hrEleven hSeed hyY hrBefore hrDvd
  have hmHigh : 5794 ≤ m := hmRanges.resolve_left fun hmSmall => (not_le_of_gt heLo) ((hSmallE hmSmall).trans (by decide))
  have hrWeight : 3037 ≤ w r := by omega
  exact ⟨heLo, heHi, δ, hδ, hδHi, (pow_dvd_pow 2 hrWeight).trans hDvd⟩

/-- A lower bound on the positive gap excludes a binary supplier for either
of the two large nonseeds in this far profile. -/
theorem core45_far_exclude_binary_supplied_nonseed_of_gap {n b : ℕ}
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
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 18 → E.card = 1 → N.card = 2 → (∃ s ∈ N, ∃ p ∈ B, s ∣ p + 1) →
      (1160 ≤ e → e ≤ 8888 → (2 : ℕ) ^ 2771 ≤ 2 ^ 3037 - (1 + 11 ^ e) % 2 ^ 3037) → False := by
  intro P T G m e B E N hCount hE hN hSupply hGap
  obtain ⟨heLo, heHi, δ, hδ, hδHi, hDvd⟩ :=
    core45_far_binary_supplied_nonseed_correction h hS hm4 he4 hb hCore hAbsent hCount hE hN hSupply
  exact hδHi.not_ge ((hGap (by omega) heHi).trans
    (least_pos_correction_le_of_dvd_add (Nat.pow_pos (by decide : 0 < (2 : ℕ))) hδ hDvd))

/-- The checked residue gap rules out a binary supplier in the far profile
with one large eleven factor and two large nonseeds. -/
theorem core45_far_exclude_binary_supplied_nonseed {n b : ℕ}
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
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 18 → E.card = 1 → N.card = 2 → (∃ s ∈ N, ∃ p ∈ B, s ∣ p + 1) → False := by
  intro P T G m e B E N hCount hE hN hSupply
  exact core45_far_exclude_binary_supplied_nonseed_of_gap h hS hm4 he4 hb hCore hAbsent hCount hE hN
    hSupply (core45_far_two_nonseed_one_eleven_residue_gap h hS hm4 he4 hb hCore)

#print axioms core45_far_binary_supplied_nonseed_correction
#print axioms core45_far_exclude_binary_supplied_nonseed_of_gap
#print axioms core45_far_exclude_binary_supplied_nonseed

end OMA.Erdos1052Z11FarLowerTwoNonseedOneEleven
