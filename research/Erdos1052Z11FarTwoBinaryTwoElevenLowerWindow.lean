import Erdos1052Z11FarLowerBinaryFloor
import Erdos1052Z11FarBothBinarySeedSuppliers
import Erdos1052Z11FarHeavyThirdNonseed
import Erdos1052Z11FarThreeNonseedWeightBudget
import Erdos1052Z11FarTwoElevenSupportBudget
import Erdos1052Z11FarBinarySupplyOutsidePrefix
import Erdos1052Z11FiveLargeElevenSupplier
import Erdos1052Z11TwoStepSophieLowerThreshold
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarTwoBinaryTwoElevenLowerWindow

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarSmallSeedSupport (core45_far_small_seed_support_le_two)
open OMA.Erdos1052Z11FarLowerBinaryFloor (core45_binary_seeds_gt_of_small_seed_product)
open OMA.Erdos1052Z11FarBothBinarySeedSuppliers (core45_far_both_binary_seed_primes_supply_of_small_seed_product)
open OMA.Erdos1052Z11FarHeavyThirdNonseed (binary_successor_weight_le_of_binary_supplier)
open OMA.Erdos1052Z11FarThreeNonseedWeightBudget (core45_far_binary_weight_after_large_nonseeds)
open OMA.Erdos1052Z11FarTwoElevenSupportBudget (core45_far_eleven_pair_cofactor)
open OMA.Erdos1052Z11FarEighteenDenominatorModel (core45_far_eighteen_denominator_model)
open OMA.Erdos1052Z11FarSevenLargeAndElevenSmall (core45_far_seven_large_and_eleven_small)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052Z11FiveLargeSupportDistribution (large_seed_support_partition)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11FarBinarySupplyOutsidePrefix (core45_far_two_binary_supply_outside_prefix)
open OMA.Erdos1052Z11MixedDenominatorGap (exists_mixed_denominator_prefix)
open OMA.Erdos1052Z11FiveLargeElevenSupplier (core45_large_nonseed_has_successor_supplier)
open OMA.Erdos1052Z11NearExactTwelveBinarySplit (binary_seed_two_factor_bounds_with_mod)
open OMA.Erdos1052Z11TwoStepSophieLowerThreshold (no_two_step_sophie_supplier_at_5304)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private W from Erdos1052Z11Without240283
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private supported_eleven from Erdos1052Z11UniqueSource862117

set_option maxRecDepth 18000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 20000

/-- The eleven factors lie below the denominator cut, and the third nonseed carries the remaining binary weight. -/
theorem core45_far_two_eleven_factors_small_and_third_nonseed_at_15500 {n b : ℕ}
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
    T.card ≤ 18 → 15500 ≤ m → B.card = 2 → E.card = 2 → N.card = 3 →
      (∀ y ∈ E, y ≤ 10 ^ 1928) ∧
      ∃ t ∈ N, 10 ^ 1928 < t ∧ m / 2 - 1320 ≤ padicValNat 2 (t + 1) ∧
        (∀ p ∈ B, ¬ t ∣ p + 1) ∧ (∀ v ∈ N, v ≠ t → ∃ p ∈ B, v ∣ p + 1) := by
  intro P T G m e B E N hCount hm hB hE hN
  let C := coreWith2179742219647188991 b
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let K := S.filter (fun p => p ∣ 2 ^ m + 1 ∨ p ∣ 1 + 11 ^ e)
  let L := (10 : ℕ) ^ 1928
  let w (p : ℕ) := padicValNat 2 (p + 1)
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  obtain ⟨hP, hBalance, _⟩ := balance_of_n_with_core h hS hb hCore
  obtain ⟨_, _, hUnique, hNoB, _, _, _, hNoE⟩ := facts hP (supported_eleven (e := e)) hBalance
  have hGP : G ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hBG : B ⊆ G := Finset.filter_subset _ _
  have hEG : E ⊆ G := Finset.filter_subset _ _
  have hNG : N ⊆ G := Finset.filter_subset _ _
  have hPrimeG (p : ℕ) (hp : p ∈ G) : p.Prime := (hP p (hGP hp)).1
  have hGSize (p : ℕ) (hp : p ∈ G) : 122 < p :=
    (by decide : (122 : ℕ) ≤ 10 ^ 45).trans_lt (Finset.mem_filter.mp hp).2
  have hCoprime := (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).2
  obtain ⟨_, hBE, hBN, hEN⟩ := large_seed_support_partition hPrimeG hGSize hm4 he4 hCoprime
  change Disjoint B E at hBE
  change Disjoint B N at hBN
  change Disjoint E N at hEN
  have hGCard : G.card = 7 :=
    (core45_far_seven_large_and_eleven_small h hS hm4 he4 hb hCore hAbsent hCount).2.1
  have hKCap : (∏ p ∈ K, p) ≤ 10 ^ 68 :=
    (core45_far_small_seed_support_le_two h hS hm4 he4 hb hCore hAbsent hCount).2.1
  have hBSize : ∀ p ∈ B, L < p :=
    core45_binary_seeds_gt_of_small_seed_product h hS hm4 he4 hb hCore hCount hKCap hB
      (by omega) (by decide +kernel : 0 < L)
      ((by decide +kernel : 5 * (10 ^ 68 * L) < (2 : ℕ) ^ 7750).trans_le
        (Nat.pow_le_pow_right Nat.zero_lt_two (by omega)))
  have hSupply := core45_far_both_binary_seed_primes_supply_of_small_seed_product
    h hS hm4 he4 hb hCore hAbsent hCount hKCap hB
  obtain ⟨p, q, hpq, hBPair⟩ := Finset.card_eq_two.mp hB
  have hpB : p ∈ B := hBPair.symm ▸ Finset.mem_insert_self _ _
  have hqB : q ∈ B := hBPair.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  obtain ⟨r, hrN, hrDvd⟩ := hSupply p hpB
  obtain ⟨s, hsN, hsDvd⟩ := hSupply q hqB
  change r ∈ N at hrN
  change s ∈ N at hsN
  have hrP := hGP (hNG hrN)
  have hrs : r ≠ s := by
    intro hEq
    subst s
    exact hpq (hUnique r (hP r hrP).1 (hP r hrP).2 (Finset.mem_filter.mp hrP).2
      p (hGP (hBG hpB)) q (hGP (hBG hqB)) hrDvd hsDvd)
  let R : Finset ℕ := {r, s}
  have hRN : R ⊆ N := Finset.insert_subset hrN (Finset.singleton_subset_iff.mpr hsN)
  have hRestCard : (N \ R).card = 1 := by
    rw [Finset.card_sdiff_of_subset hRN, hN, show R.card = 2 from Finset.card_pair hrs]
  obtain ⟨t, hRest⟩ := Finset.card_eq_one.mp hRestCard
  have htN : t ∈ N := (Finset.mem_sdiff.mp (hRest.symm ▸ Finset.mem_singleton_self t)).1
  have hRawB (p : ℕ) (hp : p ∈ B) : p ∣ 2 ^ m + 1 :=
    (Finset.mem_filter.mp hp).2.trans (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4))
  have hSupWeight (p v : ℕ) (hpB : p ∈ B) (hvN : v ∈ N) (hvDvd : v ∣ p + 1) :
      w v ≤ m / 4 + 5 :=
    binary_successor_weight_le_of_binary_supplier hm4 (by omega) (hPrimeG p (hBG hpB))
      (hPrimeG v (hNG hvN)).pos (hRawB p hpB) hvDvd
  have hrWeight := hSupWeight p r hpB hrN hrDvd
  have hsWeight := hSupWeight q s hqB hsN hsDvd
  have hmBudget := core45_far_binary_weight_after_large_nonseeds h hS hm4 he4 hb hCore hAbsent hCount
  change m ≤ 1304 + ∑ v ∈ N, w v at hmBudget
  have hSum : (∑ v ∈ N \ R, w v) + ∑ v ∈ R, w v = ∑ v ∈ N, w v := Finset.sum_sdiff hRN
  rw [hRest, Finset.sum_singleton, show R = {r, s} from rfl, Finset.sum_pair hrs] at hSum
  have htWeight : m / 2 - 1320 ≤ w t := by omega
  have htNoB (p : ℕ) (hp : p ∈ B) : ¬ t ∣ p + 1 := by
    intro htDvd
    have hBound := hSupWeight p t hp htN htDvd
    omega
  have htSize : L < t := by
    have htDvd : (2 : ℕ) ^ 6430 ∣ t + 1 :=
      (pow_dvd_pow 2 (show 6430 ≤ w t by omega)).trans pow_padicValNat_dvd
    exact Nat.lt_of_succ_lt_succ ((by decide +kernel : L + 1 < (2 : ℕ) ^ 6430).trans_le
      (Nat.le_of_dvd (Nat.succ_pos t) htDvd))
  have hESize : ∀ y ∈ E, y ≤ L := by
    intro y hyE
    by_contra! hyBig
    have hyDvd : y ∣ (1 + 11 ^ e) / 122 := (Finset.mem_filter.mp hyE).2
    have hePos : 0 < (11 : ℕ) ^ e := Nat.pow_pos (by decide)
    have hYPos : 0 < (1 + 11 ^ e : ℕ) / 122 := by
      apply Nat.div_pos _ (by decide)
      have hPow : (11 : ℕ) ^ 2 ≤ 11 ^ e := Nat.pow_le_pow_right (by decide) (by omega)
      exact Nat.add_le_add_left hPow 1
    have hYLe : (1 + 11 ^ e : ℕ) / 122 ≤ 11 ^ e := Nat.div_le_of_le_mul (by omega)
    have hePow : L < (11 : ℕ) ^ e := hyBig.trans_le ((Nat.le_of_dvd hYPos hyDvd).trans hYLe)
    let D := insert (2 ^ m) (insert (11 ^ e) G)
    let Q₀ := ∏ p ∈ C ∪ S, W p
    have hModel := core45_far_eighteen_denominator_model h hS hm4 he4 hb hCore hAbsent hCount
    change D.card = 9 ∧ (∀ p ∈ D, 0 < p) ∧ 0 ≤ Q₀ ∧ Q₀.den ≤ 10 ^ 478 ∧
      Q₀ * (∏ p ∈ D, W p) = 2 at hModel
    obtain ⟨hDCard, hDPos, hQ, hQDen, hQBal⟩ := hModel
    obtain ⟨U, hUD, hUCard, hUCut, hUProd⟩ := exists_mixed_denominator_prefix
      (k := 3) hDCard.le (by omega) hDPos hQ hQDen hQBal
    change ∀ p ∈ U, p < L at hUCut
    change (∏ p ∈ U, p) ≤ 10 ^ 3374 at hUProd
    have hmPow : L < (2 : ℕ) ^ m := (by decide +kernel : L < (2 : ℕ) ^ 15500).trans_le
      (Nat.pow_le_pow_right Nat.zero_lt_two hm)
    have hUG : U ⊆ G := by
      intro p hp
      rcases Finset.mem_insert.mp (hUD hp) with hpM | hpD
      · exact False.elim ((hUCut p hp).not_ge (hpM.symm ▸ hmPow.le))
      rcases Finset.mem_insert.mp hpD with hpE | hpG
      · exact False.elim ((hUCut p hp).not_ge (hpE.symm ▸ hePow.le))
      · exact hpG
    let V := insert y (insert t B)
    have htNotB : t ∉ B := fun htB => Finset.disjoint_left.mp hBN htB htN
    have hyNotV : y ∉ insert t B := by
      intro hyV
      rcases Finset.mem_insert.mp hyV with hyEq | hyB
      · exact Finset.disjoint_left.mp hEN hyE (hyEq.symm ▸ htN)
      · exact Finset.disjoint_left.mp hBE hyB hyE
    have hOutside (v : ℕ) (hv : v ∈ G) (hBig : L < v) : v ∈ G \ U :=
      Finset.mem_sdiff.mpr ⟨hv, fun hvU => (hUCut v hvU).not_ge hBig.le⟩
    have hVSub : V ⊆ G \ U := Finset.insert_subset (hOutside y (hEG hyE) hyBig)
      (Finset.insert_subset (hOutside t (hNG htN) htSize)
        (fun v hvB => hOutside v (hBG hvB) (hBSize v hvB)))
    have hVEq : V = G \ U := by
      apply Finset.eq_of_subset_of_card_le hVSub
      dsimp only [V]
      rw [Finset.card_sdiff_of_subset hUG, hGCard, hUCard,
        Finset.card_insert_of_notMem hyNotV, Finset.card_insert_of_notMem htNotB, hB]
    obtain ⟨a, haB, v, hvGU, hvDvd⟩ :=
      core45_far_two_binary_supply_outside_prefix h hS hm4 he4 hb hCore hAbsent hCount hm hB hUG hUProd
    change a ∈ B at haB
    change v ∈ G \ U at hvGU
    have hvG := (Finset.mem_sdiff.mp hvGU).1
    have hvP := hGP hvG
    have haP := hGP (hBG haB)
    obtain ⟨hvPrime, hvTwo⟩ := hP v hvP
    have hv11 := (Finset.mem_filter.mp hvP).2
    have hvN : v ∈ N := Finset.mem_filter.mpr ⟨hvG,
      fun hRaw => hNoB v hvPrime hvTwo hv11 hRaw a haP hvDvd,
      fun hRaw => hNoE v hvPrime hvTwo hv11 hRaw a haP hvDvd⟩
    have hvV : v ∈ V := hVEq.symm ▸ hvGU
    rcases Finset.mem_insert.mp hvV with hvy | hvRest
    · exact Finset.disjoint_left.mp hEN hyE (hvy ▸ hvN)
    rcases Finset.mem_insert.mp hvRest with hvt | hvB
    · exact htNoB a haB (hvt ▸ hvDvd)
    · exact Finset.disjoint_left.mp hBN hvB hvN
  refine ⟨hESize, t, htN, htSize, htWeight, htNoB, ?_⟩
  intro v hvN hvNe
  have hvR : v ∈ R := by
    by_contra hvOut
    exact hvNe (Finset.mem_singleton.mp (hRest ▸ Finset.mem_sdiff.mpr ⟨hvN, hvOut⟩))
  rcases Finset.mem_insert.mp hvR with rfl | hvS
  · exact ⟨p, hpB, hrDvd⟩
  have hvEq := Finset.mem_singleton.mp hvS
  exact ⟨q, hqB, hvEq.symm ▸ hsDvd⟩

/-- The bound on both eleven factors gives an explicit exponent cutoff. -/
theorem core45_far_e_le_3770_of_two_binary_two_eleven_at_15500 {n b : ℕ}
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
    T.card ≤ 18 → 15500 ≤ m → B.card = 2 → E.card = 2 → N.card = 3 → e ≤ 3770 := by
  intro P T G m e B E N hCount hm hB hE hN
  have hESize := (core45_far_two_eleven_factors_small_and_third_nonseed_at_15500
    h hS hm4 he4 hb hCore hAbsent hCount hm hB hE hN).1
  change ∀ y ∈ E, y ≤ 10 ^ 1928 at hESize
  obtain ⟨u, v, huv, hPair⟩ := Finset.card_eq_two.mp hE
  obtain ⟨c, _, hcCap, _, hRaw⟩ := core45_far_eleven_pair_cofactor
    h hS hm4 he4 hb hCore hAbsent hCount hPair huv
  have hu := hESize u (hPair.symm ▸ Finset.mem_insert_self _ _)
  have hv := hESize v (hPair.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  change 1 + 11 ^ e = c * u * v at hRaw
  let L := (10 : ℕ) ^ 1928
  have hUpper : 1 + 11 ^ e ≤ 122 * 10 ^ 68 * (L * L) := calc
    _ = c * (u * v) := by rw [hRaw, Nat.mul_assoc]
    _ ≤ _ := Nat.mul_le_mul hcCap (Nat.mul_le_mul hu hv)
  by_contra! heLarge
  have hLower : 122 * 10 ^ 68 * (L * L) < (11 : ℕ) ^ e :=
    (by decide +kernel : 122 * 10 ^ 68 * (L * L) < (11 : ℕ) ^ 3771).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega))
  exact hLower.not_ge ((Nat.le_add_left _ 1).trans hUpper)

/-- The required two-step Sophie supplier chain excludes this support count from the lower window. -/
theorem core45_far_exclude_two_binary_two_eleven_at_15500 {n b : ℕ}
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
    T.card ≤ 18 → 15500 ≤ m → B.card = 2 → E.card = 2 → N.card = 3 → False := by
  intro P T G m e B E N hCount hm hB hE hN
  obtain ⟨hESize, t, htN, htSize, htWeight, htNoB, hBinary⟩ :=
    core45_far_two_eleven_factors_small_and_third_nonseed_at_15500
      h hS hm4 he4 hb hCore hAbsent hCount hm hB hE hN
  change t ∈ N at htN
  obtain ⟨s, hsG, hsOrder, htDvd⟩ := core45_large_nonseed_has_successor_supplier h hS hb hCore htN
  change s ∈ G at hsG
  obtain ⟨hP, _, _⟩ := balance_of_n_with_core h hS hb hCore
  have hGP : G ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hPrimeG (p : ℕ) (hp : p ∈ G) : p.Prime := (hP p (hGP hp)).1
  have hGSize (p : ℕ) (hp : p ∈ G) : 122 < p :=
    (by decide : (122 : ℕ) ≤ 10 ^ 45).trans_lt (Finset.mem_filter.mp hp).2
  have hCoprime := (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).2
  have hPart := (large_seed_support_partition hPrimeG hGSize hm4 he4 hCoprime).1
  change G = (B ∪ E) ∪ N at hPart
  have hsN : s ∈ N := by
    rw [hPart] at hsG
    refine (Finset.mem_union.mp hsG).resolve_left ?_
    intro hsBE
    rcases Finset.mem_union.mp hsBE with hsB | hsE
    · exact htNoB s hsB htDvd
    · exact (htSize.trans_le ((Nat.le_succ t).trans hsOrder)).not_ge (hESize s hsE)
  obtain ⟨p, hpB, hsDvd⟩ := hBinary s hsN (by omega)
  change p ∈ B at hpB
  change m % 4 = 2 at hm4
  have hpPrime := hPrimeG p (Finset.mem_of_mem_filter _ hpB)
  have hsPos := (hPrimeG s (Finset.mem_of_mem_filter _ hsN)).pos
  have htPos := (hPrimeG t (Finset.mem_of_mem_filter _ htN)).pos
  have hpRaw : p ∣ 2 ^ m + 1 :=
    (Finset.mem_filter.mp hpB).2.trans (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4))
  have htPow : (2 : ℕ) ^ (m / 2 - 1320) ∣ t + 1 :=
    (pow_dvd_pow 2 htWeight).trans pow_padicValNat_dvd
  obtain ⟨F, J, hRaw, _, _, hFHi, hJHi, hFMod, hJMod⟩ :=
    binary_seed_two_factor_bounds_with_mod hm4 (by omega)
  rw [hRaw] at hpRaw
  rcases hpPrime.dvd_mul.mp hpRaw with hpF | hpJ
  · exact no_two_step_sophie_supplier_at_5304 (by omega) hpPrime.pos hsPos htPos
      hFHi hFMod hpF hsDvd htPow htDvd
  · exact no_two_step_sophie_supplier_at_5304 (by omega) hpPrime.pos hsPos htPos
      hJHi hJMod hpJ hsDvd htPow htDvd

#print axioms core45_far_two_eleven_factors_small_and_third_nonseed_at_15500
#print axioms core45_far_e_le_3770_of_two_binary_two_eleven_at_15500
#print axioms core45_far_exclude_two_binary_two_eleven_at_15500

end OMA.Erdos1052Z11FarTwoBinaryTwoElevenLowerWindow
