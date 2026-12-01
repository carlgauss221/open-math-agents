import Erdos1052Z11FarOnlyOneSmallSeedAt2446
import Erdos1052Z11TerminalWeightThrough4175
import Erdos1052Z11ExcludeSingleLargeNonseedAtTwenty2362
import Erdos1052Z11FarSmallSeedShapesAt2446
import Erdos1052Z11FarHeavySmallSuccessorAt2446
import Erdos1052Z11FarHeavySmallSeedAt2446
import Erdos1052Z11FarLightSmallSuccessorAt2446
import Erdos1052Z11FarLightSmallSupplierAt2446
import Erdos1052Z11SmallTailSuccessorConflicts
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11ExcludeFarAt2446AtTwenty

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarNineCatalogData (farNinePrimeList)
open OMA.Erdos1052Z11FarFirstSmallBinarySources (far_exterior_prime_floor)
open OMA.Erdos1052Z11FarNineWeight327AtTwenty (core45_far_nine_small_prefix_weight_le_327_at_twenty)
open OMA.Erdos1052Z11FarOnlyOneSmallSeedAt2446 (core45_far_only_one_small_seed_at_2446)
open OMA.Erdos1052Z11TerminalWeightThrough4175 (core45_single_nonseed_weight_le_4168_at_2446)
open OMA.Erdos1052Z11ExcludeSingleLargeNonseedAtTwenty2362
  (core45_single_large_nonseed_eleven_ge_2446_at_twenty)
open OMA.Erdos1052Z11SixLargeElevenWindowAtTwenty (core45_six_large_at_twenty_eleven_mem_sieve)
open OMA.Erdos1052Z11FarSixteenElevenHalfIndexSieve (elevenSurvivors)
open OMA.Erdos1052Z11FarPrefixSeedsBelow2764 (far_prefix_prime_not_dvd_binary_below_2764)
open OMA.Erdos1052Z11SeedIndexDataThrough2558 (binaryHalvesThrough2558)
open OMA.Erdos1052Z11FiveLargeSupportDistribution (binary_normalized_dvd_iff)
open OMA.Erdos1052Z11ExteriorBinaryBudget (binary_weight_of_even_seed)
open OMA.Erdos1052Z11SmallExteriorWeightAtThree (core45_small_subset_binary_weight_le_of_card_le_three)
open OMA.Erdos1052Z11BinaryHalfModEight (core45_exterior_mod_three)
open OMA.Erdos1052Z11SmallTailSuccessorConflicts
open OMA.Erdos1052Z11FarSmallSeedShapesAt2446
open OMA.Erdos1052Z11FarHeavySmallSuccessorAt2446 (core45_far_heavy_small_successor)
open OMA.Erdos1052Z11FarHeavySmallSeedAt2446 (far_heavy_small_seed_not_dvd_at_2446)
open OMA.Erdos1052Z11FarLightSmallSuccessorAt2446 (core45_far_light_small_successor)
open OMA.Erdos1052Z11FarLightSmallSupplierAt2446 (far_light_small_supplier_not_dvd_at_2446)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private supported_eleven from Erdos1052Z11UniqueSource862117
open private small_prime_lt_cut from Erdos1052Z11ExcludeSixLargeThrough1726
open private free from Erdos1052Z11Core45FarSieveData

set_option maxRecDepth 20000
set_option maxHeartbeats 12000000

/-- At most twenty exterior primes, exactly six large ones, and a single
large nonseed rule out exponent 2446 for either core without a close prime. -/
theorem core45_far_eleven_exponent_ne_2446_at_twenty {n b : ℕ}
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
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 20 → G.card = 6 → N.card = 1 → e ≠ 2446 := by
  intro P T G m e N hCount hG hOne he
  let C := coreWith2179742219647188991 b
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let X := (2 ^ m + 1) / 5
  let Y := (1 + 11 ^ e) / 122
  let w (p : ℕ) := padicValNat 2 (p + 1)
  let W := ∑ p ∈ S, w p
  obtain ⟨_, hSCard, _, hXCard, _, _, _⟩ :=
    core45_far_only_one_small_seed_at_2446 h hS hm4 he4 hb hCore hAbsent he hCount hG hOne
  change S.card = 14 at hSCard
  change (S.filter (fun p => p ∣ X)).card = 1 at hXCard
  obtain ⟨_, _, _, _, hmW⟩ :=
    core45_single_nonseed_weight_le_4168_at_2446 h hS hm4 he4 hb hCore he hCount hG hOne
  change (m = 5314 ∧ 762 ≤ W) ∨ (m = 5318 ∧ 766 ≤ W) at hmW
  have hmCases := hmW.imp And.left And.left
  have hWLo : 759 ≤ W := by
    rcases hmW with ⟨_, hW⟩ | ⟨_, hW⟩ <;> omega
  obtain ⟨U, hUS, hUCard, hUW, hCatalog⟩ :=
    core45_far_nine_small_prefix_weight_le_327_at_twenty h hS hm4 he4 hb hCore hAbsent hCount hG
  change U ⊆ S at hUS
  change (∑ p ∈ U, w p) ≤ 327 at hUW
  obtain ⟨hPSupport, E, _⟩ := balance_of_n_with_core h hS hb hCore
  obtain ⟨hClosure, _, _, hBinaryOnce, _, _, _, _⟩ :=
    facts hPSupport (supported_eleven (e := e)) E
  have hST : S ⊆ T := Finset.filter_subset _ _
  have hPrime (p : ℕ) (hp : p ∈ T) : p.Prime ∧ p ≠ 2 :=
    hPSupport p (Finset.mem_sdiff.mp hp).1
  have hOdd (p : ℕ) (hp : p ∈ T) : Odd p :=
    (hPrime p hp).1.odd_of_ne_two (hPrime p hp).2
  have hNoSelf (p : ℕ) (hp : p.Prime) : ¬ p ∣ p + 1 := fun hd =>
    hp.not_dvd_one ((Nat.dvd_add_right (dvd_refl p)).mp hd)
  have hSmall (p : ℕ) (hp : p ∈ S) : p ≤ 10 ^ 45 := (Finset.mem_filter.mp hp).2
  have hSucc (p : ℕ) (hp : p ∈ S) : p + 1 ≤ 10 ^ 45 := by
    obtain ⟨hpPrime, hpTwo⟩ := hPrime p (hST hp)
    exact Nat.succ_le_of_lt (small_prime_lt_cut hpPrime hpTwo (hSmall p hp))
  have hFloor := far_exterior_prime_floor h hS hm4 he4 hb hCore hAbsent
  have hMod := core45_exterior_mod_three h hS hm4 hb hCore
  obtain ⟨x, hXSingleton⟩ := Finset.card_eq_one.mp hXCard
  have hxMem : x ∈ S.filter (fun p => p ∣ X) :=
    hXSingleton.symm ▸ Finset.mem_singleton_self x
  obtain ⟨hxS, hxX⟩ := Finset.mem_filter.mp hxMem
  have hxT := hST hxS
  have hxP := (Finset.mem_sdiff.mp hxT).1
  have hxOdd := hOdd x hxT
  have hxPrime := (hPrime x hxT).1
  have hxFloor := hFloor x hxT
  change m % 4 = 2 at hm4
  have hmEq : 2 * (m / 2) = m := by omega
  have hHalf : m / 2 ∈ binaryHalvesThrough2558 := by
    rcases hmCases with hm | hm <;> rw [hm] <;> decide +kernel
  have hxU : x ∉ U := by
    intro hxIn
    have hNoX := far_prefix_prime_not_dvd_binary_below_2764 (hCatalog x hxIn) hHalf hxPrime
    rw [hmEq] at hNoX
    exact hNoX hxX
  have hxRawBinary := (binary_normalized_dvd_iff hm4 hxPrime (by omega : 5 < x)).mp hxX
  have hxWeight : w x = 1 :=
    binary_weight_of_even_seed hxPrime (hPrime x hxT).2 (by omega : m % 2 = 0) hxRawBinary
  have hxSeed : x ∣ X ∨ x ∣ Y := Or.inl hxX
  have hxOut : x ∈ S \ U := Finset.mem_sdiff.mpr ⟨hxS, hxU⟩
  let R := S \ insert x U
  have hRS : R ⊆ S := Finset.sdiff_subset
  have hInsertSub : insert x U ⊆ S := Finset.insert_subset hxS hUS
  have hRCard : R.card = 4 := by
    change (S \ insert x U).card = 4
    rw [Finset.card_sdiff_of_subset hInsertSub, Finset.card_insert_of_notMem hxU, hSCard, hUCard]
  have hSum := Finset.sum_sdiff (f := w) hInsertSub
  rw [Finset.sum_insert hxU, hxWeight] at hSum
  change (∑ p ∈ R, w p) + (1 + ∑ p ∈ U, w p) = W at hSum
  have hRLo : 431 ≤ ∑ p ∈ R, w p := by omega
  have hTailUpper (D : Finset ℕ) (hDR : D ⊆ R) (hCard : D.card ≤ 3) :
      (∑ p ∈ D, w p) ≤ 126 * D.card + 27 ∧
        (D.card ≤ 2 → (∑ p ∈ D, w p) ≤ 126 * D.card + 23) :=
    core45_small_subset_binary_weight_le_of_card_le_three h hS hm4 he4 hb hCore
      (hDR.trans hRS) hCard
  have hTailLo (p : ℕ) (hp : p ∈ R) : 26 ≤ w p := by
    have hCard : (R.erase p).card = 3 := by rw [Finset.card_erase_of_mem hp, hRCard]
    have hUpper := (hTailUpper (R.erase p) (Finset.erase_subset _ _) hCard.le).1
    rw [hCard] at hUpper
    have hErase := Finset.add_sum_erase R w hp
    omega
  have hPairLo (p q : ℕ) (hp : p ∈ R) (hq : q ∈ R) (hpq : p ≠ q) : 151 ≤ w p + w q := by
    have hqErase : q ∈ R.erase p := Finset.mem_erase.mpr ⟨hpq.symm, hq⟩
    let D := (R.erase p).erase q
    have hCard : D.card = 2 := by
      change ((R.erase p).erase q).card = 2
      rw [Finset.card_erase_of_mem hqErase, Finset.card_erase_of_mem hp, hRCard]
    have hSub : D ⊆ R := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
    have hUpper := (hTailUpper D hSub (by omega)).2 hCard.le
    rw [hCard] at hUpper
    have hErase := Finset.add_sum_erase R w hp
    have hErase' := Finset.add_sum_erase (R.erase p) w hqErase
    change w q + (∑ z ∈ D, w z) = ∑ z ∈ R.erase p, w z at hErase'
    omega
  obtain ⟨d, hdOut, hdDvd⟩ :=
    core45_far_small_seed_has_exterior_supplier_at_2446 h hS hm4 he4 hb hCore hAbsent he hmCases
      hUS hCatalog hxOut hxSeed
  obtain ⟨hdT, hdU⟩ := Finset.mem_sdiff.mp hdOut
  obtain ⟨hdPrime, hdTwo⟩ := hPrime d hdT
  have hdOdd := hOdd d hdT
  have hdS : d ∈ S := Finset.mem_filter.mpr ⟨hdT,
    (Nat.le_of_dvd (Nat.succ_pos x) hdDvd).trans (hSucc x hxS)⟩
  have hdR : d ∈ R := Finset.mem_sdiff.mpr ⟨hdS, fun hdIn =>
    (Finset.mem_insert.mp hdIn).elim (fun heq => hNoSelf x hxPrime (heq ▸ hdDvd)) hdU⟩
  have hdWeightLo := hTailLo d hdR
  have hFactorCases (p : ℕ) (hp : p ∈ S) (q : ℕ) (hq : q.Prime)
      (hqTwo : q ≠ 2) (hqEleven : q ≠ 11) (hqDvd : q ∣ p + 1) : q ∈ C ∨ q ∈ S := by
    have hqP := hClosure q hq hqTwo (by simpa using hqEleven) p (Finset.mem_sdiff.mp (hST hp)).1 hqDvd
    by_cases hqC : q ∈ C
    · exact Or.inl hqC
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hqP, hqC⟩,
        (Nat.le_of_dvd (Nat.succ_pos p) hqDvd).trans (hSucc p hp)⟩)
  have hxFactors (p : ℕ) (hp : p.Prime) (hpTwo : p ≠ 2) (hpEleven : p ≠ 11)
      (hpDvd : p ∣ x + 1) : p ∈ C ∪ insert d U := by
    rcases hFactorCases x hxS p hp hpTwo hpEleven hpDvd with hpC | hpS
    · exact Finset.mem_union_left _ hpC
    by_cases hpU : p ∈ U
    · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem hpU)
    by_cases hEq : p = d
    · exact Finset.mem_union_right _ (hEq.symm ▸ Finset.mem_insert_self d U)
    have hpR : p ∈ R := Finset.mem_sdiff.mpr ⟨hpS, fun hpIn =>
      (Finset.mem_insert.mp hpIn).elim (fun hpx => hNoSelf x hxPrime (hpx ▸ hpDvd)) hpU⟩
    exact (small_tail_not_dvd_same_successor hdPrime hp hdOdd
      (hp.odd_of_ne_two hpTwo) (Ne.symm hEq) hxOdd (Nat.succ_le_succ (hSmall x hxS))
      (hPairLo d p hdR hpR (Ne.symm hEq)) hdDvd hpDvd).elim
  have hxNoSuccessor : ¬ x ∣ d + 1 :=
    hBinaryOnce x hxPrime (hPrime x hxT).2 (Finset.mem_filter.mp hxP).2 hxRawBinary d
      (Finset.mem_sdiff.mp hdT).1
  have hdFactors (p : ℕ) (hp : p.Prime) (hpTwo : p ≠ 2) (hpEleven : p ≠ 11)
      (hpDvd : p ∣ d + 1) : p ∈ C ∪ U := by
    rcases hFactorCases d hdS p hp hpTwo hpEleven hpDvd with hpC | hpS
    · exact Finset.mem_union_left _ hpC
    by_cases hpU : p ∈ U
    · exact Finset.mem_union_right _ hpU
    have hNe : d ≠ p := fun hEq => hNoSelf d hdPrime (hEq.symm ▸ hpDvd)
    have hpR : p ∈ R := Finset.mem_sdiff.mpr ⟨hpS, fun hpIn =>
      (Finset.mem_insert.mp hpIn).elim (fun hpx => hxNoSuccessor (hpx ▸ hpDvd)) hpU⟩
    exact (small_tail_not_dvd_successor (hp.odd_of_ne_two hpTwo) hp.pos
      (Nat.succ_le_succ (hSmall d hdS)) (hPairLo d p hdR hpR hNe) hpDvd).elim
  obtain ⟨base, t, hIndex, hxOrder, hxRaw⟩ :=
    far_small_seed_divisor_order_at_2446 hm4 he4 he hmCases hxPrime (by omega) hxSeed
  by_cases hHeavy : 84 ≤ w d
  · have hdLower : 2 ^ 84 - 1 ≤ d := by
      have hPow : 2 ^ w d ∣ d + 1 := pow_padicValNat_dvd
      have hBound := (Nat.pow_le_pow_right Nat.zero_lt_two hHeavy).trans
        (Nat.le_of_dvd (Nat.succ_pos d) hPow)
      omega
    obtain ⟨hdMax, j, F, hj, hF, hCard, hdEq⟩ :=
      core45_far_heavy_small_successor h hS hm4 he4 hb hCore hAbsent hdT (hSmall d hdS) hHeavy
    obtain ⟨k, D, hk, hD, hDCard, hxEq⟩ :=
      core45_far_small_seed_successor_shape_of_high_exterior_at_2446 h hS hm4 he4 hb hCore
        hAbsent he hmCases hUS hCatalog hxOut hxSeed hdOut hdDvd hxFactors hdLower
    exact far_heavy_small_seed_not_dvd_at_2446 hb hIndex hHeavy hdMax hj hF hCard
      hdEq (hSmall d hdS) (hMod d hdT) hk hD hDCard hxEq (hSmall x hxS)
      (hMod x hxT) hxOrder hxRaw
  · have hdWeightHi : w d ≤ 83 := by omega
    have hdDouble : 2 * d ≤ 10 ^ 45 + 1 :=
      (Nat.le_of_dvd (Nat.succ_pos x)
        (hdOdd.coprime_two_right.symm.mul_dvd_of_dvd_of_dvd hxOdd.add_one.two_dvd hdDvd)).trans
          (Nat.succ_le_succ (hSmall x hxS))
    have hdShape := core45_far_light_small_successor h hS hm4 he4 hb hCore hAbsent
      (hUS.trans hST) hCatalog hdT hdWeightLo hdDouble hdFactors
    have hxShape := core45_far_small_seed_successor_shape_at_2446 h hS hm4 he4 hb hCore hAbsent
      he hmCases hUS hCatalog hxOut hxSeed hdOut hdDvd hxFactors
    have hxShape' : (∃ (j : ℕ) (F : Finset ℕ), F ⊆ free b ∧ F.card ≤ 2 ∧
        x + 1 = 2 * 11 ^ j * d * ∏ f ∈ F, f) ∨
        (∃ p ∈ farNinePrimeList, ∃ j : ℕ, x + 1 = 2 * 11 ^ j * d * p) := by
      rcases hxShape with ⟨j, F, _, hF, hCard, hEq⟩ | ⟨p, hp, j, _, hEq⟩
      · exact Or.inl ⟨j, F, hF, hCard, hEq⟩
      · exact Or.inr ⟨p, hp, j, hEq⟩
    exact far_light_small_supplier_not_dvd_at_2446 hb hIndex hdWeightLo hdWeightHi (hFloor d hdT)
      hdDouble (hSmall x hxS) (hMod d hdT) (hMod x hxT) hdShape hxShape' hxOrder hxRaw

/-- The excluded interval in the half-exponent sieve raises the
eleven-exponent lower bound in both far profiles to 2458. -/
theorem core45_far_single_large_nonseed_eleven_ge_2458_at_twenty {n b : ℕ}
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
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 20 → G.card = 6 → N.card = 1 → 2458 ≤ e := by
  intro P T G m e N hCount hG hOne
  have hOld : 2446 ≤ e := core45_single_large_nonseed_eleven_ge_2446_at_twenty
    h hS hm4 he4 hb hCore hCount hG hOne
  have hNe : e ≠ 2446 := core45_far_eleven_exponent_ne_2446_at_twenty
    h hS hm4 he4 hb hCore hAbsent hCount hG hOne
  change e % 4 = 2 at he4
  by_contra! hHi
  have hSieve := core45_six_large_at_twenty_eleven_mem_sieve h hS hm4 he4 hb hCore hCount hG
    (by omega : 838 ≤ e) (by omega : e < 2764)
  have hWindow : e / 2 ∈ elevenSurvivors.filter (fun t => 1223 < t ∧ t < 1229) :=
    Finset.mem_filter.mpr ⟨hSieve, by omega⟩
  rw [show elevenSurvivors.filter (fun t => 1223 < t ∧ t < 1229) = ∅ by decide +kernel] at hWindow
  exact Finset.notMem_empty _ hWindow

#print axioms core45_far_eleven_exponent_ne_2446_at_twenty
#print axioms core45_far_single_large_nonseed_eleven_ge_2458_at_twenty

end OMA.Erdos1052Z11ExcludeFarAt2446AtTwenty
