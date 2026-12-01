import Erdos1052Z11SmallBinarySeedSuccessorFactors2446
import Erdos1052Z11PairCoreExteriorCatalogue2446
import Erdos1052Z11NearPrefixSmallBinarySeedCheck2446
import Erdos1052Z11NearTailSmallBinarySeedCheck2446
import Erdos1052Z11PrimeBinarySeedOrder
import Erdos1052Z11Core45SeedSmallOrders
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SmallBinarySeedSuccessorsAtTwenty

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991
  (coreWith2179742219647188991 floor_and_cases_of_balance)
open OMA.Erdos1052Z11SmallBinarySeedSuccessorFactors2446 (core45_small_seed_successor_factors2446)
open OMA.Erdos1052Z11PairCoreSuccessorData2446
  (pairCoreExteriorLimit2446 pairCoreExteriorPrimes2446 pairCoreFreeMultipliers2446
    pair_core_free_multiplier_mem2446)
open OMA.Erdos1052Z11PairCoreSuccessorShape2446 (core45_exterior_successor_pair_core_base_at_2446)
open OMA.Erdos1052Z11PairCoreExteriorCatalogue2446
  (core45_exterior_mem_pair_core_at_2446 pair_core_base_of_successor_shape2446)
open OMA.Erdos1052Z11FourCoreExteriorCatalogue2446 (core45_exterior_mem_four_core_at_2446)
open OMA.Erdos1052Z11NearPrefixSmallBinarySeedCheck2446
  (nearSeedCoreProducts2446 near_seed_core_product_mem2446 near_prefix_small_binary_seed_not_dvd2446)
open OMA.Erdos1052Z11NearTailSmallBinarySeedCheck2446
  (nearTailCofactors2446 near_tail_cofactor_mem2446 near_tail_small_binary_seed_not_dvd2446)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052Z11ExteriorBinaryBudget (binary_weight_of_even_seed)
open OMA.Erdos1052Z11PrimeBinarySeedOrder (four_mul_index_dvd_prime_sub_one_of_binary_seed)
open OMA.Erdos1052Z11BinaryHalfModEight (core45_exterior_mod_three)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private free free_lower from Erdos1052Z11Core45FarSieveData

set_option maxRecDepth 18000
set_option maxHeartbeats 10000000

private theorem small_seed_product_mem2446 {b : ℕ} {K : Finset ℕ}
    (hb : b ∈ partners) (hK : K ⊆ free b) (hCard : K.card ≤ 2) :
    (∏ p ∈ K, p) ∈ 1 :: pairCoreFreeMultipliers2446 := by
  by_cases hEmpty : K = ∅
  · simp [hEmpty]
  · exact List.mem_cons.mpr (Or.inr (pair_core_free_multiplier_mem2446 hb hK
      (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hEmpty)) hCard))

/-- At the two possible binary exponents, the successor of a small seed
prime cannot be supported by this bounded prefix and a tail of weight at least 34. -/
theorem core45_small_binary_seed_cannot_be_supplied_at_twenty {n b x : ℕ} {U R : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let m := padicValNat 2 n
    x ∈ T → x ≤ 10 ^ 45 → x ∣ (2 ^ m + 1) / 5 → (m = 5314 ∨ m = 5318) →
      (∀ p ∈ U, p ≤ 5000001 * 10 ^ 31) →
      (∀ d ∈ T, d ∣ x + 1 → d ∈ U ∪ R) →
      (∀ d ∈ R, 34 ≤ padicValNat 2 (d + 1)) → False := by
  intro P T m hxT hxSmall hxX hmCases hUCap hSupport hTailWeight
  obtain ⟨hPrimeSupport, E, hCP⟩ := balance_of_n_with_core h hS hb hCore
  have hPrime (p : ℕ) (hp : p ∈ T) : p.Prime ∧ p ≠ 2 := hPrimeSupport p (Finset.mem_sdiff.mp hp).1
  have hFloor (p : ℕ) (hp : p ∈ T) : 25364273089539473407 ≤ p := by
    obtain ⟨hpP, hpC⟩ := Finset.mem_sdiff.mp hp
    exact (floor_and_cases_of_balance hPrimeSupport E hm4 he4 hb hCP p hpP hpC).1
  obtain ⟨hxPrime, hxTwo⟩ := hPrime x hxT
  have hxFloor := hFloor x hxT
  have hxRaw : x ∣ 2 ^ m + 1 := hxX.trans (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4))
  have hmEven : m % 2 = 0 := by rcases hmCases with hm | hm <;> omega
  have hxWeight := binary_weight_of_even_seed hxPrime hxTwo hmEven hxRaw
  let Q := (x + 1) / 2
  have hxEven : 2 ∣ x + 1 := (hxPrime.odd_of_ne_two hxTwo).add_one.two_dvd
  have hxEq : x + 1 = 2 * Q := by
    dsimp only [Q]
    rw [Nat.mul_comm, Nat.div_mul_cancel hxEven]
  have hxForm : x = 2 * Q - 1 := by omega
  have hQBound : Q ≤ 10 ^ 45 / 2 := by omega
  let t := m / 2
  have htCases : t = 2657 ∨ t = 2659 := by dsimp only [t]; omega
  have hmEq : 2 * t = m := by dsimp only [t]; omega
  have htPrime : t.Prime := by rcases htCases with ht | ht <;> rw [ht] <;> decide +kernel
  have htOdd : Odd t := by rcases htCases with ht | ht <;> rw [ht] <;> decide
  have hxRawT : x ∣ 2 ^ (2 * t) + 1 := by rw [hmEq]; exact hxRaw
  have hxOrder := four_mul_index_dvd_prime_sub_one_of_binary_seed hxPrime (by omega : 5 < x)
    htPrime htOdd hxRawT
  have hQRes : Q % t = 1 := by
    rcases htCases with ht | ht <;> rw [ht] at hxOrder ⊢ <;> omega
  obtain ⟨j, K, D, hJ, hK, hD, hKCard, hDCard, hOne, hTwo, hQEq, hDvd, _⟩ :=
    core45_small_seed_successor_factors2446 h hS hm4 he4 hb hCore hxT
      (by simpa only [hxWeight, pow_one] using hxEq) hQBound
  let KP := ∏ p ∈ K, p
  let DP := ∏ p ∈ D, p
  have hKPPos : 0 < KP := Finset.prod_pos fun p hp =>
    (by decide : (0 : ℕ) < 907039141).trans_le (free_lower b hb p (hK hp))
  have hCatalog (p : ℕ) (hp : p ∈ T) (hCap : p ≤ pairCoreExteriorLimit2446) :
      p ∈ pairCoreExteriorPrimes2446 :=
    core45_exterior_mem_pair_core_at_2446 h hS hm4 he4 hb hCore p hp hCap
  by_cases hTail : ∃ d ∈ D, d ∈ R
  · obtain ⟨d, hdD, hdR⟩ := hTail
    have hdT := hD hdD
    have hdFloor := hFloor d hdT
    let V := D.erase d
    let B := KP * (∏ p ∈ V, p)
    let u := 11 ^ j * B
    have hSplit : d * (∏ p ∈ V, p) = DP := Finset.mul_prod_erase D (fun p => p) hdD
    have hQU : Q = d * u := by
      change Q = d * (11 ^ j * (KP * ∏ p ∈ V, p))
      change Q = 11 ^ j * KP * DP at hQEq
      rw [hQEq, ← hSplit]
      ac_rfl
    have hBPos : 0 < B := Nat.mul_pos hKPPos
      (Finset.prod_pos fun p hp => (hPrime p (hD (Finset.mem_of_mem_erase hp))).1.pos)
    have huPos : 0 < u := Nat.mul_pos (Nat.pow_pos (by decide)) hBPos
    have hDHi : d ≤ 10 ^ 45 / 2 :=
      ((Nat.le_mul_of_pos_right d huPos).trans_eq hQU.symm).trans hQBound
    have hUCap' : u ≤ (10 ^ 45 / 2) / 25364273089539473407 := by
      apply (Nat.le_div_iff_mul_le (by decide : 0 < (25364273089539473407 : ℕ))).2
      rw [Nat.mul_comm]
      exact (Nat.mul_le_mul_right u hdFloor).trans (hQU ▸ hQBound)
    have hJSmall : j ≤ 24 := by
      apply Nat.le_of_lt_succ
      refine (Nat.pow_lt_pow_iff_right (by decide : 1 < (11 : ℕ))).mp ?_
      exact (Nat.le_mul_of_pos_right (11 ^ j) hBPos).trans_lt (hUCap'.trans_lt (by decide +kernel))
    have hVCard : V.card + 1 = D.card := by
      change (D.erase d).card + 1 = D.card
      rw [Finset.card_erase_of_mem hdD]
      have := Finset.card_pos.mpr ⟨d, hdD⟩
      omega
    have hB : B ∈ 1 :: pairCoreFreeMultipliers2446 ∨ B ∈ pairCoreExteriorPrimes2446 := by
      by_cases hVEmpty : V = ∅
      · have hDOne : D.card = 1 := by rw [hVEmpty, Finset.card_empty] at hVCard; omega
        left
        simpa [B, hVEmpty, KP] using small_seed_product_mem2446 hb hK (hOne hDOne)
      · have hVPos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hVEmpty)
        obtain ⟨p, hV⟩ := Finset.card_eq_one.mp (show V.card = 1 by omega)
        have hDTwo : D.card = 2 := by omega
        have hBValue : B = p := by simp [B, hV, KP, hTwo hDTwo]
        have hpT := hD (Finset.mem_of_mem_erase (hV.symm ▸ Finset.mem_singleton_self p : p ∈ V))
        have hBLe : B ≤ u := Nat.le_mul_of_pos_left B (Nat.pow_pos (by decide))
        have hpBound := (hBLe.trans hUCap').trans (by decide +kernel :
          (10 ^ 45 / 2) / 25364273089539473407 ≤ pairCoreExteriorLimit2446)
        rw [hBValue] at hpBound ⊢
        exact Or.inr (hCatalog p hpT hpBound)
    have huMem := near_tail_cofactor_mem2446 (u := u) rfl hJSmall hUCap' hB
    let a := padicValNat 2 (d + 1)
    let q := (d + 1) / 2 ^ a
    have hdPowDvd : 2 ^ a ∣ d + 1 := pow_padicValNat_dvd
    have hdEq : d + 1 = 2 ^ a * q := by
      dsimp only [q]
      rw [Nat.mul_comm, Nat.div_mul_cancel hdPowDvd]
    have haLo : 34 ≤ a := hTailWeight d hdR
    have haHi : a ≤ 148 := by
      apply Nat.le_of_lt_succ
      refine (Nat.pow_lt_pow_iff_right Nat.one_lt_two).mp ?_
      exact (Nat.le_of_dvd (Nat.succ_pos d) hdPowDvd).trans_lt
        ((Nat.succ_le_succ hDHi).trans_lt (by decide +kernel))
    have hqBound : q ≤ 29103830456733703613281250000000000 := by
      have hScaled : (2 : ℕ) ^ 34 * q ≤ d + 1 :=
        (Nat.mul_le_mul_right q (Nat.pow_le_pow_right Nat.zero_lt_two haLo)).trans_eq hdEq.symm
      change 17179869184 * q ≤ d + 1 at hScaled
      omega
    have hqCap := hqBound.trans (by decide +kernel :
      29103830456733703613281250000000000 ≤ pairCoreExteriorLimit2446)
    obtain ⟨k, A, _, _, hAQ, hqShape, hDShape⟩ :=
      core45_exterior_successor_pair_core_base_at_2446 h hS hm4 he4 hb hCore hdT hdEq hqCap
    have hA := pair_core_base_of_successor_shape2446 (hAQ.trans hqCap) hDShape
      (fun p hp _ hCap => hCatalog p hp hCap)
      (fun p hp hCap => core45_exterior_mem_four_core_at_2446 h hS hm4 he4 hb hCore p hp hCap)
    have hAPos : 0 < A := by
      by_contra! hZero
      rw [show A = 0 by omega, mul_zero] at hqShape
      rw [hqShape, mul_zero] at hdEq
      omega
    rw [hqShape] at hqBound
    have hkHi : k ≤ 33 := by
      apply Nat.le_of_lt_succ
      refine (Nat.pow_lt_pow_iff_right (by decide : 1 < (11 : ℕ))).mp ?_
      exact (Nat.le_mul_of_pos_right (11 ^ k) hAPos).trans_lt (hqBound.trans_lt (by decide +kernel))
    have hdForm : d = 2 ^ a * (11 ^ k * A) - 1 := by rw [← hqShape, ← hdEq, Nat.add_sub_cancel]
    have hdMod := core45_exterior_mod_three h hS hm4 hb hCore d hdT
    rw [hQU] at hQBound hQRes hxForm
    exact near_tail_small_binary_seed_not_dvd2446 htCases haLo haHi hkHi hA hqBound hdForm
      hdFloor hdMod huMem hQBound hQRes (by rw [Nat.mul_assoc, ← hxForm, Nat.add_comm]; exact hxRawT)
  · have hBounded (p : ℕ) (hpD : p ∈ D) :
        p ∈ pairCoreExteriorPrimes2446 ∧ p ≤ 5000001 * 10 ^ 31 := by
      have hpIn := hSupport p (hD hpD) (hDvd p hpD)
      have hpU := (Finset.mem_union.mp hpIn).resolve_right (fun hpR => hTail ⟨p, hpD, hpR⟩)
      have hpCap := hUCap p hpU
      exact ⟨hCatalog p (hD hpD) (hpCap.trans (by decide +kernel)), hpCap⟩
    let A := KP * DP
    have hQA : Q = 11 ^ j * A := by simpa only [A, KP, DP, Nat.mul_assoc] using hQEq
    have hAShape : A ∈ nearSeedCoreProducts2446 ∨
        (∃ d f, d ∈ pairCoreExteriorPrimes2446 ∧ d ≤ 5000001 * 10 ^ 31 ∧
          f ∈ 1 :: pairCoreFreeMultipliers2446 ∧ A = d * f) ∨
        (∃ d f, d ∈ pairCoreExteriorPrimes2446 ∧ d ≤ 5000001 * 10 ^ 31 ∧
          f ∈ pairCoreExteriorPrimes2446 ∧ f ≤ 5000001 * 10 ^ 31 ∧ d < f ∧ A = d * f) := by
      by_cases hDEmpty : D = ∅
      · left
        have hALe : A ≤ 10 ^ 45 / 2 :=
          ((Nat.le_mul_of_pos_left A (Nat.pow_pos (by decide : 0 < (11 : ℕ)))).trans_eq hQA.symm).trans hQBound
        simpa [A, KP, DP, hDEmpty] using near_seed_core_product_mem2446 hb hK hKCard
          (by simpa [A, KP, DP, hDEmpty] using hALe)
      · have hDPos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hDEmpty)
        by_cases hDOne : D.card = 1
        · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hDOne
          obtain ⟨hpList, hpBound⟩ := hBounded p (hp.symm ▸ Finset.mem_singleton_self p)
          exact Or.inr (Or.inl ⟨p, KP, hpList, hpBound, small_seed_product_mem2446 hb hK (hOne hDOne),
            by simp [A, DP, hp, Nat.mul_comm]⟩)
        · have hDTwo : D.card = 2 := by omega
          obtain ⟨p, q, hNe, hSet⟩ := Finset.card_eq_two.mp hDTwo
          obtain ⟨hpList, hpBound⟩ := hBounded p (hSet.symm ▸ Finset.mem_insert_self p {q})
          obtain ⟨hqList, hqBound⟩ := hBounded q (hSet.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q))
          have hProd : A = p * q := by simp [A, KP, DP, hTwo hDTwo, hSet, hNe]
          rcases lt_or_gt_of_ne hNe with hLt | hGt
          · exact Or.inr (Or.inr ⟨p, q, hpList, hpBound, hqList, hqBound, hLt, hProd⟩)
          · exact Or.inr (Or.inr ⟨q, p, hqList, hqBound, hpList, hpBound, hGt, hProd.trans (Nat.mul_comm p q)⟩)
    rw [hQA] at hQBound hQRes hxForm
    exact near_prefix_small_binary_seed_not_dvd2446 htCases hJ hQBound hQRes
      (hxForm ▸ hxFloor) hAShape (by rw [← hxForm, Nat.add_comm]; exact hxRawT)

#print axioms core45_small_binary_seed_cannot_be_supplied_at_twenty

end OMA.Erdos1052Z11SmallBinarySeedSuccessorsAtTwenty
