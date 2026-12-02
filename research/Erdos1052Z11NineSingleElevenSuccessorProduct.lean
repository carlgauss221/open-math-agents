import Erdos1052Z11FarNineBinaryRemainingWindow
import Erdos1052Z11AtMostTenLargeAtTwenty
import Erdos1052Z11BinarySuccessorFreeSupport
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineSingleElevenSuccessorProduct

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarNineBinaryRemainingWindow (core45_nine_large_seed_support_at_twenty)
open OMA.Erdos1052Z11AtMostTenLargeAtTwenty (core45_nine_or_ten_large_profiles_at_twenty)
open OMA.Erdos1052Z11SophieSourceBudget (core45_free_product_le)
open OMA.Erdos1052Z11ExteriorBinaryBudget (binary_weight_of_even_seed)
open OMA.Erdos1052Z11ExteriorSuccessorOddSupport (prime_dvd_successor_iff_dvd_odd_part)
open OMA.Erdos1052Z11ExactOddSuccessorSupport (core45_exact_odd_successor_support)
open OMA.Erdos1052OddIndexPowerDivisibility (pow_add_one_dvd_of_odd_index)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private supported_eleven from Erdos1052Z11UniqueSource862117
open private free free_data from Erdos1052Z11Core45FarSieveData

set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 1000

/-- The sole large prime of the normalized eleven seed supplies a product of
large nonseeds. Its remaining odd factors have a bounded product. -/
theorem core45_nine_single_eleven_successor_product_bounds {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let Y := (1 + 11 ^ e) / 122
    let E := G.filter (fun p => p ∣ Y)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    let R := N.filter (fun p => p ∣ Y + 1)
    T.card ≤ 20 → G.card = 9 → E.card = 1 →
      ∃ A : ℕ, 0 < A ∧ A ≤ 10 ^ 508 ∧ Y + 1 = 2 * A * ∏ p ∈ R, p ∧
        ((∀ c ∈ closePrimes, ¬ c ∣ n) → A ≤ 10 ^ 487) := by
  intro P T G m e Y E N R hCount hNine hOne
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let V := (Y + 1) / 2
  let D := T.filter (fun p => p ∣ V)
  let U := S.filter (fun p => p ∣ V)
  change e % 4 = 2 at he4
  have hYProd : (∏ p ∈ E, p) = Y :=
    (core45_nine_large_seed_support_at_twenty h hS hm4 he4 hb hCore hCount hNine).2
  obtain ⟨y, hSingleton⟩ := Finset.card_eq_one.mp hOne
  have hyE : y ∈ E := hSingleton.symm ▸ Finset.mem_singleton_self y
  rw [hSingleton, Finset.prod_singleton] at hYProd
  have hYG : Y ∈ G := Finset.mem_of_mem_filter _ (hYProd ▸ hyE : Y ∈ E)
  have hYT := (Finset.mem_filter.mp hYG).1
  have hYP := (Finset.mem_sdiff.mp hYT).1
  obtain ⟨hP, hBalance, hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  obtain ⟨hYPrime, hYTwo⟩ := hP Y hYP
  obtain ⟨_, _, _, hNoBinary, _, _, _, hNoEleven⟩ := facts hP (supported_eleven (e := e)) hBalance
  have h122 : 122 ∣ (1 + 11 ^ e : ℕ) := by
    rw [Nat.add_comm 1]
    exact (by decide : 122 ∣ (11 : ℕ) ^ (2 * 1) + 1).trans
      (pow_add_one_dvd_of_odd_index he4 (by decide : Odd 1) (one_dvd _))
  have hYRaw : 122 * Y = 1 + 11 ^ e := Nat.mul_div_cancel' h122
  have hYSeed : Y ∣ (1 + 11 ^ e : ℕ) := hYRaw ▸ dvd_mul_left Y 122
  have hYWeight : padicValNat 2 (Y + 1) = 1 :=
    binary_weight_of_even_seed (a := 11) (j := e) hYPrime hYTwo (by omega)
      (by simpa only [Nat.add_comm] using hYSeed)
  have hYEven : 2 ∣ Y + 1 := by
    simpa only [hYWeight, pow_one] using
      (pow_padicValNat_dvd : (2 : ℕ) ^ padicValNat 2 (Y + 1) ∣ Y + 1)
  have hTwoV : 2 * V = Y + 1 := Nat.mul_div_cancel' hYEven
  have hPow : Y + 1 = 2 ^ padicValNat 2 (Y + 1) * V := by
    simpa only [hYWeight, pow_one] using hTwoV.symm
  have hVDvd : V ∣ Y + 1 := hTwoV ▸ dvd_mul_left V 2
  have hElevenSucc : ¬ 11 ∣ Y + 1 := by
    intro hd
    have hSum : 11 ∣ (11 : ℕ) ^ e + 123 := by
      have hScaled := hd.mul_left 122
      rw [Nat.mul_add, Nat.mul_one, hYRaw] at hScaled
      rwa [show 1 + 11 ^ e + 122 = (11 : ℕ) ^ e + 123 by omega] at hScaled
    have hElevenPow : 11 ∣ (11 : ℕ) ^ e := by
      simpa only [pow_one] using (pow_dvd_pow 11 (show 1 ≤ e by omega))
    exact (by decide : ¬ 11 ∣ (123 : ℕ)) ((Nat.dvd_add_iff_right hElevenPow).mpr hSum)
  obtain ⟨j, F, hFree, hShape⟩ := core45_exact_odd_successor_support h hS hm4 he4 hb hCore hYT hPow
  change V = 11 ^ j * (∏ p ∈ F, p) * ∏ p ∈ D, p at hShape
  have hj : j = 0 := by
    by_contra hj
    have hjPow : 11 ∣ (11 : ℕ) ^ j := by
      simpa only [pow_one] using (pow_dvd_pow 11 (show 1 ≤ j by omega))
    have hjV : 11 ∣ V := hShape.symm ▸ (hjPow.mul_right _).mul_right _
    exact hElevenSucc (hjV.trans hVDvd)
  have hVDecomposition : V = (∏ p ∈ F, p) * ∏ p ∈ D, p := by
    simpa only [hj, pow_zero, one_mul] using hShape
  have hPartition : D = U ∪ R := by
    apply Finset.Subset.antisymm
    · intro p hp
      obtain ⟨hpT, hpV⟩ := Finset.mem_filter.mp hp
      by_cases hpSmall : p ≤ (10 : ℕ) ^ 45
      · exact Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hpT, hpSmall⟩, hpV⟩)
      · have hpG : p ∈ G := Finset.mem_filter.mpr ⟨hpT, lt_of_not_ge hpSmall⟩
        have hpP := (Finset.mem_sdiff.mp hpT).1
        obtain ⟨hpPrime, hpTwo⟩ := hP p hpP
        have hpEleven := (Finset.mem_filter.mp hpP).2
        have hpSucc := hpV.trans hVDvd
        have hpN : p ∈ N := Finset.mem_filter.mpr ⟨hpG,
          fun hd => hNoBinary p hpPrime hpTwo hpEleven hd Y hYP hpSucc,
          fun hd => hNoEleven p hpPrime hpTwo hpEleven hd Y hYP hpSucc⟩
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hpN, hpSucc⟩)
    · intro p hp
      rcases Finset.mem_union.mp hp with hpU | hpR
      · obtain ⟨hpS, hpV⟩ := Finset.mem_filter.mp hpU
        exact Finset.mem_filter.mpr ⟨Finset.mem_of_mem_filter _ hpS, hpV⟩
      · obtain ⟨hpN, hpSucc⟩ := Finset.mem_filter.mp hpR
        have hpG : p ∈ G := Finset.mem_of_mem_filter _ hpN
        have hpT : p ∈ T := Finset.mem_of_mem_filter _ hpG
        obtain ⟨hpPrime, hpTwo⟩ := hP p (Finset.mem_sdiff.mp hpT).1
        exact Finset.mem_filter.mpr ⟨hpT,
          (prime_dvd_successor_iff_dvd_odd_part hpPrime hpTwo hPow).mp hpSucc⟩
  have hDisjoint : Disjoint U R := Finset.disjoint_left.mpr fun p hpU hpR => by
    have hpS : p ∈ S := Finset.mem_of_mem_filter _ hpU
    have hpG : p ∈ G := Finset.mem_of_mem_filter _ (Finset.mem_of_mem_filter _ hpR : p ∈ N)
    exact (Finset.mem_filter.mp hpG).2.not_ge (Finset.mem_filter.mp hpS).2
  have hSP : S ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hUS : U ⊆ S := Finset.filter_subset _ _
  have hUProd : (∏ p ∈ U, p) ≤ ∏ p ∈ S, p :=
    Finset.prod_le_prod_of_subset_of_one_le' hUS (fun p hp _ => (hP p (hSP hp)).1.pos)
  let A := (∏ p ∈ F, p) * ∏ p ∈ U, p
  have hABound {k : ℕ} (hBound : (∏ p ∈ S, p) ≤ 10 ^ k) : A ≤ 10 ^ (192 + k) := by
    rw [pow_add]
    exact Nat.mul_le_mul ((Finset.prod_le_prod_of_subset_of_one_le' hFree
      (fun p hp _ => (hP p (hCoreP ((free_data b hb).1 hp))).1.pos)).trans
      (core45_free_product_le b hb)) (hUProd.trans hBound)
  have hProfile := core45_nine_or_ten_large_profiles_at_twenty h hS hm4 he4 hb hCore
    hCount (show 9 ≤ G.card from hNine.ge)
  have hSBound := hProfile.2.2.2.1
  change (∏ p ∈ S, p) ≤ 10 ^ (45 * (10 - G.card) + 271) at hSBound
  rw [hNine] at hSBound
  refine ⟨A, Nat.mul_pos (Finset.prod_pos fun p hp =>
    (hP p (hCoreP ((free_data b hb).1 (hFree hp)))).1.pos)
    (Finset.prod_pos fun p hp => (hP p (hSP (hUS hp))).1.pos), hABound hSBound, ?_, ?_⟩
  · calc
      Y + 1 = 2 * V := hTwoV.symm
      _ = 2 * A * ∏ p ∈ R, p := by
        rw [hVDecomposition, hPartition, Finset.prod_union hDisjoint]
        simp only [A, Nat.mul_assoc]
  · intro hAbsent
    have hSBoundFar := hProfile.2.2.2.2 hAbsent
    change (∏ p ∈ S, p) ≤ 10 ^ (45 * (10 - G.card) + 250) at hSBoundFar
    rw [hNine] at hSBoundFar
    exact hABound hSBoundFar

/-- The successor cofactor is at most `10 ^ 508` in the two nine-large profiles. -/
theorem core45_nine_single_eleven_successor_product {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let Y := (1 + 11 ^ e) / 122
    let E := G.filter (fun p => p ∣ Y)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    let R := N.filter (fun p => p ∣ Y + 1)
    T.card ≤ 20 → G.card = 9 → E.card = 1 →
      ∃ A : ℕ, 0 < A ∧ A ≤ 10 ^ 508 ∧ Y + 1 = 2 * A * ∏ p ∈ R, p := by
  intro P T G m e Y E N R hCount hNine hOne
  obtain ⟨A, hPos, hBound, hProduct, _⟩ :=
    core45_nine_single_eleven_successor_product_bounds h hS hm4 he4 hb hCore hCount hNine hOne
  exact ⟨A, hPos, hBound, hProduct⟩

#print axioms core45_nine_single_eleven_successor_product_bounds
#print axioms core45_nine_single_eleven_successor_product

end OMA.Erdos1052Z11NineSingleElevenSuccessorProduct
