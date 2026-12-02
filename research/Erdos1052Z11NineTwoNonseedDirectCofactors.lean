import Erdos1052Z11NineTwoNonseedsBothSupplied
import Erdos1052Z11FarNineBinaryRemainingWindow
import Erdos1052Z11AtMostTenLargeAtTwenty
import Erdos1052Z11BinarySuccessorFreeSupport
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineTwoNonseedDirectCofactors

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NineTwoNonseedsBothSupplied (core45_nine_two_nonseeds_both_supplied_by_single_eleven)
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
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 1000

/-- With two large nonseeds supplied by the unique eleven factor, the
three ordinary cofactors have pairwise disjoint support. -/
theorem core45_nine_two_nonseed_direct_cofactors {n b r s : ℕ}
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
    T.card ≤ 20 → G.card = 9 → E.card = 1 → N = {r, s} → r ≠ s →
      ∃ A D F j k : ℕ, 0 < A ∧ 0 < D ∧ 0 < F ∧ A * D * F ≤ 10 ^ 508 ∧
        ((∀ c ∈ closePrimes, ¬ c ∣ n) → A * D * F ≤ 10 ^ 487) ∧
        Y + 1 = 2 * A * r * s ∧ r + 1 = 2 ^ (padicValNat 2 (r + 1)) * 11 ^ j * D ∧
        s + 1 = 2 ^ (padicValNat 2 (s + 1)) * 11 ^ k * F := by
  intro P T G m e Y E N hCount hNine hOne hNodes hDistinct
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let R := N.filter (fun p => p ∣ Y + 1)
  obtain ⟨hP, hBalance, hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  obtain ⟨_, _, hUnique, hNoBinary, _, _, _, hNoEleven⟩ :=
    facts hP (supported_eleven (e := e)) hBalance
  have hGP : G ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hSP : S ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hFreeCore := (free_data b hb).1
  have hFreeSmall : free b ∪ S ⊆ P := Finset.union_subset (hFreeCore.trans hCoreP) hSP
  have hFreeDisjoint : Disjoint (free b) S := Finset.disjoint_left.mpr fun p hpFree hpS =>
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp hpS).1).2 (hFreeCore hpFree)
  have hNonseed {p v : ℕ} (hpG : p ∈ G) (hvP : v ∈ P) (hpSucc : p ∣ v + 1) : p ∈ N := by
    have hpP : p ∈ P := hGP hpG
    obtain ⟨hpPrime, hpTwo⟩ := hP p hpP
    have hpEleven := (Finset.mem_filter.mp hpP).2
    exact Finset.mem_filter.mpr ⟨hpG,
      fun hd => hNoBinary p hpPrime hpTwo hpEleven hd v hvP hpSucc,
      fun hd => hNoEleven p hpPrime hpTwo hpEleven hd v hvP hpSucc⟩
  have hSource {p u v : ℕ} (hpP : p ∈ P) (huP : u ∈ P) (hvP : v ∈ P)
      (hpU : p ∣ u + 1) (hpV : p ∣ v + 1) : u = v :=
    hUnique p (hP p hpP).1 (hP p hpP).2 (Finset.mem_filter.mp hpP).2 u huP v hvP hpU hpV
  have hShape {v : ℕ} (hvT : v ∈ T) :
      ∃ (j : ℕ) (C : Finset ℕ), C ⊆ free b ∪ S ∧ (∀ p ∈ C, p ∣ v + 1) ∧
        v + 1 = 2 ^ (padicValNat 2 (v + 1)) * 11 ^ j * (∏ p ∈ C, p) *
          ∏ p ∈ G.filter (fun p => p ∣ v + 1), p := by
    let w := padicValNat 2 (v + 1)
    let V := (v + 1) / 2 ^ w
    let U := S.filter (fun p => p ∣ V)
    let H := G.filter (fun p => p ∣ v + 1)
    let W := T.filter (fun p => p ∣ V)
    have hV : v + 1 = 2 ^ w * V :=
      (Nat.mul_div_cancel' (pow_padicValNat_dvd : (2 : ℕ) ^ w ∣ v + 1)).symm
    have hVDvd : V ∣ v + 1 := hV.symm ▸ dvd_mul_left V (2 ^ w)
    obtain ⟨j, C, hC, hExact⟩ := core45_exact_odd_successor_support h hS hm4 he4 hb hCore hvT hV
    change V = 11 ^ j * (∏ p ∈ C, p) * ∏ p ∈ W, p at hExact
    have hW : W = U ∪ H := by
      apply Finset.Subset.antisymm
      · intro p hpW
        obtain ⟨hpT, hpV⟩ := Finset.mem_filter.mp hpW
        by_cases hpSmall : p ≤ (10 : ℕ) ^ 45
        · exact Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hpT, hpSmall⟩, hpV⟩)
        · exact Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hpT, lt_of_not_ge hpSmall⟩, hpV.trans hVDvd⟩)
      · intro p hp
        rcases Finset.mem_union.mp hp with hpU | hpH
        · obtain ⟨hpS, hpV⟩ := Finset.mem_filter.mp hpU
          exact Finset.mem_filter.mpr ⟨Finset.mem_of_mem_filter _ hpS, hpV⟩
        · obtain ⟨hpG, hpSucc⟩ := Finset.mem_filter.mp hpH
          obtain ⟨hpPrime, hpTwo⟩ := hP p (hGP hpG)
          exact Finset.mem_filter.mpr ⟨Finset.mem_of_mem_filter _ hpG,
            (prime_dvd_successor_iff_dvd_odd_part hpPrime hpTwo hV).mp hpSucc⟩
    have hUH : Disjoint U H := Finset.disjoint_left.mpr fun p hpU hpH =>
      (Finset.mem_filter.mp (Finset.mem_of_mem_filter _ hpH : p ∈ G)).2.not_ge
        (Finset.mem_filter.mp (Finset.mem_of_mem_filter _ hpU : p ∈ S)).2
    have hUS : U ⊆ S := Finset.filter_subset _ _
    have hCU : Disjoint C U := hFreeDisjoint.mono hC hUS
    refine ⟨j, C ∪ U, Finset.union_subset_union hC hUS, ?_, ?_⟩
    · intro p hp
      rcases Finset.mem_union.mp hp with hpC | hpU
      · apply Nat.dvd_trans _ hVDvd
        rw [hExact]
        exact ((Finset.dvd_prod_of_mem id hpC).mul_left _).mul_right _
      · exact (Finset.mem_filter.mp hpU).2.trans hVDvd
    · calc
        v + 1 = 2 ^ w * V := hV
        _ = 2 ^ w * 11 ^ j * (∏ p ∈ C ∪ U, p) * ∏ p ∈ H, p := by
          rw [hExact, hW, Finset.prod_union hUH, Finset.prod_union hCU]
          ac_rfl
  have hYProd : (∏ p ∈ E, p) = Y :=
    (core45_nine_large_seed_support_at_twenty h hS hm4 he4 hb hCore hCount hNine).2
  obtain ⟨y, hSingleton⟩ := Finset.card_eq_one.mp hOne
  have hyE : y ∈ E := hSingleton.symm ▸ Finset.mem_singleton_self y
  rw [hSingleton, Finset.prod_singleton] at hYProd
  have hYG : Y ∈ G := Finset.mem_of_mem_filter _ (hYProd ▸ hyE : Y ∈ E)
  have hYT : Y ∈ T := Finset.mem_of_mem_filter _ hYG
  have hYP : Y ∈ P := hGP hYG
  have hrN : r ∈ N := by simp [hNodes]
  have hsN : s ∈ N := by simp [hNodes]
  have hGT : G ⊆ T := Finset.filter_subset _ _
  have hNG : N ⊆ G := Finset.filter_subset _ _
  have hrT : r ∈ T := hGT (hNG hrN)
  have hsT : s ∈ T := hGT (hNG hsN)
  have hrP : r ∈ P := hGP (hNG hrN)
  have hsP : s ∈ P := hGP (hNG hsN)
  have hNCard : N.card = 2 := Finset.card_eq_two.mpr ⟨r, s, hDistinct, hNodes⟩
  have hRN : R = N :=
    core45_nine_two_nonseeds_both_supplied_by_single_eleven h hS hm4 he4 hb hCore hCount hNine hOne hNCard
  have hSupplied {p : ℕ} (hpN : p ∈ N) : p ∣ Y + 1 :=
    (Finset.mem_filter.mp (hRN.symm ▸ hpN : p ∈ R)).2
  have hLargeY : G.filter (fun p => p ∣ Y + 1) = N := by
    apply Finset.Subset.antisymm
    · intro p hp
      obtain ⟨hpG, hpY⟩ := Finset.mem_filter.mp hp
      exact hNonseed hpG hYP hpY
    · exact fun p hp => Finset.mem_filter.mpr ⟨hNG hp, hSupplied hp⟩
  change e % 4 = 2 at he4
  have h122 : 122 ∣ (1 + 11 ^ e : ℕ) := by
    rw [Nat.add_comm 1]
    exact (by decide : 122 ∣ (11 : ℕ) ^ (2 * 1) + 1).trans
      (pow_add_one_dvd_of_odd_index he4 (by decide : Odd 1) (one_dvd _))
  have hYRaw : 122 * Y = 1 + 11 ^ e := Nat.mul_div_cancel' h122
  have hYSeed : Y ∣ (1 + 11 ^ e : ℕ) := hYRaw ▸ dvd_mul_left Y 122
  have hYne {v : ℕ} (hvN : v ∈ N) : Y ≠ v := fun hEq =>
    (Finset.mem_filter.mp hvN).2.2 (hEq ▸ hYSeed)
  have hLargeOfNonseed {v : ℕ} (hvN : v ∈ N) : G.filter (fun p => p ∣ v + 1) = ∅ := by
    apply Finset.Subset.antisymm _ (Finset.empty_subset _)
    intro p hp
    obtain ⟨hpG, hpV⟩ := Finset.mem_filter.mp hp
    have hvP : v ∈ P := hGP (hNG hvN)
    exact (hYne hvN (hSource (hGP hpG) hYP hvP (hSupplied (hNonseed hpG hvP hpV)) hpV)).elim
  obtain ⟨i, U, hU, hUDvd, hYShape⟩ := hShape hYT
  obtain ⟨j, V, hV, hVDvd, hRShape⟩ := hShape hrT
  obtain ⟨k, W, hW, hWDvd, hSShape⟩ := hShape hsT
  have hYWeight : padicValNat 2 (Y + 1) = 1 :=
    binary_weight_of_even_seed (a := 11) (j := e) (hP Y hYP).1 (hP Y hYP).2 (by omega)
      (by simpa only [Nat.add_comm] using hYSeed)
  have hElevenSucc : ¬ 11 ∣ Y + 1 := by
    intro hd
    have hSum : 11 ∣ (11 : ℕ) ^ e + 123 := by
      have hScaled := hd.mul_left 122
      rw [Nat.mul_add, Nat.mul_one, hYRaw] at hScaled
      rwa [show 1 + 11 ^ e + 122 = (11 : ℕ) ^ e + 123 by omega] at hScaled
    have hElevenPow : 11 ∣ (11 : ℕ) ^ e := by
      simpa only [pow_one] using (pow_dvd_pow 11 (show 1 ≤ e by omega))
    exact (by decide : ¬ 11 ∣ (123 : ℕ)) ((Nat.dvd_add_iff_right hElevenPow).mpr hSum)
  have hi : i = 0 := by
    by_contra hi
    have hiPow : 11 ∣ (11 : ℕ) ^ i := by
      simpa only [pow_one] using (pow_dvd_pow 11 (show 1 ≤ i by omega))
    rw [hYShape] at hElevenSucc
    exact hElevenSucc (((hiPow.mul_left _).mul_right _).mul_right _)
  have hSeparate {u v : ℕ} {L K : Finset ℕ} (huP : u ∈ P) (hvP : v ∈ P)
      (huv : u ≠ v) (hL : L ⊆ free b ∪ S)
      (hLDvd : ∀ p ∈ L, p ∣ u + 1) (hKDvd : ∀ p ∈ K, p ∣ v + 1) : Disjoint L K :=
    Finset.disjoint_left.mpr fun p hpL hpK =>
      huv (hSource (hFreeSmall (hL hpL)) huP hvP (hLDvd p hpL) (hKDvd p hpK))
  have hUV := hSeparate hYP hrP (hYne hrN) hU hUDvd hVDvd
  have hUW := hSeparate hYP hsP (hYne hsN) hU hUDvd hWDvd
  have hVW := hSeparate hrP hsP hDistinct hV hVDvd hWDvd
  have hUVW : Disjoint (U ∪ V) W := Finset.disjoint_left.mpr fun p hpUV hpW =>
    (Finset.mem_union.mp hpUV).elim (fun hpU => Finset.disjoint_left.mp hUW hpU hpW)
      (fun hpV => Finset.disjoint_left.mp hVW hpV hpW)
  let A := ∏ p ∈ U, p
  let D := ∏ p ∈ V, p
  let F := ∏ p ∈ W, p
  have hPositive {L : Finset ℕ} (hL : L ⊆ free b ∪ S) : 0 < ∏ p ∈ L, p :=
    Finset.prod_pos fun p hp => (hP p (hFreeSmall (hL hp))).1.pos
  have hJoint {power : ℕ} (hBound : (∏ p ∈ S, p) ≤ 10 ^ power) : A * D * F ≤ 10 ^ (192 + power) := calc
    _ = ∏ p ∈ (U ∪ V) ∪ W, p := by rw [Finset.prod_union hUVW, Finset.prod_union hUV]
    _ ≤ ∏ p ∈ free b ∪ S, p :=
      Finset.prod_le_prod_of_subset_of_one_le' (Finset.union_subset (Finset.union_subset hU hV) hW)
        (fun p hp _ => (hP p (hFreeSmall hp)).1.pos)
    _ = (∏ p ∈ free b, p) * ∏ p ∈ S, p := Finset.prod_union hFreeDisjoint
    _ ≤ 10 ^ 192 * 10 ^ power := Nat.mul_le_mul (core45_free_product_le b hb) hBound
    _ = _ := (pow_add 10 192 power).symm
  have hProfile := core45_nine_or_ten_large_profiles_at_twenty h hS hm4 he4 hb hCore hCount hNine.ge
  have hSBound := hProfile.2.2.2.1
  change (∏ p ∈ S, p) ≤ 10 ^ (45 * (10 - G.card) + 271) at hSBound
  rw [hNine] at hSBound
  refine ⟨A, D, F, j, k, hPositive hU, hPositive hV, hPositive hW, hJoint hSBound, ?_, ?_, ?_, ?_⟩
  · intro hAbsent
    have hFar := hProfile.2.2.2.2 hAbsent
    change (∏ p ∈ S, p) ≤ 10 ^ (45 * (10 - G.card) + 250) at hFar
    rw [hNine] at hFar
    exact hJoint hFar
  · have hrNotS : r ∉ ({s} : Finset ℕ) := by simpa only [Finset.mem_singleton] using hDistinct
    simpa only [hYWeight, hi, pow_one, pow_zero, mul_one, hLargeY, hNodes,
      Finset.prod_insert hrNotS, Finset.prod_singleton, A, mul_assoc] using hYShape
  · simpa only [hLargeOfNonseed hrN, Finset.prod_empty, mul_one, D] using hRShape
  · simpa only [hLargeOfNonseed hsN, Finset.prod_empty, mul_one, F] using hSShape

#print axioms core45_nine_two_nonseed_direct_cofactors

end OMA.Erdos1052Z11NineTwoNonseedDirectCofactors
