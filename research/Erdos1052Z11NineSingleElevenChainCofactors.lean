import Erdos1052Z11FarNineBinaryRemainingWindow
import Erdos1052Z11AtMostTenLargeAtTwenty
import Erdos1052Z11BinarySuccessorFreeSupport
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineSingleElevenChainCofactors

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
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

/-- For a two-link chain starting at the unique eleven factor, the two odd
cofactors have disjoint support in the free core and small exteriors. -/
theorem core45_nine_single_eleven_chain_cofactors {n b r s : ℕ}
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
      r ∣ Y + 1 → ¬ s ∣ Y + 1 → s ∣ r + 1 →
      ∃ A D j : ℕ, A ≤ 10 ^ 508 ∧ A * D ≤ 10 ^ 508 ∧ Y + 1 = 2 * A * r ∧
        r + 1 = 2 ^ (padicValNat 2 (r + 1)) * 11 ^ j * D * s := by
  intro P T G m e Y E N hCount hNine hOne hNodes _ hrY hNotSY hsR
  let S := T.filter (fun p => p ≤ 10 ^ 45)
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
  have hShape {v a : ℕ} (hvT : v ∈ T) (haG : a ∈ G) (haSucc : a ∣ v + 1)
      (hOnly : ∀ p ∈ G, p ∣ v + 1 → p = a) :
      ∃ (j : ℕ) (C : Finset ℕ), C ⊆ free b ∪ S ∧ (∀ p ∈ C, p ∣ v + 1) ∧
        v + 1 = 2 ^ (padicValNat 2 (v + 1)) * 11 ^ j * (∏ p ∈ C, p) * a := by
    let w := padicValNat 2 (v + 1)
    let V := (v + 1) / 2 ^ w
    let U := S.filter (fun p => p ∣ V)
    let W := T.filter (fun p => p ∣ V)
    have hV : v + 1 = 2 ^ w * V :=
      (Nat.mul_div_cancel' (pow_padicValNat_dvd : (2 : ℕ) ^ w ∣ v + 1)).symm
    have hVDvd : V ∣ v + 1 := hV.symm ▸ dvd_mul_left V (2 ^ w)
    obtain ⟨haPrime, haTwo⟩ := hP a (hGP haG)
    have haV := (prime_dvd_successor_iff_dvd_odd_part haPrime haTwo hV).mp haSucc
    obtain ⟨j, F, hF, hExact⟩ := core45_exact_odd_successor_support h hS hm4 he4 hb hCore hvT hV
    change V = 11 ^ j * (∏ p ∈ F, p) * ∏ p ∈ W, p at hExact
    have hW : W = insert a U := by
      apply Finset.Subset.antisymm
      · intro p hpW
        obtain ⟨hpT, hpV⟩ := Finset.mem_filter.mp hpW
        by_cases hpSmall : p ≤ (10 : ℕ) ^ 45
        · exact Finset.mem_insert_of_mem
            (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hpT, hpSmall⟩, hpV⟩)
        · have hpG : p ∈ G := Finset.mem_filter.mpr ⟨hpT, lt_of_not_ge hpSmall⟩
          exact Finset.mem_insert.mpr (Or.inl (hOnly p hpG (hpV.trans hVDvd)))
      · intro p hp
        rcases Finset.mem_insert.mp hp with rfl | hpU
        · exact Finset.mem_filter.mpr ⟨Finset.mem_of_mem_filter _ haG, haV⟩
        · obtain ⟨hpS, hpV⟩ := Finset.mem_filter.mp hpU
          exact Finset.mem_filter.mpr ⟨Finset.mem_of_mem_filter _ hpS, hpV⟩
    have haU : a ∉ U := fun haU => (Finset.mem_filter.mp haG).2.not_ge
      (Finset.mem_filter.mp (Finset.mem_of_mem_filter _ haU : a ∈ S)).2
    have hUS : U ⊆ S := Finset.filter_subset _ _
    have hDisjoint : Disjoint F U := hFreeDisjoint.mono hF hUS
    refine ⟨j, F ∪ U, Finset.union_subset_union hF hUS, ?_, ?_⟩
    · intro p hp
      rcases Finset.mem_union.mp hp with hpF | hpU
      · apply Nat.dvd_trans _ hVDvd
        rw [hExact]
        exact ((Finset.dvd_prod_of_mem id hpF).mul_left _).mul_right _
      · exact (Finset.mem_filter.mp hpU).2.trans hVDvd
    · calc
        v + 1 = 2 ^ w * V := hV
        _ = 2 ^ w * 11 ^ j * (∏ p ∈ F ∪ U, p) * a := by
          rw [hExact, hW, Finset.prod_insert haU, Finset.prod_union hDisjoint]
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
  have hrG : r ∈ G := Finset.mem_of_mem_filter _ hrN
  have hsG : s ∈ G := Finset.mem_of_mem_filter _ hsN
  have hrT : r ∈ T := Finset.mem_of_mem_filter _ hrG
  have hrP : r ∈ P := hGP hrG
  have hNodeCases {p : ℕ} (hpN : p ∈ N) : p = r ∨ p = s := by
    simpa only [hNodes, Finset.mem_insert, Finset.mem_singleton] using hpN
  have hOnlyY {p : ℕ} (hpG : p ∈ G) (hpSucc : p ∣ Y + 1) : p = r := by
    rcases hNodeCases (hNonseed hpG hYP hpSucc) with hr | hs
    · exact hr
    · exact (hNotSY (hs ▸ hpSucc)).elim
  have hOnlyR {p : ℕ} (hpG : p ∈ G) (hpSucc : p ∣ r + 1) : p = s := by
    rcases hNodeCases (hNonseed hpG hrP hpSucc) with hr | hs
    · have hDvdOne : r ∣ 1 := (Nat.dvd_add_iff_right (dvd_refl r)).mpr (hr ▸ hpSucc)
      exact ((hP r hrP).1.ne_one (Nat.dvd_one.mp hDvdOne)).elim
    · exact hs
  obtain ⟨i, U, hU, hUDvd, hYShape⟩ := hShape hYT hrG hrY (fun _ hp hd => hOnlyY hp hd)
  obtain ⟨j, V, hV, hVDvd, hRShape⟩ := hShape hrT hsG hsR (fun _ hp hd => hOnlyR hp hd)
  change e % 4 = 2 at he4
  have h122 : 122 ∣ (1 + 11 ^ e : ℕ) := by
    rw [Nat.add_comm 1]
    exact (by decide : 122 ∣ (11 : ℕ) ^ (2 * 1) + 1).trans
      (pow_add_one_dvd_of_odd_index he4 (by decide : Odd 1) (one_dvd _))
  have hYRaw : 122 * Y = 1 + 11 ^ e := Nat.mul_div_cancel' h122
  have hYSeed : Y ∣ (1 + 11 ^ e : ℕ) := hYRaw ▸ dvd_mul_left Y 122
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
  have hYr : Y ≠ r := fun hEq => (Finset.mem_filter.mp hrN).2.2 (hEq ▸ hYSeed)
  have hDisjoint : Disjoint U V := Finset.disjoint_left.mpr fun p hpU hpV => by
    have hpP : p ∈ P := hFreeSmall (hU hpU)
    obtain ⟨hpPrime, hpTwo⟩ := hP p hpP
    exact hYr (hUnique p hpPrime hpTwo (Finset.mem_filter.mp hpP).2
      Y hYP r hrP (hUDvd p hpU) (hVDvd p hpV))
  let A := ∏ p ∈ U, p
  let D := ∏ p ∈ V, p
  have hDPos : 0 < D := Finset.prod_pos fun p hp => (hP p (hFreeSmall (hV hp))).1.pos
  have hProfile := core45_nine_or_ten_large_profiles_at_twenty h hS hm4 he4 hb hCore hCount hNine.ge
  have hSBound := hProfile.2.2.2.1
  change (∏ p ∈ S, p) ≤ 10 ^ (45 * (10 - G.card) + 271) at hSBound
  rw [hNine] at hSBound
  have hJoint : A * D ≤ 10 ^ 508 := calc
    _ = ∏ p ∈ U ∪ V, p := (Finset.prod_union hDisjoint).symm
    _ ≤ ∏ p ∈ free b ∪ S, p :=
      Finset.prod_le_prod_of_subset_of_one_le' (Finset.union_subset hU hV)
        (fun p hp _ => (hP p (hFreeSmall hp)).1.pos)
    _ = (∏ p ∈ free b, p) * ∏ p ∈ S, p := Finset.prod_union hFreeDisjoint
    _ ≤ 10 ^ 192 * 10 ^ 316 := Nat.mul_le_mul (core45_free_product_le b hb) hSBound
    _ = _ := (pow_add 10 192 316).symm
  refine ⟨A, D, j, (Nat.le_mul_of_pos_right A hDPos).trans hJoint, hJoint, ?_, hRShape⟩
  simpa only [hYWeight, hi, pow_one, pow_zero, mul_one] using hYShape

#print axioms core45_nine_single_eleven_chain_cofactors

end OMA.Erdos1052Z11NineSingleElevenChainCofactors
