import Erdos1052Z11NineTwoNonseedLowBinaryFactorCut
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineSophieTripleCofactors

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11NineTwoNonseedLowBinaryFactorCut (core45_nine_two_nonseed_binary_successor_cofactor)
open OMA.Erdos1052Z11AtMostTenLargeAtTwenty (core45_nine_or_ten_large_profiles_at_twenty)
open OMA.Erdos1052Z11SophieSourceBudget (core45_free_product_le)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private supported_eleven from Erdos1052Z11UniqueSource862117
open private free free_data from Erdos1052Z11Core45FarSieveData

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 15000000
set_option exponentiation.threshold 1000

/-- The three binary successor cofactors share one budget because their prime supports are disjoint. -/
theorem core45_nine_two_nonseed_binary_triple_cofactors {n b p q r : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let X := (2 ^ m + 1) / 5
    let Y := (1 + 11 ^ e) / 122
    let _S := T.filter (fun p => p ≤ 10 ^ 45)
    let B := G.filter (fun p => p ∣ X)
    let E := G.filter (fun p => p ∣ Y)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 20 → G.card = 9 → E.card = 1 → N.card = 2 →
      p ∈ B → q ∈ B → r ∈ B → p ≠ q → p ≠ r → q ≠ r →
        ∃ j k l A D F : ℕ,
          j ≤ padicValNat 11 (p + 1) ∧ k ≤ padicValNat 11 (q + 1) ∧ l ≤ padicValNat 11 (r + 1) ∧
          0 < A ∧ 0 < D ∧ 0 < F ∧ A * D * F ≤ 10 ^ 508 ∧
          p + 1 = 2 * 11 ^ j * A ∧ q + 1 = 2 * 11 ^ k * D ∧ r + 1 = 2 * 11 ^ l * F := by
  intro P T G m e X Y S B E N hCount hNine hOne hTwo hp hq hr hpq hpr hqr
  obtain ⟨j, hj, U, hU, hpShape, _, _⟩ :=
    core45_nine_two_nonseed_binary_successor_cofactor h hS hm4 he4 hb hCore hCount hNine hOne hTwo hp
  obtain ⟨k, hk, V, hV, hqShape, _, _⟩ :=
    core45_nine_two_nonseed_binary_successor_cofactor h hS hm4 he4 hb hCore hCount hNine hOne hTwo hq
  obtain ⟨l, hl, W, hW, hrShape, _, _⟩ :=
    core45_nine_two_nonseed_binary_successor_cofactor h hS hm4 he4 hb hCore hCount hNine hOne hTwo hr
  obtain ⟨hPrime, hBalance, hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  obtain ⟨_, _, hUnique, _, _, _, _, _⟩ := facts hPrime (supported_eleven (e := e)) hBalance
  have hGP : G ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hBP : B ⊆ P := (Finset.filter_subset _ _).trans hGP
  have hSP : S ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hFreeCore := (free_data b hb).1
  have hFreeSmall : free b ∪ S ⊆ P := Finset.union_subset (hFreeCore.trans hCoreP) hSP
  have hFreeDisjoint : Disjoint (free b) S := Finset.disjoint_left.mpr fun d hdFree hdSmall =>
    (Finset.mem_sdiff.mp (Finset.mem_of_mem_filter _ hdSmall)).2 (hFreeCore hdFree)
  have hSeparate {x y a c : ℕ} {L K : Finset ℕ} (hx : x ∈ B) (hy : y ∈ B) (hxy : x ≠ y)
      (hL : L ⊆ free b ∪ S)
      (hXShape : x + 1 = 2 * 11 ^ a * (∏ d ∈ L, d))
      (hYShape : y + 1 = 2 * 11 ^ c * (∏ d ∈ K, d)) : Disjoint L K := by
    refine Finset.disjoint_left.mpr fun d hdL hdK => ?_
    have hdP := hFreeSmall (hL hdL)
    obtain ⟨hdPrime, hdTwo⟩ := hPrime d hdP
    have hdEleven := (Finset.mem_filter.mp hdP).2
    have hdX : d ∣ x + 1 := by
      rw [hXShape]
      exact (Finset.dvd_prod_of_mem id hdL).mul_left _
    have hdY : d ∣ y + 1 := by
      rw [hYShape]
      exact (Finset.dvd_prod_of_mem id hdK).mul_left _
    exact hxy (hUnique d hdPrime hdTwo hdEleven x (hBP hx) y (hBP hy) hdX hdY)
  have hUV := hSeparate hp hq hpq hU hpShape hqShape
  have hUW := hSeparate hp hr hpr hU hpShape hrShape
  have hVW := hSeparate hq hr hqr hV hqShape hrShape
  have hUVW : Disjoint (U ∪ V) W := Finset.disjoint_union_left.mpr ⟨hUW, hVW⟩
  let A := ∏ d ∈ U, d
  let D := ∏ d ∈ V, d
  let F := ∏ d ∈ W, d
  have hPos {L : Finset ℕ} (hL : L ⊆ free b ∪ S) : 0 < ∏ d ∈ L, d :=
    Finset.prod_pos fun d hd => (hPrime d (hFreeSmall (hL hd))).1.pos
  have hSmall := (core45_nine_or_ten_large_profiles_at_twenty h hS hm4 he4 hb hCore hCount hNine.ge).2.2.2.1
  change (∏ d ∈ S, d) ≤ 10 ^ (45 * (10 - G.card) + 271) at hSmall
  rw [hNine] at hSmall
  have hJoint : A * D * F ≤ 10 ^ 508 := calc
    _ = ∏ d ∈ (U ∪ V) ∪ W, d := by rw [Finset.prod_union hUVW, Finset.prod_union hUV]
    _ ≤ ∏ d ∈ free b ∪ S, d :=
      Finset.prod_le_prod_of_subset_of_one_le' (Finset.union_subset (Finset.union_subset hU hV) hW)
        (fun d hd _ => (hPrime d (hFreeSmall hd)).1.pos)
    _ = (∏ d ∈ free b, d) * ∏ d ∈ S, d := Finset.prod_union hFreeDisjoint
    _ ≤ 10 ^ 192 * 10 ^ 316 := Nat.mul_le_mul (core45_free_product_le b hb) hSmall
    _ = 10 ^ 508 := (pow_add 10 192 316).symm
  exact ⟨j, k, l, A, D, F, hj, hk, hl, hPos hU, hPos hV, hPos hW, hJoint, hpShape, hqShape, hrShape⟩

#print axioms core45_nine_two_nonseed_binary_triple_cofactors

end OMA.Erdos1052Z11NineSophieTripleCofactors
