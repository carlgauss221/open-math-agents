import Erdos1052Z11NearLastSmallSeedSuccessor

namespace OMA.Erdos1052Z11NearLastSmallCoreFactorBudget

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open OMA.Erdos1052Z11NearMinimumSupport (availableFactors available_factors_data)
open OMA.Erdos1052Z11NearLastSmallSeedSuccessor (nearLastSmallAvailableFactors)

set_option maxRecDepth 12000
set_option maxHeartbeats 4500000

/-- The successor bound allows at most two core factors with one earlier
non-close exterior factor. Two earlier non-close factors use the full budget. -/
theorem near_last_small_core_factor_budget {b c a j x : ℕ} {U F : Finset ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hFloor : ∀ d ∈ U.erase c, 25364273089539473407 ≤ d)
    (hF : F ⊆ nearLastSmallAvailableFactors b c U)
    (ha : 0 < a) (hx : x ≤ 10 ^ 45 - 36)
    (hEq : x + 1 = 2 ^ a * 11 ^ j * ∏ d ∈ F, d) :
    ((F ∩ U.erase c).card = 1 → (F \ U.erase c).card ≤ 2) ∧
      ((F ∩ U.erase c).card = 2 → F ⊆ U.erase c) := by
  let V := U.erase c
  let J := F ∩ V
  let K := F \ V
  obtain ⟨_,_,_,_,hAvailable⟩ := available_factors_data hb hc
  have hKFloor (d : ℕ) (hd : d ∈ K) : 907039141 ≤ d := by
    obtain ⟨hdF,hdOut⟩ := Finset.mem_sdiff.mp hd
    have hdAvailable : d ∈ availableFactors b c ∪ V := (Finset.mem_filter.mp (hF hdF)).1
    exact hAvailable d ((Finset.mem_union.mp hdAvailable).resolve_right hdOut)
  have hKLower : (907039141 : ℕ) ^ K.card ≤ ∏ d ∈ K, d := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod' hKFloor
  have hJLower : (25364273089539473407 : ℕ) ^ J.card ≤ ∏ d ∈ J, d := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod' (fun d hd => hFloor d (Finset.mem_inter.mp hd).2)
  have hK : F \ J = K := by
    ext d
    simp only [J,K,Finset.mem_sdiff,Finset.mem_inter]
    tauto
  have hProduct : (∏ d ∈ K, d) * (∏ d ∈ J, d) = ∏ d ∈ F, d := by
    rw [← hK]
    exact Finset.prod_sdiff Finset.inter_subset_left
  have hTwo : (2 : ℕ) ≤ 2 ^ a := by
    simpa only [pow_one] using Nat.pow_le_pow_right Nat.zero_lt_two ha
  have hScale : (2 : ℕ) ≤ 2 ^ a * 11 ^ j :=
    hTwo.trans (Nat.le_mul_of_pos_right _ (by positivity))
  have hSuccessor :
      (2 : ℕ) * 907039141 ^ K.card * 25364273089539473407 ^ J.card ≤ x + 1 := calc
    _ = 2 * (907039141 ^ K.card * 25364273089539473407 ^ J.card) := mul_assoc _ _ _
    _ ≤ (2 ^ a * 11 ^ j) * ((∏ d ∈ K, d) * (∏ d ∈ J, d)) :=
      Nat.mul_le_mul hScale (Nat.mul_le_mul hKLower hJLower)
    _ = x + 1 := by rw [hProduct, ← hEq]
  have hBound {k r : ℕ} (hk : k ≤ K.card) (hr : r ≤ J.card) :
      (2 : ℕ) * 907039141 ^ k * 25364273089539473407 ^ r ≤ 10 ^ 45 - 36 + 1 := by
    have hkPow := Nat.pow_le_pow_right (by decide : 0 < (907039141 : ℕ)) hk
    have hrPow := Nat.pow_le_pow_right (by decide : 0 < (25364273089539473407 : ℕ)) hr
    exact ((Nat.mul_le_mul (Nat.mul_le_mul_left 2 hkPow) hrPow).trans hSuccessor).trans
      (Nat.add_le_add_right hx 1)
  refine ⟨?_,?_⟩
  · intro hOne
    change J.card = 1 at hOne
    change K.card ≤ 2
    by_contra! hMany
    exact (not_le_of_gt (by decide +kernel :
      (10 : ℕ) ^ 45 - 36 + 1 < 2 * 907039141 ^ 3 * 25364273089539473407 ^ 1))
        (hBound (by omega : 3 ≤ K.card) hOne.ge)
  · intro hTwoParents d hdF
    change J.card = 2 at hTwoParents
    by_contra hdOut
    have hKPos : 1 ≤ K.card := Finset.card_pos.mpr ⟨d, Finset.mem_sdiff.mpr ⟨hdF,hdOut⟩⟩
    exact (not_le_of_gt (by decide +kernel :
      (10 : ℕ) ^ 45 - 36 + 1 < 2 * 907039141 ^ 1 * 25364273089539473407 ^ 2))
        (hBound hKPos hTwoParents.ge)

#print axioms near_last_small_core_factor_budget

end OMA.Erdos1052Z11NearLastSmallCoreFactorBudget
