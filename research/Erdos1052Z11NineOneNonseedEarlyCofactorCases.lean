import Erdos1052Z11NineSophieEarlyBlockBounds
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineOneNonseedEarlyCofactorCases

open scoped BigOperators
open OMA.Erdos1052Z11NineSophieEarlyBlockBounds
  (early_two_factor_opposite_cofactor_bound early_three_factor_cofactor_bounds)
open private plusBlock minusBlock from Erdos1052Z11EarlyBinarySophieComposites

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 16000000
set_option exponentiation.threshold 6000

/-- The clean Sophie blocks exclude five binary factors and leave a
restricted joint cofactor budget for the three other primes with six. -/
theorem early_clean_block_cofactor_cases {u : ℕ} {B G : Finset ℕ} {cf j : ℕ → ℕ}
    (huLo : 2657 ≤ u) (huHi : u ≤ 4156) (huOdd : Odd u)
    (hBG : B ⊆ G) (hPositive : ∀ v ∈ G, 0 < cf v)
    (hPosB : ∀ v ∈ B, 0 < v)
    (hShape : ∀ v ∈ B, v + 1 = 2 * 11 ^ j v * cf v)
    (hBudget : (∏ v ∈ G, cf v) ≤ 10 ^ 508) :
    let Q (sign : Bool) := if sign then plusBlock u else minusBlock u
    let F (sign : Bool) := (Q sign).primeFactors
    Disjoint (F true) (F false) → F true ∪ F false = B →
    (∀ sign, (∏ v ∈ F sign, v) = Q sign) →
    (∀ sign, ∃ p q, p ∈ F sign ∧ q ∈ F sign ∧ p ≠ q ∧ j p ≤ 3 ∧ j q ≤ 498) →
      B.card ≠ 5 ∧ (B.card = 6 → (∏ v ∈ G \ B, cf v) ≤ 2 ^ 638) := by
  intro Q F hDisj hUnion hProd hLowPairs
  have hFB (sign : Bool) : F sign ⊆ B := by
    cases sign
    · exact hUnion ▸ Finset.subset_union_right
    · exact hUnion ▸ Finset.subset_union_left
  have hOppDisj (sign : Bool) : Disjoint (F sign) (F (!sign)) := by
    cases sign
    · exact hDisj.symm
    · exact hDisj
  have hOppSub (sign : Bool) : F (!sign) ⊆ G \ F sign := by
    intro v hv
    exact Finset.mem_sdiff.mpr ⟨hBG (hFB (!sign) hv),
      fun hvF => Finset.disjoint_left.mp (hOppDisj sign) hvF hv⟩
  have hRestSub (sign : Bool) : G \ B ⊆ G \ F sign := by
    intro v hv
    obtain ⟨hvG, hvB⟩ := Finset.mem_sdiff.mp hv
    exact Finset.mem_sdiff.mpr ⟨hvG, fun hvF => hvB (hFB sign hvF)⟩
  have hMono {A D : Finset ℕ} (hAD : A ⊆ D) (hDG : D ⊆ G) :
      (∏ v ∈ A, cf v) ≤ ∏ v ∈ D, cf v :=
    Finset.prod_le_prod_of_subset_of_one_le' hAD
      (fun v hv _ => Nat.succ_le_of_lt (hPositive v (hDG hv)))
  have hSum : (F true).card + (F false).card = B.card := by
    rw [← hUnion, Finset.card_union_of_disjoint hDisj]
  have hAtLeastTwo (sign : Bool) : 2 ≤ (F sign).card := by
    obtain ⟨p, q, hp, hq, hpq, _, _⟩ := hLowPairs sign
    have hSub : ({p, q} : Finset ℕ) ⊆ F sign :=
      Finset.insert_subset hp (Finset.singleton_subset_iff.mpr hq)
    have hCard := Finset.card_le_card hSub
    rwa [Finset.card_pair hpq] at hCard
  have hPairCap (sign : Bool) (hCard : (F sign).card = 2) :
      (∏ v ∈ G \ F sign, cf v) ≤ 2 ^ 638 ∧
      (u ≤ 2788 → (∏ v ∈ G \ F sign, cf v) ≤ 2 ^ 465) := by
    obtain ⟨p, q, hp, hq, hpq, hpLow, hqLow⟩ := hLowPairs sign
    have hSub : ({p, q} : Finset ℕ) ⊆ F sign :=
      Finset.insert_subset hp (Finset.singleton_subset_iff.mpr hq)
    have hSet : F sign = {p, q} :=
      (Finset.eq_of_subset_of_card_le hSub (by rw [hCard, Finset.card_pair hpq])).symm
    have hProduct : Q sign = p * q := by
      rw [← hProd sign, hSet, Finset.prod_pair hpq]
    have hProductCf : (∏ v ∈ F sign, cf v) = cf p * cf q := by
      rw [hSet, Finset.prod_pair hpq]
    have hJoint : cf p * cf q * (∏ v ∈ G \ F sign, cf v) ≤ 10 ^ 508 := calc
      _ = (∏ v ∈ G \ F sign, cf v) * (∏ v ∈ F sign, cf v) := by
        rw [hProductCf, Nat.mul_comm]
      _ = ∏ v ∈ G, cf v := Finset.prod_sdiff ((hFB sign).trans hBG)
      _ ≤ _ := hBudget
    exact early_two_factor_opposite_cofactor_bound huLo huHi huOdd sign hProduct
      (hShape p (hFB sign hp)) (hShape q (hFB sign hq)) hpLow hqLow hJoint
  have hTripleCap (sign : Bool) (hCard : (F sign).card = 3) :
      2 ^ 605 < (∏ v ∈ F sign, cf v) ∧
      (u ≤ 2788 → 2 ^ 465 < (∏ v ∈ F sign, cf v)) ∧
      (2789 ≤ u → 2 ^ 638 < (∏ v ∈ F sign, cf v)) := by
    obtain ⟨p, _, hp, _, _, hpLow, _⟩ := hLowPairs sign
    exact early_three_factor_cofactor_bounds huLo huHi huOdd sign hCard (hProd sign)
      (fun v hv => hPosB v (hFB sign hv)) (fun v hv => hShape v (hFB sign hv))
      ⟨p, hp, hpLow⟩
  refine ⟨?_, ?_⟩
  · intro hFive
    have hImpossible (sign : Bool) (hPair : (F sign).card = 2)
        (hTriple : (F (!sign)).card = 3) : False := by
      have hPairBound := hPairCap sign hPair
      have hTripleBound := hTripleCap (!sign) hTriple
      have hOppLe := hMono (hOppSub sign) Finset.sdiff_subset
      by_cases hu : u ≤ 2788
      · exact (hTripleBound.2.1 hu).not_ge (hOppLe.trans (hPairBound.2 hu))
      · exact (hTripleBound.2.2 (by omega)).not_ge (hOppLe.trans hPairBound.1)
    have hTwoTrue := hAtLeastTwo true
    have hTwoFalse := hAtLeastTwo false
    by_cases hTwo : (F true).card = 2
    · exact hImpossible true hTwo (by change (F false).card = 3; omega)
    · exact hImpossible false (by omega) (by change (F true).card = 3; omega)
  · intro hSix
    by_cases hTwoTrue : (F true).card = 2
    · exact (hMono (hRestSub true) Finset.sdiff_subset).trans (hPairCap true hTwoTrue).1
    by_cases hTwoFalse : (F false).card = 2
    · exact (hMono (hRestSub false) Finset.sdiff_subset).trans (hPairCap false hTwoFalse).1
    have hPosTrue := hAtLeastTwo true
    have hPosFalse := hAtLeastTwo false
    have hTrue := (hTripleCap true (by omega)).1
    have hFalse := (hTripleCap false (by omega)).1
    have hBinaryCofactors : (2 : ℕ) ^ 1210 ≤ ∏ v ∈ B, cf v := by
      rw [← hUnion, Finset.prod_union hDisj, show 1210 = 605 + 605 by decide, pow_add]
      exact Nat.mul_le_mul hTrue.le hFalse.le
    have hSplit : (∏ v ∈ B, cf v) * (∏ v ∈ G \ B, cf v) = ∏ v ∈ G, cf v := by
      rw [Nat.mul_comm]
      exact Finset.prod_sdiff hBG
    have hScaled : 2 ^ 1210 * (∏ v ∈ G \ B, cf v) ≤ 2 ^ 1210 * 2 ^ 638 := calc
      _ ≤ (∏ v ∈ B, cf v) * (∏ v ∈ G \ B, cf v) :=
        Nat.mul_le_mul_right _ hBinaryCofactors
      _ ≤ 10 ^ 508 := hSplit.trans_le hBudget
      _ ≤ _ := by decide +kernel
    exact Nat.le_of_mul_le_mul_left hScaled (Nat.pow_pos Nat.zero_lt_two)

#print axioms early_clean_block_cofactor_cases

end OMA.Erdos1052Z11NineOneNonseedEarlyCofactorCases
