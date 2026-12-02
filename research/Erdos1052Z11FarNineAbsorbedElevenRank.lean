import Erdos1052Z11FarEighteenDenominatorModel
import Erdos1052Z11MixedDenominatorFourFactorProduct
import Erdos1052OddIndexPowerDivisibility
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarNineAbsorbedElevenRank

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11FarEighteenDenominatorModel (core45_denominator_model_of_exterior_prefix)
open OMA.Erdos1052Z11MixedDenominatorFourFactorProduct (mixed_denominator_factor_product_le_of_large_of_card)
open OMA.Erdos1052OddIndexPowerDivisibility (pow_add_one_dvd_of_odd_index)
open private W from Erdos1052Z11Without240283

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 11500000
set_option exponentiation.threshold 5000

/-- Absorb known large short-block factors into the finite denominator prefix,
allowing the eleven seed to have small exterior factors. -/
theorem eleven_exponent_of_absorbed_short_factors_far {n b a w : ℕ} {F : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let C := coreWith2179742219647188991 b
    let T := P \ C
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let e := n.factorization 11
    let Y := (1 + 11 ^ e) / 122
    let E := G.filter (fun p => p ∣ Y)
    let r := (G \ F).card + 1
    F ⊆ E → (∏ p ∈ F, p) ≤ 11 ^ a → Y ≤ 10 ^ 295 * (∏ p ∈ E, p) → (∏ p ∈ S, p) ≤ 10 ^ 295 →
    r ≤ 8 → 2 ^ (r - 1) ≤ w → 2 ^ r - 2 ^ (r - (E \ F).card) ≤ w →
    e ≤ 3 + 284 + a + (a + 473) * w := by
  intro P C T S G e Y E r hFE hFP hEP hSP hr hRankLo hRankHi
  let U := S ∪ F
  let Q : ℕ := 11 ^ e
  let L : ℕ := 11 ^ (a + 473)
  let R := ∏ p ∈ C ∪ U, W p
  let D := insert (2 ^ padicValNat 2 n) (insert Q (T \ U))
  have h122 : 122 ∣ 1 + Q := by
    change 122 ∣ 1 + (11 : ℕ) ^ e
    rw [Nat.add_comm 1]
    exact (by decide : 122 ∣ (11 : ℕ) ^ (2 * 1) + 1).trans
      (pow_add_one_dvd_of_odd_index he4 (by decide : Odd 1) (one_dvd _))
  have hFG : F ⊆ G := hFE.trans (Finset.filter_subset _ _)
  have hUT : U ⊆ T :=
    Finset.union_subset (Finset.filter_subset _ _) (hFG.trans (Finset.filter_subset _ _))
  have hDis : Disjoint S F := Finset.disjoint_left.mpr fun p hpS hpF =>
    (Finset.mem_filter.mp (hFG hpF)).2.not_ge (Finset.mem_filter.mp hpS).2
  have hUP : (∏ p ∈ U, p) ≤ 10 ^ 295 * 11 ^ a := by
    rw [Finset.prod_union hDis]
    exact Nat.mul_le_mul hSP hFP
  have hSplit : T \ U = G \ F := by
    ext p
    simp only [U, S, G, Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨hp,hNot⟩
      exact ⟨⟨hp, lt_of_not_ge fun hpS => hNot (Or.inl ⟨hp,hpS⟩)⟩, fun hpF => hNot (Or.inr hpF)⟩
    · rintro ⟨⟨hp,hpBig⟩,hNotF⟩
      exact ⟨hp, fun hIn => hIn.elim (fun hSmall => hpBig.not_ge hSmall.2) hNotF⟩
  obtain ⟨hDCard,hDPos,hRNonneg,hRDen,hBalance⟩ :=
    core45_denominator_model_of_exterior_prefix h hS hm4 he4 hb hCore hUT hUP
  change D.card = (T \ U).card + 2 at hDCard
  have hCard : D.card = r + 1 := by simp only [hDCard,hSplit,r]
  change R.den ≤ 10 ^ 194 * (10 ^ 295 * 11 ^ a) at hRDen
  have hQMem : Q ∈ D := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hQNot : Q ∉ G := by
    intro hp
    have hPrime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase
      (Finset.mem_of_mem_filter _ (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).1).1))
    change Nat.Prime (11 ^ e) at hPrime
    have hOne := ((Nat.Prime.pow_eq_iff (a := 11) (k := e) hPrime).mp rfl).2
    change e % 4 = 2 at he4
    omega
  have hRest : E \ F ⊆ D.erase Q := by
    intro p hp
    obtain ⟨hpE,hpF⟩ := Finset.mem_sdiff.mp hp
    have hpG := Finset.mem_of_mem_filter _ hpE
    refine Finset.mem_erase.mpr ⟨fun hEq => hQNot (hEq ▸ hpG), ?_⟩
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (hSplit.symm ▸ Finset.mem_sdiff.mpr ⟨hpG,hpF⟩))
  have hFactor : Q ≤ 122 * 11 ^ 284 * 11 ^ a * ∏ p ∈ E \ F, p := calc
    Q ≤ 1 + Q := Nat.le_add_left _ _
    _ = 122 * Y := (Nat.mul_div_cancel' h122).symm
    _ ≤ 122 * (10 ^ 295 * (∏ p ∈ E, p)) := Nat.mul_le_mul_left _ hEP
    _ = 122 * 10 ^ 295 * (∏ p ∈ F, p) * ∏ p ∈ E \ F, p := by
      rw [← Finset.prod_sdiff hFE]
      ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (by decide +kernel : (10 : ℕ) ^ 295 ≤ 11 ^ 284)) hFP)
  have hCoeff : 2 * (2 ^ (r + 1) - 1) ≤ 1022 := by
    have hPow : (2 : ℕ) ^ (r + 1) ≤ 512 :=
      Nat.pow_le_pow_right (by decide) (show r + 1 ≤ 9 by omega)
    omega
  have hScale : 2 * (2 ^ (r + 1) - 1) * R.den < L := calc
    _ ≤ 1022 * (10 ^ 194 * (10 ^ 295 * 11 ^ a)) := Nat.mul_le_mul hCoeff hRDen
    _ = (1022 * (10 ^ 194 * 10 ^ 295)) * 11 ^ a := by ac_rfl
    _ < 11 ^ 473 * 11 ^ a := by
      exact Nat.mul_lt_mul_of_pos_right (by decide +kernel) (by positivity)
    _ = L := by rw [← pow_add, Nat.add_comm 473]
  have hLPos : 0 < L := by dsimp only [L]; positivity
  have hQBound : Q ≤ 11 ^ (3 + 284 + a + (a + 473) * w) := by
    by_cases hLarge : L ^ (2 ^ (r - 1)) ≤ Q
    · have hProduct := mixed_denominator_factor_product_le_of_large_of_card
        hCard hQMem hLarge hRest hDPos hRNonneg hScale hBalance
      have hBound : (∏ p ∈ E \ F, p) ≤ L ^ w :=
        hProduct.trans (Nat.pow_le_pow_right hLPos hRankHi)
      calc
        _ ≤ 122 * 11 ^ 284 * 11 ^ a * ∏ p ∈ E \ F, p := hFactor
        _ ≤ 11 ^ 3 * 11 ^ 284 * 11 ^ a * L ^ w :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 122 ≤ (11 : ℕ) ^ 3))) hBound
        _ = _ := by simp only [L, ← pow_mul, ← pow_add]
    · calc
        Q ≤ L ^ (2 ^ (r - 1)) := (lt_of_not_ge hLarge).le
        _ ≤ L ^ w := Nat.pow_le_pow_right hLPos hRankLo
        _ = 11 ^ ((a + 473) * w) := by rw [← pow_mul]
        _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  by_contra! hGt
  exact hQBound.not_gt (Nat.pow_lt_pow_right (by decide) hGt)

#print axioms eleven_exponent_of_absorbed_short_factors_far

end OMA.Erdos1052Z11FarNineAbsorbedElevenRank
