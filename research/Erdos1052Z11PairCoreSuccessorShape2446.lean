import Erdos1052Z11OddPartShapeThrough4e26
import Erdos1052Z11PairCoreSuccessorData2446
import Erdos1052Z11PairCoreSuccessorDataCoverage2446
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11PairCoreSuccessorShape2446

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991
  (coreWith2179742219647188991 floor_and_cases_of_balance)
open OMA.Erdos1052Z11OddPartShapeThrough4e26 (core45_exterior_successor_factorization)
open OMA.Erdos1052Z11PairCoreSuccessorData2446
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private free free_data free_lower from Erdos1052Z11Core45FarSieveData

/-- This cutoff permits four free core factors, or one earlier exterior
times a product of at most two free core factors. -/
theorem core45_exterior_successor_pair_core_base_at_2446 {n b r q : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    r ∈ T → r + 1 = 2 ^ (padicValNat 2 (r + 1)) * q → q ≤ pairCoreExteriorLimit2446 →
      ∃ j A : ℕ, 1 ≤ padicValNat 2 (r + 1) ∧ j ≤ 37 ∧ A ≤ q ∧ q = 11 ^ j * A ∧
        (A ∈ pairCoreCoreProducts2446 ∨
          ∃ d ∈ T, d < r ∧ (A = d ∨ ∃ f ∈ pairCoreFreeMultipliers2446, A = d * f)) := by
  intro P T hr hPow hQ
  let U := T.erase r
  obtain ⟨hP, E, hCP⟩ := balance_of_n_with_core h hS hb hCore
  obtain ⟨j, F, hw, hF, hAPos, hqShape⟩ :=
    core45_exterior_successor_factorization h hS hm4 he4 hb hCore hr hPow
  let A := ∏ p ∈ F, p
  have hUFloor (p : ℕ) (hp : p ∈ U) : 25364273089539473407 ≤ p := by
    obtain ⟨hpP, hpOut⟩ := Finset.mem_sdiff.mp (Finset.mem_erase.mp hp).2
    exact (floor_and_cases_of_balance hP E hm4 he4 hb hCP p hpP hpOut).1
  have hPrime (p : ℕ) (hp : p ∈ F) : p.Prime ∧ p ≠ 2 := by
    apply hP p
    rcases Finset.mem_union.mp (hF hp) with hpFree | hpU
    · exact hCP ((free_data b hb).1 hpFree)
    · exact (Finset.mem_sdiff.mp (Finset.mem_erase.mp hpU).2).1
  have hALe : A ≤ q :=
    (Nat.le_mul_of_pos_left A (Nat.pow_pos (by decide : 0 < (11 : ℕ)))).trans_eq hqShape.symm
  have hABound := hALe.trans hQ
  have hj : j ≤ 37 := by
    apply Nat.le_of_lt_succ
    refine (Nat.pow_lt_pow_iff_right (by decide : 1 < (11 : ℕ))).mp ?_
    exact ((Nat.le_mul_of_pos_right _ hAPos).trans_eq hqShape.symm).trans_lt
      (hQ.trans_lt (by decide +kernel))
  have hFreeProductLower (K : Finset ℕ) (hK : K ⊆ free b) :
      907039141 ^ K.card ≤ ∏ p ∈ K, p := by
    rw [← Finset.prod_const (s := K)]
    exact Finset.prod_le_prod' fun p hp => free_lower b hb p (hK hp)
  refine ⟨j, A, hw, hj, hALe, hqShape, ?_⟩
  by_cases hExterior : ∃ d ∈ F, d ∈ U
  · obtain ⟨d, hdF, hdU⟩ := hExterior
    let R := F.erase d
    have hRSub : R ⊆ F := Finset.erase_subset _ _
    have hSplit : d * (∏ p ∈ R, p) = A := Finset.mul_prod_erase F (fun p => p) hdF
    have hRPos : 0 < ∏ p ∈ R, p := Finset.prod_pos fun p hp => (hPrime p (hRSub hp)).1.pos
    have hRCore : R ⊆ free b := by
      intro f hf
      refine (Finset.mem_union.mp (hF (hRSub hf))).resolve_right fun hfU => ?_
      have hfLe := Nat.le_of_dvd hRPos (Finset.dvd_prod_of_mem (fun p => p) hf)
      have hLower := Nat.mul_le_mul (hUFloor d hdU) ((hUFloor f hfU).trans hfLe)
      rw [hSplit] at hLower
      exact (hABound.trans_lt
        (by decide +kernel : pairCoreExteriorLimit2446 < 25364273089539473407 ^ 2)).not_ge hLower
    have hRCard : R.card ≤ 2 := by
      by_contra! hLarge
      have hRest := (Nat.pow_le_pow_right (by decide : 0 < (907039141 : ℕ)) hLarge).trans
        (hFreeProductLower R hRCore)
      have hLower := Nat.mul_le_mul (hUFloor d hdU) hRest
      rw [hSplit] at hLower
      exact (hABound.trans_lt (by decide +kernel :
        pairCoreExteriorLimit2446 < 25364273089539473407 * 907039141 ^ 3)).not_ge hLower
    have hdDvd : d ∣ r + 1 := by
      rw [hPow, hqShape]
      exact Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_left_of_dvd
        (Finset.dvd_prod_of_mem (fun p => p) hdF) _) _
    have hTwoDvd : 2 ∣ r + 1 := by
      rw [hPow]
      exact Nat.dvd_mul_right_of_dvd (dvd_pow_self 2 (by omega)) q
    have hdCoprime : Nat.Coprime 2 d :=
      (Nat.coprime_primes Nat.prime_two (hPrime d hdF).1).mpr (hPrime d hdF).2.symm
    have hdTwice := Nat.le_of_dvd (Nat.succ_pos r) (hdCoprime.mul_dvd_of_dvd_of_dvd hTwoDvd hdDvd)
    have hdLt : d < r := by
      have := (hPrime d hdF).1.two_le
      omega
    refine Or.inr ⟨d, (Finset.mem_erase.mp hdU).2, hdLt, ?_⟩
    by_cases hEmpty : R = ∅
    · left
      simpa only [hEmpty, Finset.prod_empty, mul_one] using hSplit.symm
    · right
      have hRPosCard : 1 ≤ R.card :=
        Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hEmpty)
      exact ⟨∏ p ∈ R, p, pair_core_free_multiplier_mem2446 hb hRCore hRPosCard hRCard,
        hSplit.symm⟩
  · have hFCore : F ⊆ free b := fun d hd =>
      (Finset.mem_union.mp (hF hd)).resolve_right (fun hdU => hExterior ⟨d, hd, hdU⟩)
    have hCard : F.card ≤ 4 := by
      by_contra! hLarge
      have hLower := (Nat.pow_le_pow_right (by decide : 0 < (907039141 : ℕ)) hLarge).trans
        (hFreeProductLower F hFCore)
      exact (hABound.trans_lt
        (by decide +kernel : pairCoreExteriorLimit2446 < (907039141 : ℕ) ^ 5)).not_ge hLower
    exact Or.inl (pair_core_product_mem2446 hb hFCore hCard hABound)

#print axioms core45_exterior_successor_pair_core_base_at_2446

end OMA.Erdos1052Z11PairCoreSuccessorShape2446
