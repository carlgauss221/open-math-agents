import Erdos1052Z11OddPartShapeThrough4e26
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SmallBinarySeedSuccessorFactors2446

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991
  (coreWith2179742219647188991 floor_and_cases_of_balance)
open OMA.Erdos1052Z11OddPartShapeThrough4e26 (core45_exterior_successor_factorization)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private free free_data free_lower from Erdos1052Z11Core45FarSieveData

/-- Below the odd-part bound of a small seed successor, there are at most two
exterior factors. Two leave no free core factor, and one leaves at most two. -/
theorem core45_small_seed_successor_factors2446 {n b x q : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    x ∈ T → x + 1 = 2 ^ (padicValNat 2 (x + 1)) * q → q ≤ 10 ^ 45 / 2 →
      ∃ (j : ℕ) (K D : Finset ℕ), j ≤ 42 ∧ K ⊆ free b ∧ D ⊆ T ∧ K.card ≤ 4 ∧ D.card ≤ 2 ∧
        (D.card = 1 → K.card ≤ 2) ∧ (D.card = 2 → K = ∅) ∧
        q = 11 ^ j * (∏ p ∈ K, p) * (∏ p ∈ D, p) ∧
        (∀ d ∈ D, d ∣ x + 1) ∧ (∀ d ∈ T, d ∣ x + 1 → d ∈ D) := by
  intro P T hxT hPow hCap
  obtain ⟨hP, E, hCP⟩ := balance_of_n_with_core h hS hb hCore
  obtain ⟨j, F, _, hF, hFPos, hQ⟩ :=
    core45_exterior_successor_factorization h hS hm4 he4 hb hCore hxT hPow
  let D := F ∩ T
  let K := F \ T
  have hDS : D ⊆ T := Finset.inter_subset_right
  have hKS : K ⊆ free b := by
    intro p hp
    obtain ⟨hpF, hpT⟩ := Finset.mem_sdiff.mp hp
    exact (Finset.mem_union.mp (hF hpF)).resolve_right (fun hpE => hpT (Finset.mem_of_mem_erase hpE))
  let KP := ∏ p ∈ K, p
  let DP := ∏ p ∈ D, p
  have hProduct : KP * DP = ∏ p ∈ F, p := by
    rw [Nat.mul_comm]
    exact Finset.prod_inter_mul_prod_sdiff F T (fun p => p)
  have hQ' : q = 11 ^ j * KP * DP := by rw [Nat.mul_assoc, hProduct, hQ]
  have hDLower : 25364273089539473407 ^ D.card ≤ DP := by
    rw [← Finset.prod_const (s := D)]
    refine Finset.prod_le_prod' fun p hp => ?_
    obtain ⟨hpP, hpOut⟩ := Finset.mem_sdiff.mp (hDS hp)
    exact (floor_and_cases_of_balance hP E hm4 he4 hb hCP p hpP hpOut).1
  have hKLower : 907039141 ^ K.card ≤ KP := by
    rw [← Finset.prod_const (s := K)]
    exact Finset.prod_le_prod' fun p hp => free_lower b hb p (hKS hp)
  have hDPos : 0 < DP := (Nat.pow_pos (by decide : 0 < (25364273089539473407 : ℕ))).trans_le hDLower
  have hKPos : 0 < KP := (Nat.pow_pos (by decide : 0 < (907039141 : ℕ))).trans_le hKLower
  have hProdCap : KP * DP ≤ 10 ^ 45 / 2 := by
    have hLe : KP * DP ≤ q := by
      rw [← hProduct] at hQ
      exact (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide : 0 < (11 : ℕ)))).trans_eq hQ.symm
    exact hLe.trans hCap
  have hJ : j ≤ 42 := by
    apply Nat.le_of_lt_succ
    refine (Nat.pow_lt_pow_iff_right (by decide : 1 < (11 : ℕ))).mp ?_
    exact ((Nat.le_mul_of_pos_right _ hFPos).trans_eq hQ.symm).trans_lt
      (hCap.trans_lt (by decide +kernel))
  have hKCard : K.card ≤ 4 := by
    by_contra! hMany
    have hLe := (Nat.pow_le_pow_right (by decide : 0 < (907039141 : ℕ)) hMany).trans hKLower
    exact (by decide +kernel : ¬ 907039141 ^ 5 ≤ (10 : ℕ) ^ 45 / 2)
      (hLe.trans ((Nat.le_mul_of_pos_right KP hDPos).trans hProdCap))
  have hDCard : D.card ≤ 2 := by
    by_contra! hMany
    have hLe := (Nat.pow_le_pow_right (by decide : 0 < (25364273089539473407 : ℕ)) hMany).trans hDLower
    exact (by decide +kernel : ¬ 25364273089539473407 ^ 3 ≤ (10 : ℕ) ^ 45 / 2)
      (hLe.trans ((Nat.le_mul_of_pos_left DP hKPos).trans hProdCap))
  have hOne (hCard : D.card = 1) : K.card ≤ 2 := by
    by_contra! hMany
    have hLe := (Nat.pow_le_pow_right (by decide : 0 < (907039141 : ℕ)) hMany).trans hKLower
    rw [hCard, pow_one] at hDLower
    exact (by decide +kernel : ¬ 907039141 ^ 3 * 25364273089539473407 ≤ (10 : ℕ) ^ 45 / 2)
      ((Nat.mul_le_mul hLe hDLower).trans hProdCap)
  have hTwo (hCard : D.card = 2) : K = ∅ := by
    by_contra hNonempty
    have hKPosCard : 1 ≤ K.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hNonempty)
    have hLe := (Nat.pow_le_pow_right (by decide : 0 < (907039141 : ℕ)) hKPosCard).trans hKLower
    rw [pow_one] at hLe
    rw [hCard] at hDLower
    exact (by decide +kernel : ¬ 907039141 * 25364273089539473407 ^ 2 ≤ (10 : ℕ) ^ 45 / 2)
      ((Nat.mul_le_mul hLe hDLower).trans hProdCap)
  refine ⟨j, K, D, hJ, hKS, hDS, hKCard, hDCard, hOne, hTwo, hQ', ?_, ?_⟩
  · intro d hd
    rw [hPow, hQ]
    exact Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_left_of_dvd
      (Finset.dvd_prod_of_mem (fun p => p) (Finset.mem_inter.mp hd).1) _) _
  · intro d hdT hdDvd
    have hdP := (Finset.mem_sdiff.mp hdT).1
    obtain ⟨hdPrime, hdTwo⟩ := hP d hdP
    have hdEleven : d ≠ 11 := by simpa only [Finset.mem_singleton] using (Finset.mem_filter.mp hdP).2
    rw [hPow, hQ] at hdDvd
    have hNotTwo : ¬ d ∣ 2 ^ padicValNat 2 (x + 1) := fun hd =>
      hdTwo ((Nat.prime_dvd_prime_iff_eq hdPrime Nat.prime_two).mp (hdPrime.dvd_of_dvd_pow hd))
    have hNotEleven : ¬ d ∣ 11 ^ j := fun hd =>
      hdEleven ((Nat.prime_dvd_prime_iff_eq hdPrime (by decide : Nat.Prime 11)).mp (hdPrime.dvd_of_dvd_pow hd))
    have hdProd := (hdPrime.dvd_mul.mp ((hdPrime.dvd_mul.mp hdDvd).resolve_left hNotTwo)).resolve_left hNotEleven
    refine Finset.mem_inter.mpr ⟨?_, hdT⟩
    by_contra hdNot
    refine (hdPrime.prime.not_dvd_finsetProd ?_) hdProd
    intro p hp hDiv
    have hpP : p ∈ P := by
      rcases Finset.mem_union.mp (hF hp) with hpK | hpD
      · exact hCP ((free_data b hb).1 hpK)
      · exact (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hpD)).1
    have hEq := (Nat.prime_dvd_prime_iff_eq hdPrime (hP p hpP).1).mp hDiv
    exact hdNot (hEq.symm ▸ hp)

#print axioms core45_small_seed_successor_factors2446

end OMA.Erdos1052Z11SmallBinarySeedSuccessorFactors2446
