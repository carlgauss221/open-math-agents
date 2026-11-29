import Erdos1052H2IndexRefinement6144
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052H2ValuationPrimeFactors

open scoped BigOperators
open OMA.Erdos1052H2ExponentCongruence (prime_index_eq_three_or_ge_2657)
open OMA.Erdos1052H2IndexRefinement6144
  (candidatePrimeIndicesBelow6144 prime_index_eq_three_or_candidate_or_ge_6144)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open private nine_not_dvd_half from Erdos1052H2PrimeHalfBelowSquare

/-- Below the cube of the prime lower bound, a divisor coprime to 3 has at most two
prime factors counted with multiplicity. The smaller bounds use the finite candidate list. -/
theorem divisor_is_prime_or_product_of_two {m e z k : ℕ} {P : Finset ℕ}
    (hZ : z = 23 ∨ z = 41 ∨ z = 53) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hk : 1 < k) (hkd : k ∣ m / 2) (hk3 : ¬ 3 ∣ k)
    (hlt : k < 2657 ^ 3) :
    k.Prime ∨ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2657 ≤ p ∧ 2657 ≤ q ∧
      k = p * q ∧ (k < 6144 ^ 2 → p ∈ candidatePrimeIndicesBelow6144) ∧
      (k < 2657 * 6144 → q ∈ candidatePrimeIndicesBelow6144) := by
  have prime_floor {r : ℕ} (hr : r.Prime) (hrd : r ∣ k) : 2657 ≤ r :=
    (prime_index_eq_three_or_ge_2657 hZ hP E hm4 hr (hrd.trans hkd)).resolve_left
      (fun he => hk3 (he ▸ hrd))
  by_cases hprime : k.Prime
  · exact Or.inl hprime
  let p := k.minFac
  have hpPrime : p.Prime := Nat.minFac_prime (by omega)
  have hpd : p ∣ k := Nat.minFac_dvd k
  have hp0 := prime_floor hpPrime hpd
  obtain ⟨q, hmul⟩ := hpd
  have hq1 : q ≠ 1 := by
    intro h1
    apply hprime
    simpa [hmul, h1] using hpPrime
  have hq0 : 0 < q := by
    by_contra! h0
    have hq : q = 0 := by omega
    simp [hmul, hq] at hk
  have hqd : q ∣ k := ⟨p, by simpa [Nat.mul_comm] using hmul⟩
  have hqPrime : q.Prime := by
    by_contra hqNot
    have hmin : 2657 ≤ q.minFac :=
      prime_floor (Nat.minFac_prime hq1) ((Nat.minFac_dvd q).trans hqd)
    have hqLarge : 2657 ^ 2 ≤ q :=
      (Nat.pow_le_pow_left hmin 2).trans (Nat.minFac_sq_le_self hq0 hqNot)
    have hLarge : 2657 * 2657 ^ 2 ≤ k := hmul ▸ Nat.mul_le_mul hp0 hqLarge
    exact (not_le_of_gt hlt) ((by decide : 2657 ^ 3 ≤ 2657 * 2657 ^ 2).trans hLarge)
  have hqFloor := prime_floor hqPrime hqd
  refine Or.inr ⟨p, q, hpPrime, hqPrime, hp0, hqFloor, hmul, ?_, ?_⟩
  · intro hsmall
    rcases prime_index_eq_three_or_candidate_or_ge_6144 hZ hP E hm4 hpPrime
        ((Nat.minFac_dvd k).trans hkd) with hp3 | hpList | hpLarge
    · exact (Nat.not_le_of_gt (by decide : 3 < 2657) (hp3 ▸ hp0)).elim
    · exact hpList
    · have hkpos : 0 < k := by omega
      have hpSq : p ^ 2 ≤ k := Nat.minFac_sq_le_self hkpos hprime
      exact (not_le_of_gt hsmall ((Nat.pow_le_pow_left hpLarge 2).trans hpSq)).elim
  · intro hsmall
    rcases prime_index_eq_three_or_candidate_or_ge_6144 hZ hP E hm4 hqPrime
        (hqd.trans hkd) with hq3 | hqList | hqLarge
    · omega
    · exact hqList
    · have hLarge : 2657 * 6144 ≤ k := hmul ▸ Nat.mul_le_mul hp0 hqLarge
      exact (not_le_of_gt hsmall hLarge).elim

/-- Remove the factor 3 from half the valuation if 3 divides the valuation. -/
def valuationIndexCoprimeToThree (m : ℕ) : ℕ :=
  if 3 ∣ m then m / 6 else m / 2

private theorem valuation_index_properties {m : ℕ} (hm4 : m % 4 = 2)
    (hm : 6 < m) (h9 : ¬ 9 ∣ m / 2) :
    let k := valuationIndexCoprimeToThree m
    1 < k ∧ k ∣ m / 2 ∧ ¬ 3 ∣ k := by
  dsimp only
  by_cases h3 : 3 ∣ m
  · rw [valuationIndexCoprimeToThree, if_pos h3]
    have hmod := Nat.mod_eq_zero_of_dvd h3
    have hd3 : 3 ∣ m / 2 := Nat.dvd_of_mod_eq_zero (by omega)
    obtain ⟨j, hj⟩ := hd3
    have hEq : m / 6 = j := by omega
    rw [hEq]
    refine ⟨by omega, ⟨3, by omega⟩, ?_⟩
    rintro ⟨k, hk⟩
    exact h9 ⟨k, by omega⟩
  · rw [valuationIndexCoprimeToThree, if_neg h3]
    refine ⟨by omega, dvd_refl _, ?_⟩
    rintro ⟨j, hj⟩
    exact h3 ⟨2 * j, by omega⟩

/-- The prime and two-prime cases for half the valuation with its factor 3 removed. -/
theorem valuation_index_is_prime_or_product_of_two {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hZ : z = 23 ∨ z = 41 ∨ z = 53)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z)
    (h4 : padicValNat 2 n % 4 = 2) (hm : 6 < padicValNat 2 n) :
    let k := valuationIndexCoprimeToThree (padicValNat 2 n)
    k < 2657 ^ 3 → (k.Prime ∨ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2657 ≤ p ∧ 2657 ≤ q ∧
      k = p * q ∧ (k < 6144 ^ 2 → p ∈ candidatePrimeIndicesBelow6144) ∧
      (k < 2657 * 6144 → q ∈ candidatePrimeIndicesBelow6144)) := by
  dsimp only
  intro hlt
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  obtain ⟨hz, hz2, _⟩ := (hS z).mpr rfl
  have hzp := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzp hz2 hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  obtain ⟨hk, hkd, hk3⟩ := valuation_index_properties h4 hm (nine_not_dvd_half hZ hP E h4)
  exact divisor_is_prime_or_product_of_two hZ hP E h4 hk hkd hk3 hlt

/-- The finite set containing all possible composite valuation indices below the smaller bound. -/
def compositeIndicesBelowProductBound : Finset ℕ :=
  ((candidatePrimeIndicesBelow6144.toFinset.product candidatePrimeIndicesBelow6144.toFinset).image
    (fun pq => pq.1 * pq.2)).filter (fun k => k < 2657 * 6144)

/-- Below the product bound, a composite index must be in the finite set of pair products. -/
theorem valuation_index_is_prime_or_in_finite_products {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hZ : z = 23 ∨ z = 41 ∨ z = 53)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z)
    (h4 : padicValNat 2 n % 4 = 2) (hm : 6 < padicValNat 2 n) :
    let k := valuationIndexCoprimeToThree (padicValNat 2 n)
    k < 2657 * 6144 → k.Prime ∨ k ∈ compositeIndicesBelowProductBound := by
  dsimp only
  intro hlt
  have hsquare := hlt.trans_le (by decide : 2657 * 6144 ≤ 6144 ^ 2)
  have hcube := hlt.trans_le (by decide : 2657 * 6144 ≤ 2657 ^ 3)
  rcases valuation_index_is_prime_or_product_of_two h hZ hS h4 hm hcube with hp | hprod
  · exact Or.inl hp
  obtain ⟨p, q, _, _, _, _, heq, hp, hq⟩ := hprod
  refine Or.inr <| Finset.mem_filter.mpr ⟨?_, hlt⟩
  exact Finset.mem_image.mpr ⟨(p,q), Finset.mem_product.mpr
    ⟨List.mem_toFinset.mpr (hp hsquare), List.mem_toFinset.mpr (hq hlt)⟩, heq.symm⟩

/-- There are fourteen composite candidates in the resulting finite set. -/
theorem card_compositeIndicesBelowProductBound :
    compositeIndicesBelowProductBound.card = 14 := by decide

end OMA.Erdos1052H2ValuationPrimeFactors
