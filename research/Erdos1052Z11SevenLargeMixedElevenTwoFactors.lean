import Erdos1052Z11SixLargeElevenCompositeCases

namespace OMA.Erdos1052Z11SevenLargeMixedElevenTwoFactors

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11SixLargeElevenCompositeCases
  (core45_short_eleven_seed_has_large_support_of_small_card_le_fourteen)

set_option exponentiation.threshold 1024

/-- The mixed short indices give two distinct large eleven factors.
Their product is bounded by the product of the two normalized short seeds. -/
theorem core45_mixed_eleven_two_bounded_factors_at_twenty {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let Y := (1 + 11 ^ n.factorization 11) / 122
    let E := G.filter (fun p => p ∣ Y)
    T.card ≤ 20 → G.card = 7 → n.factorization 11 / 2 = 191 * 193 →
      ∃ F ⊆ E, F.card = 2 ∧ (∏ p ∈ F, p) ≤ 10 ^ 796 ∧ ∀ p ∈ F, p ≤ 10 ^ 400 := by
  intro P T G Y E hCount hG htMixed
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  have hPartition : S.card + G.card = T.card := by
    simpa only [S, G, not_le] using
      Finset.card_filter_add_card_filter_not (s := T) (fun p => p ≤ (10 : ℕ) ^ 45)
  have hSize : S.card ≤ 14 := by omega
  obtain ⟨p, hpE, hpDiv⟩ :=
    core45_short_eleven_seed_has_large_support_of_small_card_le_fourteen (i := 191)
      h hS hm4 he4 hb hCore hSize (Or.inl rfl) (by rw [htMixed]; decide)
  obtain ⟨q, hqE, hqDiv⟩ :=
    core45_short_eleven_seed_has_large_support_of_small_card_le_fourteen (i := 193)
      h hS hm4 he4 hb hCore hSize (Or.inr rfl) (by rw [htMixed]; decide)
  let A := (1 + (11 : ℕ) ^ (2 * 191)) / 122
  let B := (1 + (11 : ℕ) ^ (2 * 193)) / 122
  change p ∣ A at hpDiv
  change q ∣ B at hqDiv
  have hA : 0 < A ∧ A ≤ 10 ^ 396 := by dsimp only [A]; decide +kernel
  have hB : 0 < B ∧ B ≤ 10 ^ 400 := by dsimp only [B]; decide +kernel
  have hpCap : p ≤ 10 ^ 396 := (Nat.le_of_dvd hA.1 hpDiv).trans hA.2
  have hqCap : q ≤ 10 ^ 400 := (Nat.le_of_dvd hB.1 hqDiv).trans hB.2
  have hpq : p ≠ q := by
    intro hEq
    subst q
    have hGcd : A.gcd B = 1 := by dsimp only [A, B]; decide +kernel
    have hpOne : p ∣ 1 := hGcd ▸ Nat.dvd_gcd hpDiv hqDiv
    have hpLarge := (Finset.mem_filter.mp (Finset.mem_filter.mp hpE).1).2
    have hpEq := Nat.dvd_one.mp hpOne
    omega
  refine ⟨{p, q}, Finset.insert_subset hpE (Finset.singleton_subset_iff.mpr hqE),
    Finset.card_pair hpq, ?_, ?_⟩
  · rw [Finset.prod_insert (by simpa only [Finset.mem_singleton] using hpq), Finset.prod_singleton]
    exact (Nat.mul_le_mul hpCap hqCap).trans_eq (pow_add (10 : ℕ) 396 400).symm
  · intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr
    · exact hpCap.trans (Nat.pow_le_pow_right (by decide) (by decide))
    · exact (Finset.mem_singleton.mp hr).symm ▸ hqCap

#print axioms core45_mixed_eleven_two_bounded_factors_at_twenty

end OMA.Erdos1052Z11SevenLargeMixedElevenTwoFactors
