import Erdos1052Z11HigherBinaryHalfIndices

namespace OMA.Erdos1052Z11CompositeBinaryHalfFactors

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11HigherBinaryHalfIndices
  (core45_binary_half_prime_ge_2503 core45_binary_5006_and_half_prime_or_ge_12530018)

/-- A composite binary half-index splits into two odd factors of size at least 2503. -/
theorem core45_composite_binary_half_factors {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hComposite : ¬ (padicValNat 2 n / 2).Prime) :
    ∃ p q : ℕ, padicValNat 2 n = 2 * (p * q) ∧ p.Prime ∧ Odd p ∧ Odd q ∧
      2503 ≤ p ∧ 2503 ≤ q := by
  let m := padicValNat 2 n
  let s := m / 2
  change m % 4 = 2 at hm4
  change ¬ s.Prime at hComposite
  have hmLo : 5006 ≤ m :=
    (core45_binary_5006_and_half_prime_or_ge_12530018 h hS hm4 he4 hb hCore).1
  obtain ⟨p, hp, hpDiv⟩ := Nat.exists_prime_and_dvd (show s ≠ 1 by dsimp only [s]; omega)
  have hpLo := core45_binary_half_prime_ge_2503 h hS hm4 he4 hb hCore hp hpDiv
  obtain ⟨q, hEq⟩ := hpDiv
  have hqNe : q ≠ 1 := by
    intro hq
    apply hComposite
    simpa only [hEq, hq, mul_one] using hp
  have hsPos : 0 < s := by dsimp only [s]; omega
  have hqPos : 0 < q := Nat.pos_of_mul_pos_left (hEq ▸ hsPos)
  obtain ⟨r, hr, hrDiv⟩ := Nat.exists_prime_and_dvd hqNe
  have hrDivS : r ∣ s := by rw [hEq]; exact hrDiv.mul_left p
  have hqLo := (core45_binary_half_prime_ge_2503 h hS hm4 he4 hb hCore hr hrDivS).trans
    (Nat.le_of_dvd hqPos hrDiv)
  have hsOdd : Odd s := Nat.odd_iff.mpr (by dsimp only [s]; omega)
  obtain ⟨hpOdd, hqOdd⟩ := Nat.odd_mul.mp (hEq ▸ hsOdd : Odd (p * q))
  have hmEq : m = 2 * (p * q) := by
    rw [← hEq]
    dsimp only [s]
    omega
  exact ⟨p, q, hmEq, hp, hpOdd, hqOdd, hpLo, hqLo⟩

#print axioms core45_composite_binary_half_factors

end OMA.Erdos1052Z11CompositeBinaryHalfFactors
