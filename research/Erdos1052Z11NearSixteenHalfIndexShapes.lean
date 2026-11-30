import Erdos1052Z11FarSixteenHalfIndexCounts
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearSixteenHalfIndexShapes

open OMA.Erdos1052Z11FarSixteenHalfIndexCounts (HasCoprimeSplit)
open private prime_power_of_no_coprime_split from Erdos1052Z11CoprimeBinaryHalfFactors

private theorem prime_of_single_prime_factor {k : ℕ}
    (hk : 1 < k) (hLen : k.primeFactorsList.length = 1) : k.Prime := by
  obtain ⟨p, hList⟩ := List.length_eq_one_iff.mp hLen
  have hEq : p = k := by
    simpa only [hList, List.prod_singleton] using Nat.prod_primeFactorsList (show k ≠ 0 by omega)
  rw [← hEq]
  exact Nat.prime_of_mem_primeFactorsList (n := k) (by simp [hList])

/-- The combined factor count allows two prime powers or one prime and
a product of two distinct primes on the eleven side. -/
theorem near_sixteen_half_index_shapes_of_count {s t : ℕ}
    (hs : 1 < s) (ht : 1 < t)
    (hK : s.primeFactorsList.length + t.primeFactorsList.length ≤ 4)
    (hsNo : ¬ HasCoprimeSplit s)
    (htSplit : HasCoprimeSplit t →
      s.primeFactorsList.length + t.primeFactorsList.length ≤ 3) :
    (∃ p q a d : ℕ, p.Prime ∧ q.Prime ∧ 1 ≤ a ∧ 1 ≤ d ∧ a + d ≤ 4 ∧ s = p ^ a ∧ t = q ^ d) ∨
    (∃ q r : ℕ, s.Prime ∧ q.Prime ∧ r.Prime ∧ q ≠ r ∧ t = q * r) := by
  have hLenPos {a : ℕ} (ha : 1 < a) : 0 < a.primeFactorsList.length :=
    List.length_pos_iff.mpr ((Nat.primeFactorsList_ne_nil a).mpr ha)
  have hsPos := hLenPos hs
  by_cases hSplit : HasCoprimeSplit t
  · have hSum := htSplit hSplit
    obtain ⟨q, r, hq, hr, hCoprime, hEq⟩ := hSplit
    have hLength :=
      (Nat.perm_primeFactorsList_mul (show q ≠ 0 by omega) (show r ≠ 0 by omega)).length_eq
    rw [hEq, List.length_append] at hLength
    have hqPos := hLenPos hq
    have hrPos := hLenPos hr
    have hNe : q ≠ r := by
      rintro rfl
      have hOne := (Nat.coprime_self _).mp hCoprime
      omega
    exact Or.inr ⟨q, r, prime_of_single_prime_factor hs (by omega),
      prime_of_single_prime_factor hq (by omega), prime_of_single_prime_factor hr (by omega),
      hNe, hEq.symm⟩
  · obtain ⟨p, hp, hsPow⟩ := prime_power_of_no_coprime_split hs hsNo
    obtain ⟨q, hq, htPow⟩ := prime_power_of_no_coprime_split ht hSplit
    exact Or.inl ⟨p, q, s.primeFactorsList.length, t.primeFactorsList.length,
      hp, hq, hsPos, hLenPos ht, hK, hsPow, htPow⟩

#print axioms near_sixteen_half_index_shapes_of_count

end OMA.Erdos1052Z11NearSixteenHalfIndexShapes
