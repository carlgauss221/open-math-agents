import Erdos1052PrimeIndexCertificates
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarLatePrimeCatalogGenerator

open private squarePower squarePower_modEq from Erdos1052PrimeIndexCertificates

set_option exponentiation.threshold 512

private def smallPrimeProduct : ℕ := 32589158477190044730 * 70746471270782959

/-- Exclude candidates that share a small prime factor or fail a Fermat test. -/
def farLatePrimeTests (x : ℕ) : Bool :=
  decide (x.gcd smallPrimeProduct = 1) &&
    decide (squarePower x 2 98 (x - 1) % x = 1 % x) &&
    decide (squarePower x 3 98 (x - 1) % x = 1 % x)

private theorem far_fermat_check_of_prime {x base : ℕ} (hxPrime : x.Prime)
    (hBase : 0 < base) (hBaseLt : base < x) (hBits : x - 1 < 2 ^ 98) :
    squarePower x base 98 (x - 1) % x = 1 % x := by
  have hNotDvd : ¬ x ∣ base := fun h => hBaseLt.not_ge (Nat.le_of_dvd hBase h)
  have hCoprime := (hxPrime.coprime_iff_not_dvd.mpr hNotDvd).symm
  exact (squarePower_modEq x base 98 (x - 1) hBits).trans
    (Nat.ModEq.pow_card_sub_one_eq_one hxPrime hCoprime)

/-- All primes in the far exterior window pass the tests. -/
theorem far_late_prime_tests_of_prime {x : ℕ} (hxPrime : x.Prime)
    (hxLo : 58922351164924629223 ≤ x) (hxHi : x < 18 * 10 ^ 28) :
    farLatePrimeTests x = true := by
  have hCoprime {k : ℕ} (hk : 0 < k) (hkx : k < x) : x.Coprime k :=
    hxPrime.coprime_iff_not_dvd.mpr (fun h => hkx.not_ge (Nat.le_of_dvd hk h))
  have hG : x.Coprime smallPrimeProduct :=
    (hCoprime (k := 32589158477190044730) (by decide) (by omega)).mul_right
      (hCoprime (k := 70746471270782959) (by decide) (by omega))
  have hBits : x - 1 < 2 ^ 98 :=
    (Nat.sub_le x 1).trans_lt (hxHi.trans (by decide +kernel))
  simp only [farLatePrimeTests, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨hG, far_fermat_check_of_prime hxPrime (by decide) (by omega) hBits⟩,
    far_fermat_check_of_prime hxPrime (by decide) (by omega) hBits⟩

/-- Enumerate candidates with successor \(2^a 11^j M\) in the indicated window.
For each \(j\), the integer logarithm bounds the powers of two that can fit. -/
def farPrimeShapeCandidates (lim jMax M : ℕ) : List ℕ :=
  (List.range (jMax + 1)).flatMap fun j =>
    let base := 11 ^ j * M
    (List.range (lim / base).log2).filterMap fun i =>
      let x := 2 ^ (i + 1) * base - 1
      if 58922351164924629223 ≤ x ∧ x < lim then
        if farLatePrimeTests x then some x else none
      else none

/-- A prime of the indicated shape and size occurs in the generated list. -/
theorem far_prime_shape_candidate_mem {x a j lim jMax M : ℕ} (hxPrime : x.Prime)
    (hxLo : 58922351164924629223 ≤ x) (hxHi : x < lim) (hLim : lim ≤ 18 * 10 ^ 28)
    (ha : 1 ≤ a) (hj : j ≤ jMax) (hShape : x + 1 = 2 ^ a * 11 ^ j * M) :
    x ∈ farPrimeShapeCandidates lim jMax M := by
  let base := 11 ^ j * M
  have hPower : x + 1 = 2 ^ a * base := by simpa only [base, Nat.mul_assoc] using hShape
  have hBase : 0 < base := Nat.pos_of_ne_zero (fun h => by
    rw [h, mul_zero] at hPower
    omega)
  have hPowCap : 2 ^ a ≤ lim / base :=
    (Nat.le_div_iff_mul_le hBase).mpr (hPower ▸ Nat.succ_le_of_lt hxHi)
  have hCapPos : 0 < lim / base := (Nat.pow_pos (by decide : 0 < (2 : ℕ))).trans_le hPowCap
  have hUpper : a ≤ (lim / base).log2 := (Nat.le_log2 hCapPos.ne').mpr hPowCap
  have hTest := far_late_prime_tests_of_prime hxPrime hxLo (hxHi.trans_le hLim)
  unfold farPrimeShapeCandidates
  apply List.mem_flatMap.mpr
  refine ⟨j, List.mem_range.mpr (Nat.lt_succ_of_le hj), ?_⟩
  apply List.mem_filterMap.mpr
  refine ⟨a - 1, List.mem_range.mpr (show a - 1 < (lim / base).log2 by omega), ?_⟩
  have hRawEq : 2 ^ (a - 1 + 1) * (11 ^ j * M) - 1 = x := by
    rw [Nat.sub_add_cancel ha, ← Nat.mul_assoc, ← hShape, Nat.add_sub_cancel]
  simp only [hRawEq, if_pos (And.intro hxLo hxHi), if_pos hTest]

#print axioms far_late_prime_tests_of_prime
#print axioms far_prime_shape_candidate_mem

end OMA.Erdos1052Z11FarLatePrimeCatalogGenerator
