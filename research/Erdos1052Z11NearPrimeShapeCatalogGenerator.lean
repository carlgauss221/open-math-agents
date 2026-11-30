import Erdos1052PrimeIndexCertificates
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearPrimeShapeCatalogGenerator

open private squarePower squarePower_modEq from Erdos1052PrimeIndexCertificates

private def smallPrimeProduct : ℕ := 32589158477190044730 * 70746471270782959

/-- Reject candidates with a small prime factor or a Fermat witness. -/
def nearPrimeShapeTests (bits x : ℕ) : Bool :=
  decide (x.gcd smallPrimeProduct = 1) &&
    decide (squarePower x 2 bits (x - 1) % x = 1 % x) &&
    decide (squarePower x 3 bits (x - 1) % x = 1 % x)

private theorem fermat_check_of_prime {x base bits : ℕ} (hxPrime : x.Prime)
    (hBase : 0 < base) (hBaseLt : base < x) (hBits : x - 1 < 2 ^ bits) :
    squarePower x base bits (x - 1) % x = 1 % x := by
  have hNotDvd : ¬ x ∣ base := fun h => hBaseLt.not_ge (Nat.le_of_dvd hBase h)
  have hCoprime := (hxPrime.coprime_iff_not_dvd.mpr hNotDvd).symm
  exact (squarePower_modEq x base bits (x - 1) hBits).trans
    (Nat.ModEq.pow_card_sub_one_eq_one hxPrime hCoprime)

theorem near_prime_shape_tests_of_prime {x bits : ℕ} (hxPrime : x.Prime)
    (hxLo : 58922351164924629223 ≤ x) (hBits : x - 1 < 2 ^ bits) :
    nearPrimeShapeTests bits x = true := by
  have hCoprime {k : ℕ} (hk : 0 < k) (hkx : k < x) : x.Coprime k :=
    hxPrime.coprime_iff_not_dvd.mpr (fun hd => hkx.not_ge (Nat.le_of_dvd hk hd))
  have hG : x.Coprime smallPrimeProduct :=
    (hCoprime (k := 32589158477190044730) (by decide) (by omega)).mul_right
      (hCoprime (k := 70746471270782959) (by decide) (by omega))
  simp only [nearPrimeShapeTests, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨hG, fermat_check_of_prime hxPrime (by decide) (by omega) hBits⟩,
    fermat_check_of_prime hxPrime (by decide) (by omega) hBits⟩

/-- Enumerate the successor shapes that fit the interval and pass the tests. -/
def nearPrimeShapeCandidatesWithBits (bits lim jMax M : ℕ) : List ℕ :=
  (List.range (jMax + 1)).flatMap fun j =>
    let base := 11 ^ j * M
    (List.range (lim / base).log2).filterMap fun i =>
      let x := 2 ^ (i + 1) * base - 1
      if 58922351164924629223 ≤ x ∧ x < lim then
        if nearPrimeShapeTests bits x then some x else none
      else none

theorem near_prime_shape_candidate_mem_with_bits {x a j bits lim jMax M : ℕ}
    (hxPrime : x.Prime) (hxLo : 58922351164924629223 ≤ x) (hxHi : x < lim)
    (hLim : lim ≤ 2 ^ bits) (ha : 1 ≤ a) (hj : j ≤ jMax)
    (hShape : x + 1 = 2 ^ a * 11 ^ j * M) :
    x ∈ nearPrimeShapeCandidatesWithBits bits lim jMax M := by
  let base := 11 ^ j * M
  have hPower : x + 1 = 2 ^ a * base := by simpa only [base, Nat.mul_assoc] using hShape
  have hBase : 0 < base := Nat.pos_of_ne_zero (fun h => by
    rw [h, mul_zero] at hPower
    omega)
  have hPowCap : 2 ^ a ≤ lim / base :=
    (Nat.le_div_iff_mul_le hBase).mpr (hPower ▸ Nat.succ_le_of_lt hxHi)
  have hCapPos : 0 < lim / base := (Nat.pow_pos (by decide : 0 < (2 : ℕ))).trans_le hPowCap
  have hUpper : a ≤ (lim / base).log2 := (Nat.le_log2 hCapPos.ne').mpr hPowCap
  have hTest := near_prime_shape_tests_of_prime hxPrime hxLo
    ((Nat.sub_le x 1).trans_lt (hxHi.trans_le hLim))
  unfold nearPrimeShapeCandidatesWithBits
  apply List.mem_flatMap.mpr
  refine ⟨j, List.mem_range.mpr (Nat.lt_succ_of_le hj), ?_⟩
  apply List.mem_filterMap.mpr
  refine ⟨a - 1, List.mem_range.mpr (show a - 1 < (lim / base).log2 by omega), ?_⟩
  have hRawEq : 2 ^ (a - 1 + 1) * (11 ^ j * M) - 1 = x := by
    rw [Nat.sub_add_cancel ha, ← Nat.mul_assoc, ← hShape, Nat.add_sub_cancel]
  simp only [hRawEq, if_pos (And.intro hxLo hxHi), if_pos hTest]

/-- The seventh exterior cutoff fits a 100-bit modular exponent. -/
def nearPrimeShapeCandidates (lim jMax M : ℕ) : List ℕ :=
  nearPrimeShapeCandidatesWithBits 100 lim jMax M

theorem near_prime_shape_candidate_mem {x a j lim jMax M : ℕ} (hxPrime : x.Prime)
    (hxLo : 58922351164924629223 ≤ x) (hxHi : x < lim) (hLim : lim ≤ 1191 * 10 ^ 27)
    (ha : 1 ≤ a) (hj : j ≤ jMax) (hShape : x + 1 = 2 ^ a * 11 ^ j * M) :
    x ∈ nearPrimeShapeCandidates lim jMax M :=
  near_prime_shape_candidate_mem_with_bits hxPrime hxLo hxHi
    (hLim.trans (by decide +kernel : 1191 * (10 : ℕ) ^ 27 ≤ 2 ^ 100)) ha hj hShape

#print axioms near_prime_shape_tests_of_prime
#print axioms near_prime_shape_candidate_mem_with_bits
#print axioms near_prime_shape_candidate_mem

end OMA.Erdos1052Z11NearPrimeShapeCatalogGenerator
