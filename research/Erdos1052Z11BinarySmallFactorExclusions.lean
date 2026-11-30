import Erdos1052Z11TwelveElevenBound
import Erdos1052Z11WeightedExteriorAfterCore45
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11BinarySmallFactorExclusions

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991
  (coreWith2179742219647188991 floor_and_cases_of_balance)
open OMA.Erdos1052Z11TwelveElevenBound (binary_eleven_seeds_dvd_simple_product)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 12000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 512

/-- A small divisor of the binary term, larger than one, has a prime factor in the core. -/
theorem small_binary_divisor_has_core_factor {m e b d : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hb : b ∈ partners)
    (hCore : coreWith2179742219647188991 b ⊆ P)
    (hd : 1 < d) (hdSmall : d < 25364273089539473407)
    (hdSeed : d ∣ 2 ^ m + 1) :
    ∃ p ∈ coreWith2179742219647188991 b, p.Prime ∧ p ∣ d := by
  have hBinary : 2 ^ m + 1 ∣ ∏ p ∈ P, p :=
    (dvd_mul_right _ _).trans (binary_eleven_seeds_dvd_simple_product E hm4 he4)
  obtain ⟨p, hpPrime, hpDvd⟩ := Nat.exists_prime_and_dvd (by omega : d ≠ 1)
  have hpProd := hpDvd.trans (hdSeed.trans hBinary)
  obtain ⟨q, hqP, hpq⟩ := (hpPrime.prime.dvd_finsetProd_iff (fun q : ℕ => q)).mp hpProd
  have hEq : p = q := (Nat.prime_dvd_prime_iff_eq hpPrime (hP q hqP).1).mp hpq
  subst q
  have hpSmall := (Nat.le_of_dvd (by omega : 0 < d) hpDvd).trans_lt hdSmall
  have hpCore : p ∈ coreWith2179742219647188991 b := by
    by_contra hpOut
    exact (not_lt_of_ge (floor_and_cases_of_balance hP E hm4 he4 hb hCore p hqP hpOut).1)
      hpSmall
  exact ⟨p,hpCore,hpPrime,hpDvd⟩

-- The entries follow m = 394, 398, ..., 562. Many witnesses occur in the
-- binary-divisor sieve for the case with repeated prime 5.
private def binaryWitnesses : List ℕ :=
  [4729, 76554648784441, 13, 29, 41, 13, 229, 95110361, 13, 41, 29,
   13, 53, 11597, 13, 5449, 2749, 13, 30757, 41, 13, 77852679293,
   15594629, 13, 29, 53, 13, 5021, 277, 13, 28564009, 29, 13, 731141,
   41, 13, 5381, 10474693, 13, 41, 232681, 13, 3373]

/-- Binary valuations ruled out by a small divisor coprime to either core. -/
def excludedBinaryValuations : Finset ℕ :=
  (Finset.range binaryWitnesses.length).image (fun i => 394 + 4 * i)

private def binaryWitness (m : ℕ) : ℕ :=
  binaryWitnesses[(m - 394) / 4]?.getD 1

/-- The certified interval covers every valuation in the specified congruence class. -/
theorem mem_exclusions_of_range {m : ℕ}
    (hmLo : 394 ≤ m) (hmHi : m < 566) (hm4 : m % 4 = 2) :
    m ∈ excludedBinaryValuations := by
  apply Finset.mem_image.mpr
  refine ⟨(m - 394) / 4, ?_, by omega⟩
  change (m - 394) / 4 ∈ Finset.range 43
  exact Finset.mem_range.mpr (by omega)

private theorem binary_witnesses_checked :
    ∀ m ∈ excludedBinaryValuations, let d := binaryWitness m
      1 < d ∧ d < 25364273089539473407 ∧ d ∣ 2 ^ m + 1 ∧
      ∀ b ∈ partners, ∀ p ∈ coreWith2179742219647188991 b, ¬ p ∣ d := by
  decide +kernel

/-- All checked binary valuations are excluded for either original core. -/
theorem binary_valuation_not_mem {n b : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    padicValNat 2 n ∉ excludedBinaryValuations := by
  intro hm
  obtain ⟨hd, hdSmall, hdSeed, hNo⟩ := binary_witnesses_checked (padicValNat 2 n) hm
  obtain ⟨hP,E,hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  obtain ⟨p,hpCore,_,hpDvd⟩ :=
    small_binary_divisor_has_core_factor hP E hm4 he4 hb hCoreP hd hdSmall hdSeed
  exact hNo b hb p hpCore hpDvd

end OMA.Erdos1052Z11BinarySmallFactorExclusions
