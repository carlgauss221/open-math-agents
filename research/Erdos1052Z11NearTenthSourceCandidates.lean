import Erdos1052Z11NearExactTwelveSeventhSourceCandidates
import Erdos1052Z11NearSixSuccessorShapes
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearTenthSourceCandidates

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open OMA.Erdos1052Z11NearMinimumSupport (availableFactors available_factors_data excludedFactor)
open OMA.Erdos1052Z11NearExactTenSeedTraversal (rawGcdSourceWindow)
open private gcdWindowCandidate mem_raw_gcd_source_window from Erdos1052Z11NearExactTenSeedRawSourceWindow
open private free freeList from Erdos1052Z11Core45FarSieveData
open private squarePower from Erdos1052PrimeIndexCertificates
open private fermat_check_of_prime prime_coprime_small_prime_product from Erdos1052Z11NearExactTenSixthSourceCandidates
open private bounded_successor_exponents from Erdos1052Z11NearSixSuccessorShapes

set_option exponentiation.threshold 512

def nearTenthSourceCap : ℕ := 2 * 10 ^ 37 + 3

private def mixedSourceFactors (b c d hi : ℕ) : List ℕ :=
  (c :: freeList b).filter fun f =>
    decide (f ≠ excludedFactor c ∧ 2 * (f * d) ≤ min nearTenthSourceCap (hi + 1))

private theorem mem_mixed_source_factors {b c d f hi : ℕ} :
    f ∈ mixedSourceFactors b c d hi ↔
      f ∈ availableFactors b c ∧ 2 * (f * d) ≤ min nearTenthSourceCap (hi + 1) := by
  simp only [mixedSourceFactors, availableFactors, free, List.mem_filter, List.mem_cons,
    Finset.mem_erase, Finset.mem_insert, List.mem_toFinset, decide_eq_true_eq]
  tauto

/-- The small-prime sieve in a window for one earlier prime, allowing one
additional available factor. -/
def nearTenthRawSourceChoices (b c d lo hi : ℕ) : List ℕ :=
  rawGcdSourceWindow 58 17 nearTenthSourceCap d lo hi ++
    (mixedSourceFactors b c d hi).flatMap fun f =>
      rawGcdSourceWindow 29 9 nearTenthSourceCap (f * d) lo hi

private def passesTenthFermat (z : ℕ) : Prop :=
  squarePower z 2 124 (z - 1) % z = 1 % z ∧
    squarePower z 3 124 (z - 1) % z = 1 % z

private instance (z : ℕ) : Decidable (passesTenthFermat z) := by
  unfold passesTenthFermat
  infer_instance

/-- Refine the source window using the base 2 and base 3 Fermat tests. -/
def nearTenthSourceChoices (b c d lo hi : ℕ) : List ℕ :=
  (nearTenthRawSourceChoices b c d lo hi).filter fun z => decide (passesTenthFermat z)

/-- Apply the source-window enumeration to the earlier primes. -/
def nearTenthEarlierSourceChoices (b c : ℕ) (prior : List ℕ) (lo hi : ℕ) : List ℕ :=
  prior.flatMap fun d => nearTenthSourceChoices b c d lo hi

private theorem mem_raw_source_window_of_shape {d z a j aMax jCount lo hi : ℕ}
    (hzPrime : z.Prime) (hzLo : 41000000000000000000 < z) (hzHi : z < nearTenthSourceCap)
    (ha : 1 ≤ a) (hA : a ≤ aMax) (hJ : j < jCount)
    (hShape : z + 1 = 2 ^ a * 11 ^ j * d) (hLo : lo < z) (hHi : z ≤ hi) :
    z ∈ rawGcdSourceWindow aMax jCount nearTenthSourceCap d lo hi := by
  have hForm : 2 ^ (a - 1 + 1) * 11 ^ j * d - 1 = z := by
    rw [Nat.sub_add_cancel ha, ← hShape, Nat.add_sub_cancel]
  have hAt : gcdWindowCandidate nearTenthSourceCap d (a - 1 + 1) j = some z := by
    unfold gcdWindowCandidate
    dsimp only
    rw [hForm]
    exact if_pos ⟨hzLo, hzHi, prime_coprime_small_prime_product hzPrime hzLo⟩
  exact mem_raw_gcd_source_window (List.mem_range.mpr (by omega))
    (List.mem_range.mpr hJ) hAt hForm hLo hHi

/-- Every prime in the window whose successor has the indicated earlier-prime
factorization survives the enumeration and both Fermat tests. -/
theorem mem_near_tenth_source_choices_of_shape {b c d f z a j lo hi : ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hdFloor : 41000000000000000000 ≤ d) (hf : f = 1 ∨ f ∈ availableFactors b c)
    (hzPrime : z.Prime) (hzLo : 41000000000000000000 < z) (hzHi : z < nearTenthSourceCap)
    (ha : 1 ≤ a) (hShape : z + 1 = 2 ^ a * 11 ^ j * f * d)
    (hLo : lo < z) (hHi : z ≤ hi) : z ∈ nearTenthSourceChoices b c d lo hi := by
  have hBits : z - 1 < 2 ^ 124 := (Nat.sub_le z 1).trans_lt
    (hzHi.trans (by decide +kernel : nearTenthSourceCap < 2 ^ 124))
  have hFermat : passesTenthFermat z := ⟨
    fermat_check_of_prime hzPrime (by decide) (by omega) hBits,
    fermat_check_of_prime hzPrime (by decide) (by omega) hBits⟩
  apply List.mem_filter.mpr
  refine ⟨?_, decide_eq_true hFermat⟩
  unfold nearTenthRawSourceChoices
  have hzTop : z + 1 ≤ nearTenthSourceCap := Nat.succ_le_of_lt hzHi
  rcases hf with rfl | hf
  · have hSingle : z + 1 = 2 ^ a * 11 ^ j * d := by simpa only [Nat.mul_one] using hShape
    obtain ⟨hA, hJ⟩ := bounded_successor_exponents (aMax := 58) (jMax := 16)
      ha hdFloor (hSingle ▸ hzTop) (by decide +kernel) (by decide +kernel)
    exact List.mem_append_left _ (mem_raw_source_window_of_shape hzPrime hzLo hzHi
      ha hA (Nat.lt_succ_of_le hJ) hSingle hLo hHi)
  · have hGrouped : z + 1 = 2 ^ a * 11 ^ j * (f * d) := by
      simpa only [Nat.mul_assoc] using hShape
    have hfFloor := (available_factors_data hb hc).2.2.2.2 f hf
    have hLower : 907039141 * 41000000000000000000 ≤ f * d := Nat.mul_le_mul hfFloor hdFloor
    obtain ⟨hA, hJ⟩ := bounded_successor_exponents (aMax := 29) (jMax := 8)
      ha hLower (hGrouped ▸ hzTop) (by decide +kernel) (by decide +kernel)
    have hTwo : 2 ≤ (2 : ℕ) ^ a := Nat.pow_le_pow_right Nat.zero_lt_two ha
    have hScale : 2 ≤ (2 : ℕ) ^ a * 11 ^ j := hTwo.trans
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide : 0 < (11 : ℕ))))
    have hFactorSize : 2 * (f * d) ≤ z + 1 :=
      hGrouped.symm ▸ Nat.mul_le_mul_right (f * d) hScale
    have hfList : f ∈ mixedSourceFactors b c d hi := mem_mixed_source_factors.mpr
      ⟨hf, hFactorSize.trans (le_min hzTop (Nat.succ_le_succ hHi))⟩
    have hRaw := mem_raw_source_window_of_shape hzPrime hzLo hzHi ha hA
      (Nat.lt_succ_of_le hJ) hGrouped hLo hHi
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨f, hfList, hRaw⟩)

/-- The same coverage after composing the source windows for a list of earlier primes. -/
theorem mem_near_tenth_earlier_source_choices_of_shape {b c d f z a j lo hi : ℕ}
    {prior : List ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes) (hdMem : d ∈ prior)
    (hdFloor : 41000000000000000000 ≤ d) (hf : f = 1 ∨ f ∈ availableFactors b c)
    (hzPrime : z.Prime) (hzLo : 41000000000000000000 < z) (hzHi : z < nearTenthSourceCap)
    (ha : 1 ≤ a) (hShape : z + 1 = 2 ^ a * 11 ^ j * f * d)
    (hLo : lo < z) (hHi : z ≤ hi) : z ∈ nearTenthEarlierSourceChoices b c prior lo hi :=
  List.mem_flatMap.mpr ⟨d, hdMem, mem_near_tenth_source_choices_of_shape
    hb hc hdFloor hf hzPrime hzLo hzHi ha hShape hLo hHi⟩

#print axioms mem_near_tenth_source_choices_of_shape
#print axioms mem_near_tenth_earlier_source_choices_of_shape

end OMA.Erdos1052Z11NearTenthSourceCandidates
