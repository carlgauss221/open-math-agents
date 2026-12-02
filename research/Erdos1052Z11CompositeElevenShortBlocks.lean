import Erdos1052Z11CompositeElevenSeedPairsAtTwenty
import Erdos1052PrimeIndexCertificates
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11CompositeElevenShortBlocks

open OMA.Erdos1052Z11CompositeElevenSeedPairsAtTwenty (seedAt)
open private squarePower squarePower_ne_one from Erdos1052PrimeIndexCertificates

set_option maxRecDepth 32000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 8600

private theorem not_prime_of_base_two_fermat_witness {q fuel : ℕ} (hq : 2 < q)
    (hBits : q - 1 < 2 ^ fuel)
    (hResidue : squarePower q 2 fuel (q - 1) % q ≠ 1 % q) : ¬ q.Prime := by
  intro hPrime
  let _ : Fact q.Prime := ⟨hPrime⟩
  have hTwo : (2 : ZMod q) ≠ 0 := by
    intro hZero
    change ((2 : ℕ) : ZMod q) = 0 at hZero
    exact hq.not_ge (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 q).mp hZero))
  exact squarePower_ne_one hBits hResidue (ZMod.pow_card_sub_one_eq_one hTwo)


def compositeElevenShortBlockIndices : Finset ℕ :=
  {191, 193, 419, 421, 449, 457, 503, 569,
   607, 647, 787, 823, 953, 1181, 1223, 1229}

private theorem seedAt_191_not_prime : ¬ (seedAt 191).Prime := by
  exact not_prime_of_base_two_fermat_witness (fuel := 8500)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem seedAt_193_not_prime : ¬ (seedAt 193).Prime := by
  exact not_prime_of_base_two_fermat_witness (fuel := 8500)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem seedAt_419_not_prime : ¬ (seedAt 419).Prime := by
  exact not_prime_of_base_two_fermat_witness (fuel := 8500)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem seedAt_421_not_prime : ¬ (seedAt 421).Prime := by
  exact not_prime_of_base_two_fermat_witness (fuel := 8500)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem seedAt_449_not_prime : ¬ (seedAt 449).Prime := by
  exact not_prime_of_base_two_fermat_witness (fuel := 8500)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem seedAt_457_not_prime : ¬ (seedAt 457).Prime := by
  exact not_prime_of_base_two_fermat_witness (fuel := 8500)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem seedAt_503_not_prime : ¬ (seedAt 503).Prime := by
  exact not_prime_of_base_two_fermat_witness (fuel := 8500)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem seedAt_569_not_prime : ¬ (seedAt 569).Prime := by
  exact not_prime_of_base_two_fermat_witness (fuel := 8500)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem seedAt_607_not_prime : ¬ (seedAt 607).Prime := by
  exact not_prime_of_base_two_fermat_witness (fuel := 8500)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem seedAt_647_not_prime : ¬ (seedAt 647).Prime := by
  exact not_prime_of_base_two_fermat_witness (fuel := 8500)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem seedAt_787_not_prime : ¬ (seedAt 787).Prime := by
  exact not_prime_of_base_two_fermat_witness (fuel := 8500)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem seedAt_823_not_prime : ¬ (seedAt 823).Prime := by
  exact not_prime_of_base_two_fermat_witness (fuel := 8500)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem seedAt_953_not_prime : ¬ (seedAt 953).Prime := by
  exact not_prime_of_base_two_fermat_witness (fuel := 8500)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem seedAt_1181_not_prime : ¬ (seedAt 1181).Prime := by
  exact not_prime_of_base_two_fermat_witness (fuel := 8500)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem seedAt_1223_not_prime : ¬ (seedAt 1223).Prime := by
  exact not_prime_of_base_two_fermat_witness (fuel := 8500)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem seedAt_1229_not_prime : ¬ (seedAt 1229).Prime := by
  exact not_prime_of_base_two_fermat_witness (fuel := 8500)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Each normalized short block belonging to a factor of a candidate
composite half-index fails the base-two Fermat test. -/
theorem seedAt_not_prime_of_mem_composite_short_indices {i : ℕ}
    (hi : i ∈ compositeElevenShortBlockIndices) : ¬ (seedAt i).Prime := by
  simp only [compositeElevenShortBlockIndices,Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact seedAt_191_not_prime
  · exact seedAt_193_not_prime
  · exact seedAt_419_not_prime
  · exact seedAt_421_not_prime
  · exact seedAt_449_not_prime
  · exact seedAt_457_not_prime
  · exact seedAt_503_not_prime
  · exact seedAt_569_not_prime
  · exact seedAt_607_not_prime
  · exact seedAt_647_not_prime
  · exact seedAt_787_not_prime
  · exact seedAt_823_not_prime
  · exact seedAt_953_not_prime
  · exact seedAt_1181_not_prime
  · exact seedAt_1223_not_prime
  · exact seedAt_1229_not_prime

#print axioms seedAt_not_prime_of_mem_composite_short_indices

end OMA.Erdos1052Z11CompositeElevenShortBlocks
