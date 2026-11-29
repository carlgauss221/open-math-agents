import Erdos1052Z11EightExteriorBinaryData

namespace OMA.Erdos1052Z11EightSeedCandidates

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11ThirdExteriorCaps (second_data)
open OMA.Erdos1052Z11SecondCoreSieve (secondCandidates)
open OMA.Erdos1052Z11WeightedSecondExteriorAfterCore45 (weightedSecondPairs)
open OMA.Erdos1052Z11ShortFourthExterior (shortFourthCandidates)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11FifthSourceSieve (earlierCandidates)
open OMA.Erdos1052Z11EightExteriorBinaryData (eightFifthCandidates eightSixthCandidates)

/-- Candidates for the first six exterior primes in the eight-prime case. -/
def eightEarlierCandidates (b : ℕ) : Finset ℕ :=
  earlierCandidates b ∪ eightFifthCandidates b ∪ eightSixthCandidates b

/-- The original core and the possible first six exterior primes. -/
def eightSeedAllowed (b : ℕ) : Finset ℕ :=
  coreWith2179742219647188991 b ∪ eightEarlierCandidates b

/-- The product over the distinct allowed primes. -/
def eightSeedProduct (b : ℕ) : ℕ :=
  ∏ x ∈ eightSeedAllowed b, x

/-- Every prime of the first six exterior ranks lies in the seed catalog. -/
theorem six_prefix_mem_eight_earlier {b p q r s t u : ℕ} (hb : b ∈ partners)
    (hPair : (p, q) ∈ weightedSecondPairs b) (hrList : r ∈ secondCandidates b)
    (hsList : s ∈ shortFourthCandidates b) (htShort : t ∈ eightFifthCandidates b)
    (huShort : u ∈ eightSixthCandidates b) (hrs : r < s) :
    ({p, q, r, s, t, u} : Finset ℕ) ⊆ eightEarlierCandidates b := by
  obtain ⟨hIndependent, _, hqHi⟩ := Finset.mem_filter.mp hPair
  obtain ⟨hpFar, hqList⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hIndependent).1
  obtain ⟨_, hqFar⟩ := second_data hb hqList hqHi
  obtain ⟨hsSecond, _, hsHi⟩ := Finset.mem_filter.mp hsList
  have hEarlier (x : ℕ) (hx : x ∈ earlierCandidates b) : x ∈ eightEarlierCandidates b :=
    Finset.mem_union_left _ (Finset.mem_union_left _ hx)
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hEarlier _ (Finset.mem_union_left _ hpFar)
  · exact hEarlier _ (Finset.mem_union_left _ hqFar)
  · exact hEarlier _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hrList, hrs.trans hsHi⟩))
  · exact hEarlier _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hsSecond, hsHi⟩))
  · exact Finset.mem_union_left _ (Finset.mem_union_right _ htShort)
  · exact Finset.mem_union_right _ huShort

set_option maxRecDepth 24000 in
set_option maxHeartbeats 9000000 in
theorem eight_earlier_floor {b d : ℕ} (hb : b ∈ partners) (hd : d ∈ eightEarlierCandidates b) :
    58922351164924629223 ≤ d := by
  have hCheck : ∀ b ∈ partners, ∀ d ∈ eightEarlierCandidates b, 58922351164924629223 ≤ d := by
    decide +kernel
  exact hCheck b hb d hd

end OMA.Erdos1052Z11EightSeedCandidates
