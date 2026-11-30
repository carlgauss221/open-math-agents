import Erdos1052PrimeIndexCertificates
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FiveLargeBinaryHalfIndexSieve

open private squarePower squarePower_modEq from Erdos1052PrimeIndexCertificates

set_option maxRecDepth 24000

def extensionSurvivors : List ℕ := [
    4463, 4561, 4861, 4871, 4903, 4957, 4967, 5021, 5023, 5081, 5101,
    5147, 5227, 5279, 5323, 5381, 5399, 5419, 5471, 5479, 5813, 5827,
    5939, 6067, 6163, 6199, 6287, 6299, 6301, 6311, 6323, 6421, 6529,
    6553, 6563, 6569, 6619, 6691, 6719, 6733, 6781, 6961, 7039, 7103,
    7151, 7211, 7219, 7229, 7243, 7321, 7349, 7433, 7517, 7529, 7561,
    7591, 7607, 7691, 7699, 7817, 7873, 7901, 8087, 8089, 8171, 8191,
    8231, 8377, 8431, 8527, 8543, 8581, 8677, 8707, 8803, 8821, 8831,
    8923, 8929, 8933, 9041, 9049, 9199, 9277, 9403, 9419, 9437, 9439,
    9473, 9497, 9533, 9539, 9661, 9677, 9697]

def witnessCheck (row : ℕ × ℕ) : Bool :=
  decide (1 < row.2 ∧ row.2 < 10 ^ 19 ∧ 2 * row.1 < 2 ^ 15 ∧
    squarePower (5 * row.2) 2 15 (2 * row.1) = 5 * row.2 - 1)

private theorem witness_dvd {s d : ℕ} (h : witnessCheck (s, d) = true) :
    1 < d ∧ d < 10 ^ 19 ∧ d ∣ (2 ^ (2 * s) + 1) / 5 := by
  have hData : 1 < d ∧ d < 10 ^ 19 ∧ 2 * s < 2 ^ 15 ∧
      squarePower (5 * d) 2 15 (2 * s) = 5 * d - 1 := of_decide_eq_true h
  obtain ⟨hd, hdHi, hBits, hResidue⟩ := hData
  have hMod := (squarePower_modEq (5 * d) 2 15 (2 * s) hBits).add_right 1
  rw [hResidue, Nat.sub_add_cancel (by omega : 1 ≤ 5 * d)] at hMod
  have hDvd : 5 * d ∣ 2 ^ (2 * s) + 1 :=
    Nat.modEq_zero_iff_dvd.mp (hMod.symm.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl))
  exact ⟨hd, hdHi, Nat.dvd_div_of_mul_dvd hDvd⟩

private theorem valid_of_mem_witnesses {s : ℕ} {rows : List (ℕ × ℕ)}
    {valid : (ℕ × ℕ) → Bool}
    (hChecked : rows.all valid = true) (hs : s ∈ rows.map Prod.fst) :
    ∃ d : ℕ, valid (s, d) = true := by
  obtain ⟨⟨s', d⟩, hRow, hs'⟩ := List.mem_map.mp hs
  change s' = s at hs'
  subst s'
  exact ⟨d, List.all_eq_true.mp hChecked (s, d) hRow⟩

theorem small_divisor_of_mem_witnesses {s : ℕ} {rows : List (ℕ × ℕ)}
    (hChecked : rows.all witnessCheck = true) (hs : s ∈ rows.map Prod.fst) :
    ∃ d : ℕ, 1 < d ∧ d < 10 ^ 19 ∧ d ∣ (2 ^ (2 * s) + 1) / 5 := by
  obtain ⟨d, hd⟩ := valid_of_mem_witnesses hChecked hs
  exact ⟨d, witness_dvd hd⟩

private def compositeCheckFor (limit s : ℕ) : Bool :=
  let legacyDivisors := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67,
    71, 73, 79, 83, 89, 97]
  let divisors :=
    if limit ≤ 9751 then legacyDivisors
    else
      let extended := legacyDivisors ++ [101, 103, 107, 109, 113]
      if limit ≤ 14203 then extended
      else extended ++ [127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181,
        191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241]
  divisors.any fun d => decide (1 < d ∧ d < s ∧ d ∣ s)

private theorem not_prime_of_composite_check_for {limit s : ℕ} (h : compositeCheckFor limit s = true) :
    ¬ s.Prime := by
  obtain ⟨d, _, hd⟩ := List.any_eq_true.mp h
  obtain ⟨hdOne, hdLt, hdDvd⟩ : 1 < d ∧ d < s ∧ d ∣ s := of_decide_eq_true hd
  intro hp
  exact ((Nat.dvd_prime hp).mp hdDvd).elim hdOne.ne' hdLt.ne

private def candidateCheckFor (limit : ℕ) (survivors witnessIndices : List ℕ) (s : ℕ) : Bool :=
  if s < limit then
    decide (compositeCheckFor limit s = true ∨ s ∈ survivors ∨ s ∈ witnessIndices)
  else true

/-- Check the witnesses and coverage of one block of 64 odd indices. -/
def indexSliceCheckFor (limit : ℕ) (survivors : List ℕ) (valid : (ℕ × ℕ) → Bool)
    (start : ℕ) (rows : List (ℕ × ℕ)) : Bool :=
  let indices := rows.map Prod.fst
  rows.all valid &&
    (List.range 64).all (fun offset => candidateCheckFor limit survivors indices (start + 2 * offset))

/-- Check one block of binary half-indices below the given limit. -/
def binarySliceCheckFor (limit : ℕ) (survivors : List ℕ) (start : ℕ) (rows : List (ℕ × ℕ)) : Bool :=
  indexSliceCheckFor limit survivors witnessCheck start rows

/-- The witnesses and coverage of one block in the original extension window. -/
def binarySliceCheck (start : ℕ) (rows : List (ℕ × ℕ)) : Bool :=
  binarySliceCheckFor 9751 extensionSurvivors start rows

/-- A checked block covers all prime indices in its part of the sieve window. -/
theorem index_slice_cases_of_checked_for {s start limit : ℕ} {survivors : List ℕ}
    {valid : (ℕ × ℕ) → Bool}
    (hChecked : ∃ rows, indexSliceCheckFor limit survivors valid start rows = true)
    (hOdd : start % 2 = 1) (hp : s.Prime) (hLo : start ≤ s) (hHi : s < start + 128)
    (hRange : s < limit) (hTwo : s ≠ 2) :
    s ∈ survivors ∨ ∃ d : ℕ, valid (s, d) = true := by
  obtain ⟨j, hj⟩ := hp.odd_of_ne_two hTwo
  let offset := j - start / 2
  have hOffset : offset < 64 := by dsimp only [offset]; omega
  have hEq : start + 2 * offset = s := by dsimp only [offset]; omega
  obtain ⟨rows, hRows⟩ := hChecked
  simp only [indexSliceCheckFor, Bool.and_eq_true] at hRows
  have hCandidate := List.all_eq_true.mp hRows.2 offset (List.mem_range.mpr hOffset)
  unfold candidateCheckFor at hCandidate
  rw [hEq, if_pos hRange] at hCandidate
  rcases of_decide_eq_true hCandidate with hComposite | hSurvivor | hWitness
  · exact (not_prime_of_composite_check_for hComposite hp).elim
  · exact Or.inl hSurvivor
  · exact Or.inr (valid_of_mem_witnesses hRows.1 hWitness)

/-- A checked binary block gives a surviving index or a divisor of the normalized seed. -/
theorem binary_slice_cases_of_checked_for {s start limit : ℕ} {survivors : List ℕ}
    (hChecked : ∃ rows, binarySliceCheckFor limit survivors start rows = true)
    (hOdd : start % 2 = 1) (hp : s.Prime) (hLo : start ≤ s) (hHi : s < start + 128)
    (hRange : s < limit) (hTwo : s ≠ 2) :
    s ∈ survivors ∨ ∃ d : ℕ, 1 < d ∧ d < 10 ^ 19 ∧ d ∣ (2 ^ (2 * s) + 1) / 5 := by
  rcases index_slice_cases_of_checked_for (valid := witnessCheck) hChecked hOdd hp hLo hHi hRange hTwo
    with hSurvivor | ⟨d, hd⟩
  · exact Or.inl hSurvivor
  · exact Or.inr ⟨d, witness_dvd hd⟩

/-- A checked block covers all prime indices in its part of the sieve window. -/
theorem binary_slice_cases_of_checked {s start : ℕ}
    (hChecked : ∃ rows, binarySliceCheck start rows = true)
    (hOdd : start % 2 = 1) (hp : s.Prime) (hLo : start ≤ s) (hHi : s < start + 128)
    (hRange : s < 9751) (hTwo : s ≠ 2) :
    s ∈ extensionSurvivors ∨ ∃ d : ℕ, 1 < d ∧ d < 10 ^ 19 ∧ d ∣ (2 ^ (2 * s) + 1) / 5 :=
  binary_slice_cases_of_checked_for (limit := 9751) (survivors := extensionSurvivors)
    hChecked hOdd hp hLo hHi hRange hTwo

#print axioms small_divisor_of_mem_witnesses
#print axioms index_slice_cases_of_checked_for
#print axioms binary_slice_cases_of_checked_for
#print axioms binary_slice_cases_of_checked

end OMA.Erdos1052Z11FiveLargeBinaryHalfIndexSieve
