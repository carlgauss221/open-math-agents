import Erdos1052Z11CompositeElevenHalfDataAtTwenty

namespace OMA.Erdos1052Z11CompositeElevenSeedPairsAtTwenty

open OMA.Erdos1052Z11CompositeElevenHalfDataAtTwenty (compositeElevenHalfIndicesAtTwenty)

set_option maxRecDepth 18000
set_option maxHeartbeats 9000000
set_option exponentiation.threshold 2600

/-- The normalized eleven seed at an odd half-index. -/
def seedAt (i : ℕ) : ℕ := (1 + 11 ^ (2 * i)) / 122

/-- The square half-indices among the twenty-exterior candidates. -/
def squareHalfIndices : Finset ℕ := {175561, 177241, 208849}

private def seedPairs : List (ℕ × ℕ) :=
  [(191, 419), (191, 503), (191, 607), (191, 787), (191, 823),
   (191, 953), (191, 1181), (191, 1223), (193, 419), (193, 421),
   (193, 449), (193, 647), (193, 787), (193, 953), (193, 1229),
   (419, 419), (419, 449), (419, 457), (421, 421), (421, 449),
   (421, 503), (421, 569), (449, 457), (457, 457), (457, 503)]

private theorem seed_pairs_cover :
    (seedPairs.map (fun row => row.1 * row.2)).toFinset =
      compositeElevenHalfIndicesAtTwenty := by
  decide +kernel

private def validSeedPair (row : ℕ × ℕ) : Prop :=
  Odd row.1 ∧ Odd row.2 ∧
    191 ≤ row.1 ∧ 191 ≤ row.2 ∧ row.1 ≤ 1287 ∧ row.2 ≤ 1287 ∧
    (row.1 ≠ row.2 → (seedAt row.1).Coprime (seedAt row.2)) ∧
    (row.1 = row.2 → row.1 * row.2 ∈ squareHalfIndices)

private instance (row : ℕ × ℕ) : Decidable (validSeedPair row) := by
  unfold validSeedPair
  infer_instance

private theorem seed_pairs_checked :
    (seedPairs.all fun row => decide (validSeedPair row)) = true := by
  decide +kernel

/-- A mixed half-index supplies two coprime normalized seeds.
The remaining equal pairs are the three recorded squares. -/
theorem composite_eleven_seed_pair_of_mem {t : ℕ}
    (ht : t ∈ compositeElevenHalfIndicesAtTwenty) :
    ∃ p q : ℕ, Odd p ∧ Odd q ∧ 191 ≤ p ∧ 191 ≤ q ∧ p ≤ 1287 ∧ q ≤ 1287 ∧
      t = p * q ∧ (p ≠ q → (seedAt p).Coprime (seedAt q)) ∧
      (p = q → t ∈ squareHalfIndices) := by
  rw [← seed_pairs_cover] at ht
  obtain ⟨⟨p,q⟩, hPair, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
  obtain ⟨hpOdd, hqOdd, hpLo, hqLo, hpHi, hqHi, hCoprime, hSquare⟩ :
      validSeedPair (p,q) :=
    of_decide_eq_true (List.all_eq_true.mp seed_pairs_checked (p,q) hPair)
  exact ⟨p,q,hpOdd,hqOdd,hpLo,hqLo,hpHi,hqHi,rfl,hCoprime,hSquare⟩

/-- The composite indices within the uniform eleven-exponent cap for eight large exteriors. -/
theorem composite_eleven_half_indices_at_eight_cases {t : ℕ}
    (ht : t ∈ compositeElevenHalfIndicesAtTwenty) (hHi : t ≤ 133131) :
    t ∈ ({80029, 80867, 81253, 86657, 96073, 115937, 124871} : Finset ℕ) :=
  (by decide +kernel :
    ∀ t ∈ compositeElevenHalfIndicesAtTwenty, t ≤ 133131 →
      t ∈ ({80029, 80867, 81253, 86657, 96073, 115937, 124871} : Finset ℕ)) t ht hHi

theorem square_half_index_cases_under_379078 {t : ℕ}
    (ht : t ∈ squareHalfIndices) (hHi : 2 * t ≤ 379078) :
    t = 175561 ∨ t = 177241 :=
  (by decide +kernel : ∀ t ∈ squareHalfIndices, 2 * t ≤ 379078 →
    t = 175561 ∨ t = 177241) t ht hHi

#print axioms composite_eleven_seed_pair_of_mem
#print axioms composite_eleven_half_indices_at_eight_cases
#print axioms square_half_index_cases_under_379078

end OMA.Erdos1052Z11CompositeElevenSeedPairsAtTwenty
