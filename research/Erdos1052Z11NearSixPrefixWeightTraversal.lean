import Erdos1052Z11NearSixPrefixWeightArithmetic
import Erdos1052Z11NearHeavyPrefixHeadsAt2446Data
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearSixPrefixWeight

open OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446 (nearHighHeadRows)
open private nearHighHeadProfile from Erdos1052Z11NearHeavyPrefixHeadsAt2446Data
open private W from Erdos1052Z11NearSixPrefixWeightArithmetic

set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

/-- The entries for a fixed first prime, before converting the stored indices to primes. -/
def encodedHeadRows (b c p : ℕ) : List (ℕ × ℕ × List ℕ) :=
  (nearHighHeadProfile b c).2.flatMap fun group =>
    if group.1 = p then group.2 else []

private def encodedHeadCheck (b c p : ℕ) (values : Array ℕ) : ℕ × ℕ × List ℕ → Bool
  | (i, j, indices) =>
    let q := values[i]!
    let r := values[j]!
    let R := nearWeightProducts b c [p, q, r]
    let weight := W c + W p + W q + W r
    indices.all fun k =>
      let s := values[k]!
      nearSixPrefixTailCheck (extendWeightProducts R s) (weight + W s) s

/-- Check a slice of the encoded groups that share their first three primes. -/
def encodedHeadSliceCheck (b c p start count : ℕ) : Bool :=
  (((encodedHeadRows b c p).drop start).take count).all (encodedHeadCheck b c p (nearHighHeadProfile b c).1)

theorem encoded_head_slice_append {b c p start n m : ℕ}
    (hFirst : encodedHeadSliceCheck b c p start n = true)
    (hSecond : encodedHeadSliceCheck b c p (start + n) m = true) :
    encodedHeadSliceCheck b c p start (n + m) = true := by
  unfold encodedHeadSliceCheck at hFirst hSecond ⊢
  rw [List.take_add, List.drop_drop, List.all_append, hFirst, hSecond]
  rfl

/-- The encoded traversal covers every decoded head once its slice checks pass. -/
theorem near_six_heads_checked_of_encoded {b c p count : ℕ}
    (hLength : (encodedHeadRows b c p).length ≤ count)
    (hCheck : encodedHeadSliceCheck b c p 0 count = true) :
    (nearHighHeadRows b c p).all (nearSixPrefixHeadCheck b c) = true := by
  have hAll : (encodedHeadRows b c p).all (encodedHeadCheck b c p (nearHighHeadProfile b c).1) = true := by
    simpa only [encodedHeadSliceCheck, List.drop_zero, List.take_of_length_le hLength] using hCheck
  apply List.all_eq_true.mpr
  intro head hHead
  unfold nearHighHeadRows at hHead
  obtain ⟨entry, hEntry, hRow⟩ := List.mem_flatMap.mp hHead
  split at hRow
  · rename_i hP
    obtain ⟨row, hIn, hDec⟩ := List.mem_flatMap.mp hRow
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hDec
    have hEnc : row ∈ encodedHeadRows b c p := List.mem_flatMap.mpr ⟨entry, hEntry, by
      rw [if_pos hP]
      exact hIn⟩
    have hEncoded := List.all_eq_true.mp hAll row hEnc
    rcases row with ⟨q,r,indices⟩
    exact List.all_eq_true.mp hEncoded k hk
  · exact (List.not_mem_nil hRow).elim

end OMA.Erdos1052Z11NearSixPrefixWeight
