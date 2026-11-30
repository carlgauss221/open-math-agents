import Erdos1052Z11NearFifthDenominatorTraversal

namespace OMA.Erdos1052Z11NearFifthDenominatorTraversal

open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11NearSquareEarlyTraversal (squareHeads)

/-- Assemble checked rows by their head lists without evaluating the concatenated data. -/
inductive FifthDenominatorVerifiedChunks (b c : ℕ) (base : ℕ × ℕ) :
    List (List (ℕ × ℕ × ℕ)) → Prop
  | nil : FifthDenominatorVerifiedChunks b c base []
  | cons {heads : List (ℕ × ℕ × ℕ)} {tail : List (List (ℕ × ℕ × ℕ))}
      (rows : List NearFifthDenominatorRow) (hHeads : rows.map Prod.fst = heads)
      (hRows : nearFifthDenominatorRowsCheck b c base rows = true)
      (hTail : FifthDenominatorVerifiedChunks b c base tail) :
      FifthDenominatorVerifiedChunks b c base (heads :: tail)

private theorem witness_of_verified_chunks {b c : ℕ} {base : ℕ × ℕ}
    {head : ℕ × ℕ × ℕ} {chunks : List (List (ℕ × ℕ × ℕ))}
    (hCheck : FifthDenominatorVerifiedChunks b c base chunks) (hHead : head ∈ chunks.flatten) :
    ∃ ds, nearFifthDenominatorHeadCheck b c base head ds = true := by
  induction hCheck with
  | nil => simp at hHead
  | cons rows hHeads hRows _ ih =>
    rcases List.mem_append.mp hHead with hHere | hLater
    · rw [← hHeads] at hHere
      obtain ⟨row, hRow, rfl⟩ := List.mem_map.mp hHere
      exact ⟨row.2, List.all_eq_true.mp hRows row hRow⟩
    · exact ih hLater

theorem near_fifth_denominator_profile_check_of_chunks {b c : ℕ} {base : ℕ × ℕ}
    {chunks : List (List (ℕ × ℕ × ℕ))}
    (hBase : base = nearPrefixProducts b c []) (hCover : squareHeads b c = chunks.flatten)
    (hChunks : FifthDenominatorVerifiedChunks b c base chunks) :
    NearFifthDenominatorProfileCheck b c := by
  intro head hHead
  rw [← hBase]
  exact witness_of_verified_chunks hChunks (hCover ▸ hHead)

end OMA.Erdos1052Z11NearFifthDenominatorTraversal
