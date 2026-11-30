import Erdos1052Z11NearFifthDenominatorCheck
import Erdos1052Z11NearSquareEarlyTraversal
import Erdos1052Z11NearFourteenNinthCut

namespace OMA.Erdos1052Z11NearFifthDenominatorTraversal

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open OMA.Erdos1052Z11NearFourteenNinthCut (NearFourteenEightCatalogs)
open OMA.Erdos1052Z11NearSquareEarlyTraversal
  (squareHeads squareHead_mem squareFourthChoices squareFourth_mem squareFifthChoices squareFifth_mem)
open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)
open OMA.Erdos1052Z11NearFifthDenominatorCheck (nearFifthDenominatorCheck)

/-- Check aligned pairs and require both lists to end together. -/
private def alignedAll (check : α → β → Bool) : List α → List β → Bool
  | [], [] => true
  | x :: xs, d :: ds => check x d && alignedAll check xs ds
  | _, _ => false

private theorem aligned_witness {check : α → β → Bool} {xs : List α} {ds : List β} {x : α}
    (hx : x ∈ xs) (hCheck : alignedAll check xs ds = true) : ∃ d, check x d = true := by
  induction xs generalizing ds with
  | nil => simp at hx
  | cons y ys ih =>
    cases ds with
    | nil => simp [alignedAll] at hCheck
    | cons d ds =>
      simp only [alignedAll, Bool.and_eq_true] at hCheck
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨d, hCheck.1⟩
      · exact ih hx hCheck.2

abbrev NearFifthDenominatorRow := (ℕ × ℕ × ℕ) × List (List ℕ)

/-- Compare one row with the fourth and fifth catalogues for its first three entries. -/
def nearFifthDenominatorHeadCheck (b c : ℕ) (base : ℕ × ℕ)
    (head : ℕ × ℕ × ℕ) (ds : List (List ℕ)) : Bool :=
  let (p,q,r) := head
  let R3 := [p,q,r].foldl extendProducts base
  alignedAll (fun s denominators =>
    let R4 := extendProducts R3 s
    alignedAll (fun t d => nearFifthDenominatorCheck (extendProducts R4 t) d)
      (squareFifthChoices b c p q r s R4) denominators)
    (squareFourthChoices b c p q r R3) ds

def nearFifthDenominatorRowsCheck (b c : ℕ) (base : ℕ × ℕ)
    (rows : List NearFifthDenominatorRow) : Bool :=
  rows.all fun row => nearFifthDenominatorHeadCheck b c base row.1 row.2

theorem near_fifth_denominator_rows_check_append (b c : ℕ) (base : ℕ × ℕ)
    (xs ys : List NearFifthDenominatorRow) :
    nearFifthDenominatorRowsCheck b c base (xs ++ ys) =
      (nearFifthDenominatorRowsCheck b c base xs && nearFifthDenominatorRowsCheck b c base ys) := by
  simp only [nearFifthDenominatorRowsCheck, List.all_append]

/-- Every admissible head has a complete, aligned certificate row. -/
def NearFifthDenominatorProfileCheck (b c : ℕ) : Prop :=
  ∀ head ∈ squareHeads b c, ∃ ds,
    nearFifthDenominatorHeadCheck b c (nearPrefixProducts b c []) head ds = true

theorem near_fifth_denominator_profile_check_of_rows {b c : ℕ} {base : ℕ × ℕ}
    {rows : List NearFifthDenominatorRow} (hBase : base = nearPrefixProducts b c [])
    (hCover : squareHeads b c = rows.map Prod.fst)
    (hRows : nearFifthDenominatorRowsCheck b c base rows = true) :
    NearFifthDenominatorProfileCheck b c := by
  intro head hHead
  rw [hCover] at hHead
  obtain ⟨row, hRow, rfl⟩ := List.mem_map.mp hHead
  refine ⟨row.2, ?_⟩
  rw [← hBase]
  exact List.all_eq_true.mp hRows row hRow

/-- The actual fifth prefix obtains a witness from a checked profile. -/
theorem near_fifth_denominator_witness_of_profile_check {b c p q r s t u v w : ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hProfile : NearFifthDenominatorProfileCheck b c)
    (hCat : NearFourteenEightCatalogs b c p q r s t u v w) :
    ∃ d, nearFifthDenominatorCheck (nearPrefixProducts b c [p,q,r,s,t]) d = true := by
  have hHead := squareHead_mem hCat.first hCat.second hCat.third hCat.firstCut hCat.secondCut hCat.thirdCut
  have hs := squareFourth_mem hb hc hCat.fourth hCat.fourthCut
  have ht := squareFifth_mem hb hc hCat.first hCat.second hCat.third hCat.fourth hCat.fifth hCat.fifthCut
  obtain ⟨ds, hHeadCheck⟩ := hProfile (p,q,r) hHead
  obtain ⟨d4, hFourthCheck⟩ := aligned_witness hs hHeadCheck
  exact aligned_witness (check := fun t' d =>
    nearFifthDenominatorCheck (extendProducts (nearPrefixProducts b c [p,q,r,s]) t') d)
    ht hFourthCheck

end OMA.Erdos1052Z11NearFifthDenominatorTraversal
