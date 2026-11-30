import Erdos1052Z11TwelvePrefixFifthPieces

namespace OMA.Erdos1052Z11TwelvePrefixRows

open OMA.Erdos1052Z11TwelvePrefixStages (headAt)
open OMA.Erdos1052Z11TwelvePrefixHeadPieces
open OMA.Erdos1052Z11TwelvePrefixFifthPieces

set_option maxRecDepth 30000
set_option maxHeartbeats 30000000

private theorem part00 :
    (List.range 12).all (fun j => headPieceAt 57541523965341613 0 (0 + j)) = true := by
  decide +kernel

private theorem part12 :
    (List.range 1).all (fun j => headPieceAt 57541523965341613 0 (12 + j)) = true := by
  decide +kernel

private theorem part13fifth00 :
    (List.range 18).all (fun k => headFifthPieceAt 57541523965341613 0 13 (0 + k)) = true := by
  decide +kernel

private theorem part13fifth18 :
    (List.range 18).all (fun k => headFifthPieceAt 57541523965341613 0 13 (18 + k)) = true := by
  decide +kernel

private theorem part13fifth36 :
    (List.range 8).all (fun k => headFifthPieceAt 57541523965341613 0 13 (36 + k)) = true := by
  decide +kernel

private theorem part13fifth44 :
    (List.range 2).all (fun k => headFifthPieceAt 57541523965341613 0 13 (44 + k)) = true := by
  decide +kernel

private theorem part13fifth46 :
    (List.range 2).all (fun k => headFifthPieceAt 57541523965341613 0 13 (46 + k)) = true := by
  decide +kernel

private theorem part13fifth48 :
    (List.range 18).all (fun k => headFifthPieceAt 57541523965341613 0 13 (48 + k)) = true := by
  decide +kernel

private theorem part13fifth66 :
    (List.range 5).all (fun k => headFifthPieceAt 57541523965341613 0 13 (66 + k)) = true := by
  decide +kernel

private theorem part13checked : headPieceAt 57541523965341613 0 13 = true := by
  apply fourth_piece_checked_of_fifth_pieces
  intro k hk
  change k < 71 at hk
  by_cases h0 : k < 18
  · exact check_fifth_piece_in_slice part13fifth00 k (by omega) (by omega)
  by_cases h18 : k < 36
  · exact check_fifth_piece_in_slice part13fifth18 k (by omega) (by omega)
  by_cases h36 : k < 44
  · exact check_fifth_piece_in_slice part13fifth36 k (by omega) (by omega)
  by_cases h44 : k < 46
  · exact check_fifth_piece_in_slice part13fifth44 k (by omega) (by omega)
  by_cases h46 : k < 48
  · exact check_fifth_piece_in_slice part13fifth46 k (by omega) (by omega)
  by_cases h48 : k < 66
  · exact check_fifth_piece_in_slice part13fifth48 k (by omega) (by omega)
  exact check_fifth_piece_in_slice part13fifth66 k (by omega) (by omega)

private theorem part13 :
    (List.range 1).all (fun j => headPieceAt 57541523965341613 0 (13 + j)) = true := by
  change (headPieceAt 57541523965341613 0 13 && true) = true
  simpa only [Bool.and_true] using part13checked

private theorem part14 :
    (List.range 12).all (fun j => headPieceAt 57541523965341613 0 (14 + j)) = true := by
  decide +kernel

private theorem part26 :
    (List.range 6).all (fun j => headPieceAt 57541523965341613 0 (26 + j)) = true := by
  decide +kernel

private theorem this_head_checked : headAt 57541523965341613 0 = true := by
  apply head_checked_of_pieces
  intro j hj
  change j < 32 at hj
  by_cases hj0 : j < 12
  · exact check_piece_in_slice part00 j (by omega) (by omega)
  by_cases hj12 : j < 13
  · exact check_piece_in_slice part12 j (by omega) (by omega)
  by_cases hj13 : j < 14
  · exact check_piece_in_slice part13 j (by omega) (by omega)
  by_cases hj14 : j < 26
  · exact check_piece_in_slice part14 j (by omega) (by omega)
  exact check_piece_in_slice part26 j (by omega) (by omega)

/-- The heavier head is checked in independent batches of its fourth-prime candidates. -/
theorem first_rows_000 :
    (List.range 1).all (fun j => headAt 57541523965341613 (0 + j)) = true := by
  change (headAt 57541523965341613 0 && true) = true
  simpa only [Bool.and_true] using this_head_checked

end OMA.Erdos1052Z11TwelvePrefixRows
