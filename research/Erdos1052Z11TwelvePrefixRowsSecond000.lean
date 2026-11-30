import Erdos1052Z11TwelvePrefixFifthPieces

namespace OMA.Erdos1052Z11TwelvePrefixRows

open OMA.Erdos1052Z11TwelvePrefixStages (headAt)
open OMA.Erdos1052Z11TwelvePrefixHeadPieces
open OMA.Erdos1052Z11TwelvePrefixFifthPieces

set_option maxRecDepth 30000
set_option maxHeartbeats 30000000

private theorem part00 :
    (List.range 11).all (fun j => headPieceAt 57541523968855453 0 (0 + j)) = true := by
  decide +kernel

private theorem part11fifth00 :
    (List.range 18).all (fun k => headFifthPieceAt 57541523968855453 0 11 (0 + k)) = true := by
  decide +kernel

private theorem part11fifth18 :
    (List.range 18).all (fun k => headFifthPieceAt 57541523968855453 0 11 (18 + k)) = true := by
  decide +kernel

private theorem part11fifth36 :
    (List.range 4).all (fun k => headFifthPieceAt 57541523968855453 0 11 (36 + k)) = true := by
  decide +kernel

private theorem part11fifth40 :
    (List.range 2).all (fun k => headFifthPieceAt 57541523968855453 0 11 (40 + k)) = true := by
  decide +kernel

private theorem part11fifth42 :
    (List.range 1).all (fun k => headFifthPieceAt 57541523968855453 0 11 (42 + k)) = true := by
  decide +kernel

private theorem part11fifth43 :
    (List.range 18).all (fun k => headFifthPieceAt 57541523968855453 0 11 (43 + k)) = true := by
  decide +kernel

private theorem part11fifth61 :
    (List.range 4).all (fun k => headFifthPieceAt 57541523968855453 0 11 (61 + k)) = true := by
  decide +kernel

private theorem part11checked : headPieceAt 57541523968855453 0 11 = true := by
  apply fourth_piece_checked_of_fifth_pieces
  intro k hk
  change k < 65 at hk
  by_cases h0 : k < 18
  · exact check_fifth_piece_in_slice part11fifth00 k (by omega) (by omega)
  by_cases h18 : k < 36
  · exact check_fifth_piece_in_slice part11fifth18 k (by omega) (by omega)
  by_cases h36 : k < 40
  · exact check_fifth_piece_in_slice part11fifth36 k (by omega) (by omega)
  by_cases h40 : k < 42
  · exact check_fifth_piece_in_slice part11fifth40 k (by omega) (by omega)
  by_cases h42 : k < 43
  · exact check_fifth_piece_in_slice part11fifth42 k (by omega) (by omega)
  by_cases h43 : k < 61
  · exact check_fifth_piece_in_slice part11fifth43 k (by omega) (by omega)
  exact check_fifth_piece_in_slice part11fifth61 k (by omega) (by omega)

private theorem part11 :
    (List.range 1).all (fun j => headPieceAt 57541523968855453 0 (11 + j)) = true := by
  change (headPieceAt 57541523968855453 0 11 && true) = true
  simpa only [Bool.and_true] using part11checked

private theorem part12 :
    (List.range 12).all (fun j => headPieceAt 57541523968855453 0 (12 + j)) = true := by
  decide +kernel

private theorem part24 :
    (List.range 5).all (fun j => headPieceAt 57541523968855453 0 (24 + j)) = true := by
  decide +kernel

private theorem this_head_checked : headAt 57541523968855453 0 = true := by
  apply head_checked_of_pieces
  intro j hj
  change j < 29 at hj
  by_cases hj0 : j < 11
  · exact check_piece_in_slice part00 j (by omega) (by omega)
  by_cases hj11 : j < 12
  · exact check_piece_in_slice part11 j (by omega) (by omega)
  by_cases hj12 : j < 24
  · exact check_piece_in_slice part12 j (by omega) (by omega)
  exact check_piece_in_slice part24 j (by omega) (by omega)

/-- The heavier head is checked in independent batches of its fourth-prime candidates. -/
theorem second_rows_000 :
    (List.range 1).all (fun j => headAt 57541523968855453 (0 + j)) = true := by
  change (headAt 57541523968855453 0 && true) = true
  simpa only [Bool.and_true] using this_head_checked

end OMA.Erdos1052Z11TwelvePrefixRows
