import Erdos1052Z11TwelvePrefixHeadPieces

namespace OMA.Erdos1052Z11TwelvePrefixRows

open OMA.Erdos1052Z11TwelvePrefixStages (headAt)
open OMA.Erdos1052Z11TwelvePrefixHeadPieces

set_option maxRecDepth 30000
set_option maxHeartbeats 30000000

private theorem part00 :
    (List.range 1).all (fun j => headPieceAt 57541523968855453 12 (0 + j)) = true := by
  decide +kernel

private theorem part01 :
    (List.range 1).all (fun j => headPieceAt 57541523968855453 12 (1 + j)) = true := by
  decide +kernel

private theorem part02 :
    (List.range 3).all (fun j => headPieceAt 57541523968855453 12 (2 + j)) = true := by
  decide +kernel

private theorem part05 :
    (List.range 12).all (fun j => headPieceAt 57541523968855453 12 (5 + j)) = true := by
  decide +kernel

private theorem part17 :
    (List.range 12).all (fun j => headPieceAt 57541523968855453 12 (17 + j)) = true := by
  decide +kernel

private theorem this_head_checked : headAt 57541523968855453 12 = true := by
  apply head_checked_of_pieces
  intro j hj
  change j < 29 at hj
  by_cases hj0 : j < 1
  · exact check_piece_in_slice part00 j (by omega) (by omega)
  by_cases hj1 : j < 2
  · exact check_piece_in_slice part01 j (by omega) (by omega)
  by_cases hj2 : j < 5
  · exact check_piece_in_slice part02 j (by omega) (by omega)
  by_cases hj5 : j < 17
  · exact check_piece_in_slice part05 j (by omega) (by omega)
  exact check_piece_in_slice part17 j (by omega) (by omega)

/-- The heavier head is checked in independent batches of its fourth-prime candidates. -/
theorem second_rows_012 :
    (List.range 1).all (fun j => headAt 57541523968855453 (12 + j)) = true := by
  change (headAt 57541523968855453 12 && true) = true
  simpa only [Bool.and_true] using this_head_checked

end OMA.Erdos1052Z11TwelvePrefixRows
