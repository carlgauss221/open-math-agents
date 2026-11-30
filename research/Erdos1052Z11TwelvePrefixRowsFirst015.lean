import Erdos1052Z11TwelvePrefixHeadPieces

namespace OMA.Erdos1052Z11TwelvePrefixRows

open OMA.Erdos1052Z11TwelvePrefixStages (headAt)
open OMA.Erdos1052Z11TwelvePrefixHeadPieces

set_option maxRecDepth 30000
set_option maxHeartbeats 30000000

private theorem part00 :
    (List.range 2).all (fun j => headPieceAt 57541523965341613 15 (0 + j)) = true := by
  decide +kernel

private theorem part02 :
    (List.range 1).all (fun j => headPieceAt 57541523965341613 15 (2 + j)) = true := by
  decide +kernel

private theorem part03 :
    (List.range 1).all (fun j => headPieceAt 57541523965341613 15 (3 + j)) = true := by
  decide +kernel

private theorem part04 :
    (List.range 1).all (fun j => headPieceAt 57541523965341613 15 (4 + j)) = true := by
  decide +kernel

private theorem part05 :
    (List.range 12).all (fun j => headPieceAt 57541523965341613 15 (5 + j)) = true := by
  decide +kernel

private theorem part17 :
    (List.range 12).all (fun j => headPieceAt 57541523965341613 15 (17 + j)) = true := by
  decide +kernel

private theorem part29 :
    (List.range 3).all (fun j => headPieceAt 57541523965341613 15 (29 + j)) = true := by
  decide +kernel

private theorem this_head_checked : headAt 57541523965341613 15 = true := by
  apply head_checked_of_pieces
  intro j hj
  change j < 32 at hj
  by_cases hj0 : j < 2
  · exact check_piece_in_slice part00 j (by omega) (by omega)
  by_cases hj2 : j < 3
  · exact check_piece_in_slice part02 j (by omega) (by omega)
  by_cases hj3 : j < 4
  · exact check_piece_in_slice part03 j (by omega) (by omega)
  by_cases hj4 : j < 5
  · exact check_piece_in_slice part04 j (by omega) (by omega)
  by_cases hj5 : j < 17
  · exact check_piece_in_slice part05 j (by omega) (by omega)
  by_cases hj17 : j < 29
  · exact check_piece_in_slice part17 j (by omega) (by omega)
  exact check_piece_in_slice part29 j (by omega) (by omega)

/-- The heavier head is checked in independent batches of its fourth-prime candidates. -/
theorem first_rows_015 :
    (List.range 1).all (fun j => headAt 57541523965341613 (15 + j)) = true := by
  change (headAt 57541523965341613 15 && true) = true
  simpa only [Bool.and_true] using this_head_checked

end OMA.Erdos1052Z11TwelvePrefixRows
