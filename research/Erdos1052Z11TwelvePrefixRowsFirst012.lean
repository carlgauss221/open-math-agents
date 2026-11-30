import Erdos1052Z11TwelvePrefixHeadPieces

namespace OMA.Erdos1052Z11TwelvePrefixRows

open OMA.Erdos1052Z11TwelvePrefixStages (headAt)
open OMA.Erdos1052Z11TwelvePrefixHeadPieces

set_option maxRecDepth 30000
set_option maxHeartbeats 30000000

private theorem part00 :
    (List.range 4).all (fun j => headPieceAt 57541523965341613 12 (0 + j)) = true := by
  decide +kernel

private theorem part04 :
    (List.range 1).all (fun j => headPieceAt 57541523965341613 12 (4 + j)) = true := by
  decide +kernel

private theorem part05 :
    (List.range 2).all (fun j => headPieceAt 57541523965341613 12 (5 + j)) = true := by
  decide +kernel

private theorem part07 :
    (List.range 2).all (fun j => headPieceAt 57541523965341613 12 (7 + j)) = true := by
  decide +kernel

private theorem part09 :
    (List.range 12).all (fun j => headPieceAt 57541523965341613 12 (9 + j)) = true := by
  decide +kernel

private theorem part21 :
    (List.range 11).all (fun j => headPieceAt 57541523965341613 12 (21 + j)) = true := by
  decide +kernel

private theorem this_head_checked : headAt 57541523965341613 12 = true := by
  apply head_checked_of_pieces
  intro j hj
  change j < 32 at hj
  by_cases hj0 : j < 4
  · exact check_piece_in_slice part00 j (by omega) (by omega)
  by_cases hj4 : j < 5
  · exact check_piece_in_slice part04 j (by omega) (by omega)
  by_cases hj5 : j < 7
  · exact check_piece_in_slice part05 j (by omega) (by omega)
  by_cases hj7 : j < 9
  · exact check_piece_in_slice part07 j (by omega) (by omega)
  by_cases hj9 : j < 21
  · exact check_piece_in_slice part09 j (by omega) (by omega)
  exact check_piece_in_slice part21 j (by omega) (by omega)

/-- The heavier head is checked in independent batches of its fourth-prime candidates. -/
theorem first_rows_012 :
    (List.range 1).all (fun j => headAt 57541523965341613 (12 + j)) = true := by
  change (headAt 57541523965341613 12 && true) = true
  simpa only [Bool.and_true] using this_head_checked

end OMA.Erdos1052Z11TwelvePrefixRows
