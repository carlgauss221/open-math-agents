import Erdos1052Z11TwelvePrefixHeadPieces

namespace OMA.Erdos1052Z11TwelvePrefixRows

open OMA.Erdos1052Z11TwelvePrefixStages (headAt)
open OMA.Erdos1052Z11TwelvePrefixHeadPieces

set_option maxRecDepth 30000
set_option maxHeartbeats 30000000

private theorem part00 :
    (List.range 2).all (fun j => headPieceAt 57541523965341613 85 (0 + j)) = true := by
  decide +kernel

private theorem part02 :
    (List.range 1).all (fun j => headPieceAt 57541523965341613 85 (2 + j)) = true := by
  decide +kernel

private theorem part03 :
    (List.range 12).all (fun j => headPieceAt 57541523965341613 85 (3 + j)) = true := by
  decide +kernel

private theorem part15 :
    (List.range 12).all (fun j => headPieceAt 57541523965341613 85 (15 + j)) = true := by
  decide +kernel

private theorem part27 :
    (List.range 5).all (fun j => headPieceAt 57541523965341613 85 (27 + j)) = true := by
  decide +kernel

private theorem this_head_checked : headAt 57541523965341613 85 = true := by
  apply head_checked_of_pieces
  intro j hj
  change j < 32 at hj
  by_cases hj0 : j < 2
  · exact check_piece_in_slice part00 j (by omega) (by omega)
  by_cases hj2 : j < 3
  · exact check_piece_in_slice part02 j (by omega) (by omega)
  by_cases hj3 : j < 15
  · exact check_piece_in_slice part03 j (by omega) (by omega)
  by_cases hj15 : j < 27
  · exact check_piece_in_slice part15 j (by omega) (by omega)
  exact check_piece_in_slice part27 j (by omega) (by omega)

/-- The heavier head is checked in independent batches of its fourth-prime candidates. -/
theorem first_rows_085 :
    (List.range 1).all (fun j => headAt 57541523965341613 (85 + j)) = true := by
  change (headAt 57541523965341613 85 && true) = true
  simpa only [Bool.and_true] using this_head_checked

end OMA.Erdos1052Z11TwelvePrefixRows
