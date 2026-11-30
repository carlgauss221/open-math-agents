import Erdos1052Z11TenPrefixRowsFirst000
import Erdos1052Z11TenPrefixRowsFirst001
import Erdos1052Z11TenPrefixRowsFirst002
import Erdos1052Z11TenPrefixRowsFirst003
import Erdos1052Z11TenPrefixRowsFirst010
import Erdos1052Z11TenPrefixRowsFirst011
import Erdos1052Z11TenPrefixRowsFirst012
import Erdos1052Z11TenPrefixRowsFirst013
import Erdos1052Z11TenPrefixRowsFirst018
import Erdos1052Z11TenPrefixRowsFirst019
import Erdos1052Z11TenPrefixRowsFirst020
import Erdos1052Z11TenPrefixRowsFirst034
import Erdos1052Z11TenPrefixRowsFirst042
import Erdos1052Z11TenPrefixRowsFirst056
import Erdos1052Z11TenPrefixRowsFirst062
import Erdos1052Z11TenPrefixRowsFirst076
import Erdos1052Z11TenPrefixRowsFirst090
import Erdos1052Z11TenPrefixRowsFirst104
import Erdos1052Z11TenPrefixRowsSecond000
import Erdos1052Z11TenPrefixRowsSecond001
import Erdos1052Z11TenPrefixRowsSecond008
import Erdos1052Z11TenPrefixRowsSecond010
import Erdos1052Z11TenPrefixRowsSecond016
import Erdos1052Z11TenPrefixRowsSecond030
import Erdos1052Z11TenPrefixRowsSecond044
import Erdos1052Z11TenPrefixRowsSecond058

import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11TenPrefixRows

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11TenPrefixHeads (tenPrefixHeads)
open OMA.Erdos1052Z11TenPrefixTraversal (headCheck)

set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

private theorem first_checked (i : Fin (tenPrefixHeads 57541523965341613).length) :
    headCheck 57541523965341613 ((tenPrefixHeads 57541523965341613).get i) = true := by
  rw [← head_at_index]
  have hMax := i.isLt
  change i.val < 106 at hMax
  by_cases h0 : i.val < 1
  · exact check_in_slice first_rows_000 i.val (by omega) (by omega)
  by_cases h1 : i.val < 2
  · exact check_in_slice first_rows_001 i.val (by omega) (by omega)
  by_cases h2 : i.val < 3
  · exact check_in_slice first_rows_002 i.val (by omega) (by omega)
  by_cases h3 : i.val < 10
  · exact check_in_slice first_rows_003 i.val (by omega) (by omega)
  by_cases h4 : i.val < 11
  · exact check_in_slice first_rows_010 i.val (by omega) (by omega)
  by_cases h5 : i.val < 12
  · exact check_in_slice first_rows_011 i.val (by omega) (by omega)
  by_cases h6 : i.val < 13
  · exact check_in_slice first_rows_012 i.val (by omega) (by omega)
  by_cases h7 : i.val < 18
  · exact check_in_slice first_rows_013 i.val (by omega) (by omega)
  by_cases h8 : i.val < 19
  · exact check_in_slice first_rows_018 i.val (by omega) (by omega)
  by_cases h9 : i.val < 20
  · exact check_in_slice first_rows_019 i.val (by omega) (by omega)
  by_cases h10 : i.val < 34
  · exact check_in_slice first_rows_020 i.val (by omega) (by omega)
  by_cases h11 : i.val < 42
  · exact check_in_slice first_rows_034 i.val (by omega) (by omega)
  by_cases h12 : i.val < 56
  · exact check_in_slice first_rows_042 i.val (by omega) (by omega)
  by_cases h13 : i.val < 62
  · exact check_in_slice first_rows_056 i.val (by omega) (by omega)
  by_cases h14 : i.val < 76
  · exact check_in_slice first_rows_062 i.val (by omega) (by omega)
  by_cases h15 : i.val < 90
  · exact check_in_slice first_rows_076 i.val (by omega) (by omega)
  by_cases h16 : i.val < 104
  · exact check_in_slice first_rows_090 i.val (by omega) (by omega)
  exact check_in_slice first_rows_104 i.val (by omega) (by omega)

private theorem second_checked (i : Fin (tenPrefixHeads 57541523968855453).length) :
    headCheck 57541523968855453 ((tenPrefixHeads 57541523968855453).get i) = true := by
  rw [← head_at_index]
  have hMax := i.isLt
  change i.val < 71 at hMax
  by_cases h0 : i.val < 1
  · exact check_in_slice second_rows_000 i.val (by omega) (by omega)
  by_cases h1 : i.val < 8
  · exact check_in_slice second_rows_001 i.val (by omega) (by omega)
  by_cases h2 : i.val < 10
  · exact check_in_slice second_rows_008 i.val (by omega) (by omega)
  by_cases h3 : i.val < 16
  · exact check_in_slice second_rows_010 i.val (by omega) (by omega)
  by_cases h4 : i.val < 30
  · exact check_in_slice second_rows_016 i.val (by omega) (by omega)
  by_cases h5 : i.val < 44
  · exact check_in_slice second_rows_030 i.val (by omega) (by omega)
  by_cases h6 : i.val < 58
  · exact check_in_slice second_rows_044 i.val (by omega) (by omega)
  exact check_in_slice second_rows_058 i.val (by omega) (by omega)

theorem checked_head {b : ℕ} (hb : b ∈ partners) (i : Fin (tenPrefixHeads b).length) :
    headCheck b ((tenPrefixHeads b).get i) = true := by
  simp only [partners, Finset.mem_insert, Finset.mem_singleton] at hb
  rcases hb with rfl | rfl
  · exact first_checked i
  · exact second_checked i

end OMA.Erdos1052Z11TenPrefixRows
