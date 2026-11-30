import Erdos1052Z11TwelvePrefixRowsFirst000
import Erdos1052Z11TwelvePrefixRowsFirst001
import Erdos1052Z11TwelvePrefixRowsFirst002
import Erdos1052Z11TwelvePrefixRowsFirst003
import Erdos1052Z11TwelvePrefixRowsFirst004
import Erdos1052Z11TwelvePrefixRowsFirst012
import Erdos1052Z11TwelvePrefixRowsFirst013
import Erdos1052Z11TwelvePrefixRowsFirst014
import Erdos1052Z11TwelvePrefixRowsFirst015
import Erdos1052Z11TwelvePrefixRowsFirst016
import Erdos1052Z11TwelvePrefixRowsFirst023
import Erdos1052Z11TwelvePrefixRowsFirst024
import Erdos1052Z11TwelvePrefixRowsFirst025
import Erdos1052Z11TwelvePrefixRowsFirst026
import Erdos1052Z11TwelvePrefixRowsFirst033
import Erdos1052Z11TwelvePrefixRowsFirst034
import Erdos1052Z11TwelvePrefixRowsFirst040
import Erdos1052Z11TwelvePrefixRowsFirst056
import Erdos1052Z11TwelvePrefixRowsFirst057
import Erdos1052Z11TwelvePrefixRowsFirst058
import Erdos1052Z11TwelvePrefixRowsFirst059
import Erdos1052Z11TwelvePrefixRowsFirst067
import Erdos1052Z11TwelvePrefixRowsFirst083
import Erdos1052Z11TwelvePrefixRowsFirst084
import Erdos1052Z11TwelvePrefixRowsFirst085
import Erdos1052Z11TwelvePrefixRowsFirst086
import Erdos1052Z11TwelvePrefixRowsFirst093
import Erdos1052Z11TwelvePrefixRowsFirst109
import Erdos1052Z11TwelvePrefixRowsFirst125
import Erdos1052Z11TwelvePrefixRowsFirst141
import Erdos1052Z11TwelvePrefixRowsSecond000
import Erdos1052Z11TwelvePrefixRowsSecond001
import Erdos1052Z11TwelvePrefixRowsSecond002
import Erdos1052Z11TwelvePrefixRowsSecond010
import Erdos1052Z11TwelvePrefixRowsSecond011
import Erdos1052Z11TwelvePrefixRowsSecond012
import Erdos1052Z11TwelvePrefixRowsSecond013
import Erdos1052Z11TwelvePrefixRowsSecond020
import Erdos1052Z11TwelvePrefixRowsSecond021
import Erdos1052Z11TwelvePrefixRowsSecond037
import Erdos1052Z11TwelvePrefixRowsSecond044
import Erdos1052Z11TwelvePrefixRowsSecond045
import Erdos1052Z11TwelvePrefixRowsSecond061
import Erdos1052Z11TwelvePrefixRowsSecond063
import Erdos1052Z11TwelvePrefixRowsSecond069
import Erdos1052Z11TwelvePrefixRowsSecond085
import Erdos1052Z11TwelvePrefixRowsSecond101

import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11TwelvePrefixRows

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11TwelvePrefixHeads (twelvePrefixHeads)
open OMA.Erdos1052Z11TwelvePrefixStages (headCheck head_at_index check_in_slice)

set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

private theorem first_checked (i : Fin (twelvePrefixHeads 57541523965341613).length) :
    headCheck 57541523965341613 ((twelvePrefixHeads 57541523965341613).get i) = true := by
  rw [← head_at_index]
  have hMax := i.isLt
  change i.val < 152 at hMax
  by_cases h0 : i.val < 1
  · exact check_in_slice first_rows_000 i.val (by omega) (by omega)
  by_cases h1 : i.val < 2
  · exact check_in_slice first_rows_001 i.val (by omega) (by omega)
  by_cases h2 : i.val < 3
  · exact check_in_slice first_rows_002 i.val (by omega) (by omega)
  by_cases h3 : i.val < 4
  · exact check_in_slice first_rows_003 i.val (by omega) (by omega)
  by_cases h4 : i.val < 12
  · exact check_in_slice first_rows_004 i.val (by omega) (by omega)
  by_cases h12 : i.val < 13
  · exact check_in_slice first_rows_012 i.val (by omega) (by omega)
  by_cases h13 : i.val < 14
  · exact check_in_slice first_rows_013 i.val (by omega) (by omega)
  by_cases h14 : i.val < 15
  · exact check_in_slice first_rows_014 i.val (by omega) (by omega)
  by_cases h15 : i.val < 16
  · exact check_in_slice first_rows_015 i.val (by omega) (by omega)
  by_cases h16 : i.val < 23
  · exact check_in_slice first_rows_016 i.val (by omega) (by omega)
  by_cases h23 : i.val < 24
  · exact check_in_slice first_rows_023 i.val (by omega) (by omega)
  by_cases h24 : i.val < 25
  · exact check_in_slice first_rows_024 i.val (by omega) (by omega)
  by_cases h25 : i.val < 26
  · exact check_in_slice first_rows_025 i.val (by omega) (by omega)
  by_cases h26 : i.val < 33
  · exact check_in_slice first_rows_026 i.val (by omega) (by omega)
  by_cases h33 : i.val < 34
  · exact check_in_slice first_rows_033 i.val (by omega) (by omega)
  by_cases h34 : i.val < 40
  · exact check_in_slice first_rows_034 i.val (by omega) (by omega)
  by_cases h40 : i.val < 56
  · exact check_in_slice first_rows_040 i.val (by omega) (by omega)
  by_cases h56 : i.val < 57
  · exact check_in_slice first_rows_056 i.val (by omega) (by omega)
  by_cases h57 : i.val < 58
  · exact check_in_slice first_rows_057 i.val (by omega) (by omega)
  by_cases h58 : i.val < 59
  · exact check_in_slice first_rows_058 i.val (by omega) (by omega)
  by_cases h59 : i.val < 67
  · exact check_in_slice first_rows_059 i.val (by omega) (by omega)
  by_cases h67 : i.val < 83
  · exact check_in_slice first_rows_067 i.val (by omega) (by omega)
  by_cases h83 : i.val < 84
  · exact check_in_slice first_rows_083 i.val (by omega) (by omega)
  by_cases h84 : i.val < 85
  · exact check_in_slice first_rows_084 i.val (by omega) (by omega)
  by_cases h85 : i.val < 86
  · exact check_in_slice first_rows_085 i.val (by omega) (by omega)
  by_cases h86 : i.val < 93
  · exact check_in_slice first_rows_086 i.val (by omega) (by omega)
  by_cases h93 : i.val < 109
  · exact check_in_slice first_rows_093 i.val (by omega) (by omega)
  by_cases h109 : i.val < 125
  · exact check_in_slice first_rows_109 i.val (by omega) (by omega)
  by_cases h125 : i.val < 141
  · exact check_in_slice first_rows_125 i.val (by omega) (by omega)
  exact check_in_slice first_rows_141 i.val (by omega) (by omega)

private theorem second_checked (i : Fin (twelvePrefixHeads 57541523968855453).length) :
    headCheck 57541523968855453 ((twelvePrefixHeads 57541523968855453).get i) = true := by
  rw [← head_at_index]
  have hMax := i.isLt
  change i.val < 105 at hMax
  by_cases h0 : i.val < 1
  · exact check_in_slice second_rows_000 i.val (by omega) (by omega)
  by_cases h1 : i.val < 2
  · exact check_in_slice second_rows_001 i.val (by omega) (by omega)
  by_cases h2 : i.val < 10
  · exact check_in_slice second_rows_002 i.val (by omega) (by omega)
  by_cases h10 : i.val < 11
  · exact check_in_slice second_rows_010 i.val (by omega) (by omega)
  by_cases h11 : i.val < 12
  · exact check_in_slice second_rows_011 i.val (by omega) (by omega)
  by_cases h12 : i.val < 13
  · exact check_in_slice second_rows_012 i.val (by omega) (by omega)
  by_cases h13 : i.val < 20
  · exact check_in_slice second_rows_013 i.val (by omega) (by omega)
  by_cases h20 : i.val < 21
  · exact check_in_slice second_rows_020 i.val (by omega) (by omega)
  by_cases h21 : i.val < 37
  · exact check_in_slice second_rows_021 i.val (by omega) (by omega)
  by_cases h37 : i.val < 44
  · exact check_in_slice second_rows_037 i.val (by omega) (by omega)
  by_cases h44 : i.val < 45
  · exact check_in_slice second_rows_044 i.val (by omega) (by omega)
  by_cases h45 : i.val < 61
  · exact check_in_slice second_rows_045 i.val (by omega) (by omega)
  by_cases h61 : i.val < 63
  · exact check_in_slice second_rows_061 i.val (by omega) (by omega)
  by_cases h63 : i.val < 69
  · exact check_in_slice second_rows_063 i.val (by omega) (by omega)
  by_cases h69 : i.val < 85
  · exact check_in_slice second_rows_069 i.val (by omega) (by omega)
  by_cases h85 : i.val < 101
  · exact check_in_slice second_rows_085 i.val (by omega) (by omega)
  exact check_in_slice second_rows_101 i.val (by omega) (by omega)

theorem checked_head {b : ℕ} (hb : b ∈ partners) (i : Fin (twelvePrefixHeads b).length) :
    headCheck b ((twelvePrefixHeads b).get i) = true := by
  simp only [partners, Finset.mem_insert, Finset.mem_singleton] at hb
  rcases hb with rfl | rfl
  · exact first_checked i
  · exact second_checked i

end OMA.Erdos1052Z11TwelvePrefixRows
