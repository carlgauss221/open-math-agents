import Erdos1052Z11NearPrimeElevenPeriodicIndexCheck

namespace OMA.Erdos1052Z11NearPrimeElevenPeriodicCount

open OMA.Erdos1052Z11NearPrimeElevenPeriodicIndexCheck
  (nearPrimeElevenIndexRange nearPrimeElevenIndexRange_length_add)

set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 10000000

private theorem low_block_00 :
    (nearPrimeElevenIndexRange 191 1000).length = 58 := by
  decide +kernel

private theorem low_block_01 :
    (nearPrimeElevenIndexRange 1191 1000).length = 53 := by
  decide +kernel

private theorem low_block_02 :
    (nearPrimeElevenIndexRange 2191 1000).length = 46 := by
  decide +kernel

private theorem low_block_03 :
    (nearPrimeElevenIndexRange 3191 1000).length = 55 := by
  decide +kernel

private theorem low_block_04 :
    (nearPrimeElevenIndexRange 4191 1000).length = 40 := by
  decide +kernel

private theorem low_block_05 :
    (nearPrimeElevenIndexRange 5191 1000).length = 43 := by
  decide +kernel

private theorem low_block_06 :
    (nearPrimeElevenIndexRange 6191 1000).length = 44 := by
  decide +kernel

private theorem low_block_07 :
    (nearPrimeElevenIndexRange 7191 1000).length = 43 := by
  decide +kernel

private theorem low_block_08 :
    (nearPrimeElevenIndexRange 8191 1000).length = 44 := by
  decide +kernel

private theorem low_block_09 :
    (nearPrimeElevenIndexRange 9191 1000).length = 47 := by
  decide +kernel

private theorem low_block_10 :
    (nearPrimeElevenIndexRange 10191 1000).length = 48 := by
  decide +kernel

private theorem low_block_11 :
    (nearPrimeElevenIndexRange 11191 1000).length = 41 := by
  decide +kernel

private theorem low_block_12 :
    (nearPrimeElevenIndexRange 12191 1000).length = 42 := by
  decide +kernel

private theorem low_block_13 :
    (nearPrimeElevenIndexRange 13191 1000).length = 34 := by
  decide +kernel

private theorem low_block_14 :
    (nearPrimeElevenIndexRange 14191 1000).length = 37 := by
  decide +kernel

private theorem low_block_15 :
    (nearPrimeElevenIndexRange 15191 1000).length = 43 := by
  decide +kernel

private theorem low_block_16 :
    (nearPrimeElevenIndexRange 16191 1000).length = 49 := by
  decide +kernel

private theorem low_block_17 :
    (nearPrimeElevenIndexRange 17191 1000).length = 41 := by
  decide +kernel

private theorem low_block_18 :
    (nearPrimeElevenIndexRange 18191 1000).length = 35 := by
  decide +kernel

private theorem low_block_19 :
    (nearPrimeElevenIndexRange 19191 1000).length = 44 := by
  decide +kernel

private theorem low_block_20 :
    (nearPrimeElevenIndexRange 20191 1000).length = 34 := by
  decide +kernel

private theorem low_block_21 :
    (nearPrimeElevenIndexRange 21191 1000).length = 43 := by
  decide +kernel

private theorem low_block_22 :
    (nearPrimeElevenIndexRange 22191 1000).length = 40 := by
  decide +kernel

private theorem low_block_23 :
    (nearPrimeElevenIndexRange 23191 1000).length = 39 := by
  decide +kernel

private theorem low_block_24 :
    (nearPrimeElevenIndexRange 24191 1000).length = 24 := by
  decide +kernel

private theorem low_block_25 :
    (nearPrimeElevenIndexRange 25191 1000).length = 39 := by
  decide +kernel

private theorem low_block_26 :
    (nearPrimeElevenIndexRange 26191 1000).length = 35 := by
  decide +kernel

private theorem low_block_27 :
    (nearPrimeElevenIndexRange 27191 1000).length = 37 := by
  decide +kernel

private theorem low_block_28 :
    (nearPrimeElevenIndexRange 28191 1000).length = 39 := by
  decide +kernel

private theorem low_block_29 :
    (nearPrimeElevenIndexRange 29191 1000).length = 39 := by
  decide +kernel

private theorem low_block_30 :
    (nearPrimeElevenIndexRange 30191 1000).length = 36 := by
  decide +kernel

private theorem low_block_31 :
    (nearPrimeElevenIndexRange 31191 1000).length = 39 := by
  decide +kernel

private theorem low_block_32 :
    (nearPrimeElevenIndexRange 32191 1000).length = 44 := by
  decide +kernel

private theorem low_block_33 :
    (nearPrimeElevenIndexRange 33191 1000).length = 30 := by
  decide +kernel

private theorem low_block_34 :
    (nearPrimeElevenIndexRange 34191 1000).length = 36 := by
  decide +kernel

private theorem low_block_35 :
    (nearPrimeElevenIndexRange 35191 1000).length = 38 := by
  decide +kernel

private theorem low_block_36 :
    (nearPrimeElevenIndexRange 36191 1000).length = 38 := by
  decide +kernel

private theorem low_block_37 :
    (nearPrimeElevenIndexRange 37191 1000).length = 32 := by
  decide +kernel

private theorem low_block_38 :
    (nearPrimeElevenIndexRange 38191 1000).length = 38 := by
  decide +kernel

private theorem low_block_39 :
    (nearPrimeElevenIndexRange 39191 1000).length = 34 := by
  decide +kernel

private theorem low_block_40 :
    (nearPrimeElevenIndexRange 40191 1000).length = 28 := by
  decide +kernel

private theorem low_block_41 :
    (nearPrimeElevenIndexRange 41191 1000).length = 38 := by
  decide +kernel

private theorem add_low_counts {start left right nLeft nRight : ℕ}
    (hLeft : (nearPrimeElevenIndexRange start left).length = nLeft)
    (hRight : (nearPrimeElevenIndexRange (start + left) right).length = nRight) :
    (nearPrimeElevenIndexRange start (left + right)).length = nLeft + nRight :=
  (nearPrimeElevenIndexRange_length_add start left right).trans (congrArg₂ Nat.add hLeft hRight)

theorem near_prime_eleven_periodic_count_low :
    (nearPrimeElevenIndexRange 191 42000).length = 1687 := by
  have h1000 := low_block_00
  have h2000 : (nearPrimeElevenIndexRange 191 2000).length = 111 :=
    add_low_counts h1000 low_block_01
  have h3000 : (nearPrimeElevenIndexRange 191 3000).length = 157 :=
    add_low_counts h2000 low_block_02
  have h4000 : (nearPrimeElevenIndexRange 191 4000).length = 212 :=
    add_low_counts h3000 low_block_03
  have h5000 : (nearPrimeElevenIndexRange 191 5000).length = 252 :=
    add_low_counts h4000 low_block_04
  have h6000 : (nearPrimeElevenIndexRange 191 6000).length = 295 :=
    add_low_counts h5000 low_block_05
  have h7000 : (nearPrimeElevenIndexRange 191 7000).length = 339 :=
    add_low_counts h6000 low_block_06
  have h8000 : (nearPrimeElevenIndexRange 191 8000).length = 382 :=
    add_low_counts h7000 low_block_07
  have h9000 : (nearPrimeElevenIndexRange 191 9000).length = 426 :=
    add_low_counts h8000 low_block_08
  have h10000 : (nearPrimeElevenIndexRange 191 10000).length = 473 :=
    add_low_counts h9000 low_block_09
  have h11000 : (nearPrimeElevenIndexRange 191 11000).length = 521 :=
    add_low_counts h10000 low_block_10
  have h12000 : (nearPrimeElevenIndexRange 191 12000).length = 562 :=
    add_low_counts h11000 low_block_11
  have h13000 : (nearPrimeElevenIndexRange 191 13000).length = 604 :=
    add_low_counts h12000 low_block_12
  have h14000 : (nearPrimeElevenIndexRange 191 14000).length = 638 :=
    add_low_counts h13000 low_block_13
  have h15000 : (nearPrimeElevenIndexRange 191 15000).length = 675 :=
    add_low_counts h14000 low_block_14
  have h16000 : (nearPrimeElevenIndexRange 191 16000).length = 718 :=
    add_low_counts h15000 low_block_15
  have h17000 : (nearPrimeElevenIndexRange 191 17000).length = 767 :=
    add_low_counts h16000 low_block_16
  have h18000 : (nearPrimeElevenIndexRange 191 18000).length = 808 :=
    add_low_counts h17000 low_block_17
  have h19000 : (nearPrimeElevenIndexRange 191 19000).length = 843 :=
    add_low_counts h18000 low_block_18
  have h20000 : (nearPrimeElevenIndexRange 191 20000).length = 887 :=
    add_low_counts h19000 low_block_19
  have h21000 : (nearPrimeElevenIndexRange 191 21000).length = 921 :=
    add_low_counts h20000 low_block_20
  have h22000 : (nearPrimeElevenIndexRange 191 22000).length = 964 :=
    add_low_counts h21000 low_block_21
  have h23000 : (nearPrimeElevenIndexRange 191 23000).length = 1004 :=
    add_low_counts h22000 low_block_22
  have h24000 : (nearPrimeElevenIndexRange 191 24000).length = 1043 :=
    add_low_counts h23000 low_block_23
  have h25000 : (nearPrimeElevenIndexRange 191 25000).length = 1067 :=
    add_low_counts h24000 low_block_24
  have h26000 : (nearPrimeElevenIndexRange 191 26000).length = 1106 :=
    add_low_counts h25000 low_block_25
  have h27000 : (nearPrimeElevenIndexRange 191 27000).length = 1141 :=
    add_low_counts h26000 low_block_26
  have h28000 : (nearPrimeElevenIndexRange 191 28000).length = 1178 :=
    add_low_counts h27000 low_block_27
  have h29000 : (nearPrimeElevenIndexRange 191 29000).length = 1217 :=
    add_low_counts h28000 low_block_28
  have h30000 : (nearPrimeElevenIndexRange 191 30000).length = 1256 :=
    add_low_counts h29000 low_block_29
  have h31000 : (nearPrimeElevenIndexRange 191 31000).length = 1292 :=
    add_low_counts h30000 low_block_30
  have h32000 : (nearPrimeElevenIndexRange 191 32000).length = 1331 :=
    add_low_counts h31000 low_block_31
  have h33000 : (nearPrimeElevenIndexRange 191 33000).length = 1375 :=
    add_low_counts h32000 low_block_32
  have h34000 : (nearPrimeElevenIndexRange 191 34000).length = 1405 :=
    add_low_counts h33000 low_block_33
  have h35000 : (nearPrimeElevenIndexRange 191 35000).length = 1441 :=
    add_low_counts h34000 low_block_34
  have h36000 : (nearPrimeElevenIndexRange 191 36000).length = 1479 :=
    add_low_counts h35000 low_block_35
  have h37000 : (nearPrimeElevenIndexRange 191 37000).length = 1517 :=
    add_low_counts h36000 low_block_36
  have h38000 : (nearPrimeElevenIndexRange 191 38000).length = 1549 :=
    add_low_counts h37000 low_block_37
  have h39000 : (nearPrimeElevenIndexRange 191 39000).length = 1587 :=
    add_low_counts h38000 low_block_38
  have h40000 : (nearPrimeElevenIndexRange 191 40000).length = 1621 :=
    add_low_counts h39000 low_block_39
  have h41000 : (nearPrimeElevenIndexRange 191 41000).length = 1649 :=
    add_low_counts h40000 low_block_40
  exact add_low_counts h41000 low_block_41

#print axioms near_prime_eleven_periodic_count_low

end OMA.Erdos1052Z11NearPrimeElevenPeriodicCount
