import Erdos1052ElevenOfficialPrimeBlock

/-!
Trial division and Pocklington certificates for factors from the following records.
https://factordb.com/index.php?id=1000000000047921522
https://factordb.com/index.php?id=1000000000045921522

PARI/GP 2.17.2 supplied factorizations of p−1. The kernel verifies the selected
divisors of p−1, the modular witnesses and the primality of their support.
-/

namespace OMA.Erdos1052BLSAuxiliaryPrimes2998

open Erdos1052Pocklington (prime_from_partial_factor_list unit_of_coprime_residue)

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem arithmetic_prime_3 : Nat.Prime 3 := by norm_num

theorem arithmetic_prime_5 : Nat.Prime 5 := by norm_num

theorem arithmetic_prime_11 : Nat.Prime 11 := by norm_num

theorem arithmetic_prime_29 : Nat.Prime 29 := by norm_num

theorem arithmetic_prime_43 : Nat.Prime 43 := by norm_num

theorem arithmetic_prime_1493 : Nat.Prime 1493 := by norm_num

theorem arithmetic_prime_1499 : Nat.Prime 1499 := by norm_num

theorem arithmetic_prime_1511 : Nat.Prime 1511 := by norm_num

theorem arithmetic_prime_1933 : Nat.Prime 1933 := by norm_num

theorem arithmetic_prime_5881 : Nat.Prime 5881 := by norm_num

theorem arithmetic_prime_8821 : Nat.Prime 8821 := by norm_num

theorem arithmetic_prime_11621 : Nat.Prime 11621 := by norm_num

theorem arithmetic_prime_38833 : Nat.Prime 38833 := by norm_num

theorem arithmetic_prime_45319 : Nat.Prime 45319 := by norm_num

theorem arithmetic_prime_47339 : Nat.Prime 47339 := by norm_num

theorem arithmetic_prime_162641 : Nat.Prime 162641 := by norm_num

theorem arithmetic_prime_315739 : Nat.Prime 315739 := by norm_num

theorem arithmetic_prime_715189 : Nat.Prime 715189 := by norm_num

theorem arithmetic_prime_841021 : Nat.Prime 841021 := by norm_num

theorem arithmetic_prime_1511821 : Nat.Prime 1511821 := by norm_num

theorem arithmetic_prime_1623931 : Nat.Prime 1623931 := by norm_num

theorem arithmetic_prime_3671627 : Nat.Prime 3671627 := by norm_num

theorem arithmetic_prime_15372047 : Nat.Prime 15372047 := by norm_num

theorem arithmetic_prime_16449427 : Nat.Prime 16449427 := by norm_num

theorem arithmetic_prime_26912243 : Nat.Prime 26912243 := by norm_num

theorem arithmetic_prime_28672307 : Nat.Prime 28672307 := by norm_num

theorem arithmetic_prime_36674501 : Nat.Prime 36674501 := by norm_num

theorem arithmetic_prime_39676423 : Nat.Prime 39676423 := by norm_num

theorem arithmetic_prime_55527473 : Nat.Prime 55527473 := by norm_num

theorem arithmetic_prime_103216411 : Nat.Prime 103216411 := by
  apply prime_from_partial_factor_list ((2 : ℕ) : ZMod 103216411) [(1511, 1), (3, 3)]
  · decide
  · decide +kernel
  · decide +kernel
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact arithmetic_prime_1511
    · exact arithmetic_prime_3
  · rw [show (103216411 - 1 : ℕ) = 103216410 by decide +kernel]
    have h : ((2 : ℕ) : ZMod 103216411) ^ 103216410 = ((1 : ℕ) : ZMod 103216411) := by
      reduce_mod_char
    simpa only [Nat.cast_one] using h
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · change IsUnit (((2 : ℕ) : ZMod 103216411) ^ ((103216411 - 1) / 1511) - 1)
      rw [show (103216411 - 1 : ℕ) / 1511 = 68310 by decide +kernel]
      exact unit_of_coprime_residue
        (show ((2 : ℕ) : ZMod 103216411) ^ 68310 = ((31471054 : ℕ) : ZMod 103216411)
          from by reduce_mod_char)
        (by decide) (by decide +kernel)
    · change IsUnit (((2 : ℕ) : ZMod 103216411) ^ ((103216411 - 1) / 3) - 1)
      rw [show (103216411 - 1 : ℕ) / 3 = 34405470 by decide +kernel]
      exact unit_of_coprime_residue
        (show ((2 : ℕ) : ZMod 103216411) ^ 34405470 = ((66258309 : ℕ) : ZMod 103216411)
          from by reduce_mod_char)
        (by decide) (by decide +kernel)

theorem arithmetic_prime_136063891 : Nat.Prime 136063891 := by
  apply prime_from_partial_factor_list ((2 : ℕ) : ZMod 136063891) [(1511821, 1)]
  · decide
  · decide +kernel
  · decide +kernel
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact arithmetic_prime_1511821
  · rw [show (136063891 - 1 : ℕ) = 136063890 by decide +kernel]
    have h : ((2 : ℕ) : ZMod 136063891) ^ 136063890 = ((1 : ℕ) : ZMod 136063891) := by
      reduce_mod_char
    simpa only [Nat.cast_one] using h
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · change IsUnit (((2 : ℕ) : ZMod 136063891) ^ ((136063891 - 1) / 1511821) - 1)
      rw [show (136063891 - 1 : ℕ) / 1511821 = 90 by decide +kernel]
      exact unit_of_coprime_residue
        (show ((2 : ℕ) : ZMod 136063891) ^ 90 = ((29159069 : ℕ) : ZMod 136063891)
          from by reduce_mod_char)
        (by decide) (by decide +kernel)

theorem arithmetic_prime_418565479 : Nat.Prime 418565479 := by
  apply prime_from_partial_factor_list ((3 : ℕ) : ZMod 418565479) [(3671627, 1)]
  · decide
  · decide +kernel
  · decide +kernel
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact arithmetic_prime_3671627
  · rw [show (418565479 - 1 : ℕ) = 418565478 by decide +kernel]
    have h : ((3 : ℕ) : ZMod 418565479) ^ 418565478 = ((1 : ℕ) : ZMod 418565479) := by
      reduce_mod_char
    simpa only [Nat.cast_one] using h
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · change IsUnit (((3 : ℕ) : ZMod 418565479) ^ ((418565479 - 1) / 3671627) - 1)
      rw [show (418565479 - 1 : ℕ) / 3671627 = 114 by decide +kernel]
      exact unit_of_coprime_residue
        (show ((3 : ℕ) : ZMod 418565479) ^ 114 = ((337297429 : ℕ) : ZMod 418565479)
          from by reduce_mod_char)
        (by decide) (by decide +kernel)

theorem arithmetic_prime_618152663 : Nat.Prime 618152663 := by
  apply prime_from_partial_factor_list ((5 : ℕ) : ZMod 618152663) [(47339, 1)]
  · decide
  · decide +kernel
  · decide +kernel
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact arithmetic_prime_47339
  · rw [show (618152663 - 1 : ℕ) = 618152662 by decide +kernel]
    have h : ((5 : ℕ) : ZMod 618152663) ^ 618152662 = ((1 : ℕ) : ZMod 618152663) := by
      reduce_mod_char
    simpa only [Nat.cast_one] using h
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · change IsUnit (((5 : ℕ) : ZMod 618152663) ^ ((618152663 - 1) / 47339) - 1)
      rw [show (618152663 - 1 : ℕ) / 47339 = 13058 by decide +kernel]
      exact unit_of_coprime_residue
        (show ((5 : ℕ) : ZMod 618152663) ^ 13058 = ((488833501 : ℕ) : ZMod 618152663)
          from by reduce_mod_char)
        (by decide) (by decide +kernel)

theorem arithmetic_prime_807367291 : Nat.Prime 807367291 := by
  apply prime_from_partial_factor_list ((2 : ℕ) : ZMod 807367291) [(26912243, 1)]
  · decide
  · decide +kernel
  · decide +kernel
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact arithmetic_prime_26912243
  · rw [show (807367291 - 1 : ℕ) = 807367290 by decide +kernel]
    have h : ((2 : ℕ) : ZMod 807367291) ^ 807367290 = ((1 : ℕ) : ZMod 807367291) := by
      reduce_mod_char
    simpa only [Nat.cast_one] using h
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · change IsUnit (((2 : ℕ) : ZMod 807367291) ^ ((807367291 - 1) / 26912243) - 1)
      rw [show (807367291 - 1 : ℕ) / 26912243 = 30 by decide +kernel]
      exact unit_of_coprime_residue
        (show ((2 : ℕ) : ZMod 807367291) ^ 30 = ((266374533 : ℕ) : ZMod 807367291)
          from by reduce_mod_char)
        (by decide) (by decide +kernel)

theorem arithmetic_prime_872881307 : Nat.Prime 872881307 := by
  apply prime_from_partial_factor_list ((2 : ℕ) : ZMod 872881307) [(39676423, 1)]
  · decide
  · decide +kernel
  · decide +kernel
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact arithmetic_prime_39676423
  · rw [show (872881307 - 1 : ℕ) = 872881306 by decide +kernel]
    have h : ((2 : ℕ) : ZMod 872881307) ^ 872881306 = ((1 : ℕ) : ZMod 872881307) := by
      reduce_mod_char
    simpa only [Nat.cast_one] using h
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · change IsUnit (((2 : ℕ) : ZMod 872881307) ^ ((872881307 - 1) / 39676423) - 1)
      rw [show (872881307 - 1 : ℕ) / 39676423 = 22 by decide +kernel]
      exact unit_of_coprime_residue
        (show ((2 : ℕ) : ZMod 872881307) ^ 22 = ((4194304 : ℕ) : ZMod 872881307)
          from by reduce_mod_char)
        (by decide) (by decide +kernel)

theorem arithmetic_prime_30607735073 : Nat.Prime 30607735073 := by
  apply prime_from_partial_factor_list ((3 : ℕ) : ZMod 30607735073) [(162641, 1), (5881, 1)]
  · decide
  · decide +kernel
  · decide +kernel
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact arithmetic_prime_162641
    · exact arithmetic_prime_5881
  · rw [show (30607735073 - 1 : ℕ) = 30607735072 by decide +kernel]
    have h : ((3 : ℕ) : ZMod 30607735073) ^ 30607735072 = ((1 : ℕ) : ZMod 30607735073) := by
      reduce_mod_char
    simpa only [Nat.cast_one] using h
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · change IsUnit (((3 : ℕ) : ZMod 30607735073) ^ ((30607735073 - 1) / 162641) - 1)
      rw [show (30607735073 - 1 : ℕ) / 162641 = 188192 by decide +kernel]
      exact unit_of_coprime_residue
        (show ((3 : ℕ) : ZMod 30607735073) ^ 188192 = ((29814257651 : ℕ) : ZMod 30607735073)
          from by reduce_mod_char)
        (by decide) (by decide +kernel)
    · change IsUnit (((3 : ℕ) : ZMod 30607735073) ^ ((30607735073 - 1) / 5881) - 1)
      rw [show (30607735073 - 1 : ℕ) / 5881 = 5204512 by decide +kernel]
      exact unit_of_coprime_residue
        (show ((3 : ℕ) : ZMod 30607735073) ^ 5204512 = ((11865445759 : ℕ) : ZMod 30607735073)
          from by reduce_mod_char)
        (by decide) (by decide +kernel)

theorem arithmetic_prime_484334785309 : Nat.Prime 484334785309 := by
  apply prime_from_partial_factor_list ((2 : ℕ) : ZMod 484334785309) [(315739, 1), (11621, 1)]
  · decide
  · decide +kernel
  · decide +kernel
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact arithmetic_prime_315739
    · exact arithmetic_prime_11621
  · rw [show (484334785309 - 1 : ℕ) = 484334785308 by decide +kernel]
    have h : ((2 : ℕ) : ZMod 484334785309) ^ 484334785308 = ((1 : ℕ) : ZMod 484334785309) := by
      reduce_mod_char
    simpa only [Nat.cast_one] using h
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · change IsUnit (((2 : ℕ) : ZMod 484334785309) ^ ((484334785309 - 1) / 315739) - 1)
      rw [show (484334785309 - 1 : ℕ) / 315739 = 1533972 by decide +kernel]
      exact unit_of_coprime_residue
        (show ((2 : ℕ) : ZMod 484334785309) ^ 1533972 = ((452732134342 : ℕ) : ZMod 484334785309)
          from by reduce_mod_char)
        (by decide) (by decide +kernel)
    · change IsUnit (((2 : ℕ) : ZMod 484334785309) ^ ((484334785309 - 1) / 11621) - 1)
      rw [show (484334785309 - 1 : ℕ) / 11621 = 41677548 by decide +kernel]
      exact unit_of_coprime_residue
        (show ((2 : ℕ) : ZMod 484334785309) ^ 41677548 = ((11011412872 : ℕ) : ZMod 484334785309)
          from by reduce_mod_char)
        (by decide) (by decide +kernel)

theorem arithmetic_prime_2232144200777 : Nat.Prime 2232144200777 := by
  apply prime_from_partial_factor_list ((3 : ℕ) : ZMod 2232144200777) [(15372047, 1)]
  · decide
  · decide +kernel
  · decide +kernel
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact arithmetic_prime_15372047
  · rw [show (2232144200777 - 1 : ℕ) = 2232144200776 by decide +kernel]
    have h : ((3 : ℕ) : ZMod 2232144200777) ^ 2232144200776 = ((1 : ℕ) : ZMod 2232144200777) := by
      reduce_mod_char
    simpa only [Nat.cast_one] using h
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · change IsUnit (((3 : ℕ) : ZMod 2232144200777) ^ ((2232144200777 - 1) / 15372047) - 1)
      rw [show (2232144200777 - 1 : ℕ) / 15372047 = 145208 by decide +kernel]
      exact unit_of_coprime_residue
        (show ((3 : ℕ) : ZMod 2232144200777) ^ 145208 = ((1427958596564 : ℕ) : ZMod 2232144200777)
          from by reduce_mod_char)
        (by decide) (by decide +kernel)

theorem arithmetic_prime_16493478565507 : Nat.Prime 16493478565507 := by
  apply prime_from_partial_factor_list ((3 : ℕ) : ZMod 16493478565507) [(16449427, 1)]
  · decide
  · decide +kernel
  · decide +kernel
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact arithmetic_prime_16449427
  · rw [show (16493478565507 - 1 : ℕ) = 16493478565506 by decide +kernel]
    have h : ((3 : ℕ) : ZMod 16493478565507) ^ 16493478565506 = ((1 : ℕ) : ZMod 16493478565507) := by
      reduce_mod_char
    simpa only [Nat.cast_one] using h
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · change IsUnit (((3 : ℕ) : ZMod 16493478565507) ^ ((16493478565507 - 1) / 16449427) - 1)
      rw [show (16493478565507 - 1 : ℕ) / 16449427 = 1002678 by decide +kernel]
      exact unit_of_coprime_residue
        (show ((3 : ℕ) : ZMod 16493478565507) ^ 1002678 = ((1228915438352 : ℕ) : ZMod 16493478565507)
          from by reduce_mod_char)
        (by decide) (by decide +kernel)

theorem arithmetic_prime_56319889125931 : Nat.Prime 56319889125931 := by
  apply prime_from_partial_factor_list ((7 : ℕ) : ZMod 56319889125931) [(618152663, 1)]
  · decide
  · decide +kernel
  · decide +kernel
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact arithmetic_prime_618152663
  · rw [show (56319889125931 - 1 : ℕ) = 56319889125930 by decide +kernel]
    have h : ((7 : ℕ) : ZMod 56319889125931) ^ 56319889125930 = ((1 : ℕ) : ZMod 56319889125931) := by
      reduce_mod_char
    simpa only [Nat.cast_one] using h
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · change IsUnit (((7 : ℕ) : ZMod 56319889125931) ^ ((56319889125931 - 1) / 618152663) - 1)
      rw [show (56319889125931 - 1 : ℕ) / 618152663 = 91110 by decide +kernel]
      exact unit_of_coprime_residue
        (show ((7 : ℕ) : ZMod 56319889125931) ^ 91110 = ((47831485215053 : ℕ) : ZMod 56319889125931)
          from by reduce_mod_char)
        (by decide) (by decide +kernel)

theorem arithmetic_prime_351589345810753 : Nat.Prime 351589345810753 := by
  apply prime_from_partial_factor_list ((11 : ℕ) : ZMod 351589345810753) [(36674501, 1)]
  · decide
  · decide +kernel
  · decide +kernel
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact arithmetic_prime_36674501
  · rw [show (351589345810753 - 1 : ℕ) = 351589345810752 by decide +kernel]
    have h : ((11 : ℕ) : ZMod 351589345810753) ^ 351589345810752 = ((1 : ℕ) : ZMod 351589345810753) := by
      reduce_mod_char
    simpa only [Nat.cast_one] using h
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · change IsUnit (((11 : ℕ) : ZMod 351589345810753) ^ ((351589345810753 - 1) / 36674501) - 1)
      rw [show (351589345810753 - 1 : ℕ) / 36674501 = 9586752 by decide +kernel]
      exact unit_of_coprime_residue
        (show ((11 : ℕ) : ZMod 351589345810753) ^ 9586752 = ((342132685053270 : ℕ) : ZMod 351589345810753)
          from by reduce_mod_char)
        (by decide) (by decide +kernel)

theorem arithmetic_prime_1276033068038437 : Nat.Prime 1276033068038437 := by
  apply prime_from_partial_factor_list ((2 : ℕ) : ZMod 1276033068038437) [(38833, 1), (1493, 1)]
  · decide
  · decide +kernel
  · decide +kernel
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact arithmetic_prime_38833
    · exact arithmetic_prime_1493
  · rw [show (1276033068038437 - 1 : ℕ) = 1276033068038436 by decide +kernel]
    have h : ((2 : ℕ) : ZMod 1276033068038437) ^ 1276033068038436 = ((1 : ℕ) : ZMod 1276033068038437) := by
      reduce_mod_char
    simpa only [Nat.cast_one] using h
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · change IsUnit (((2 : ℕ) : ZMod 1276033068038437) ^ ((1276033068038437 - 1) / 38833) - 1)
      rw [show (1276033068038437 - 1 : ℕ) / 38833 = 32859502692 by decide +kernel]
      exact unit_of_coprime_residue
        (show ((2 : ℕ) : ZMod 1276033068038437) ^ 32859502692 = ((262450866585180 : ℕ) : ZMod 1276033068038437)
          from by reduce_mod_char)
        (by decide) (by decide +kernel)
    · change IsUnit (((2 : ℕ) : ZMod 1276033068038437) ^ ((1276033068038437 - 1) / 1493) - 1)
      rw [show (1276033068038437 - 1 : ℕ) / 1493 = 854677205652 by decide +kernel]
      exact unit_of_coprime_residue
        (show ((2 : ℕ) : ZMod 1276033068038437) ^ 854677205652 = ((464762692226533 : ℕ) : ZMod 1276033068038437)
          from by reduce_mod_char)
        (by decide) (by decide +kernel)

theorem arithmetic_prime_2355804395742977 : Nat.Prime 2355804395742977 := by
  apply prime_from_partial_factor_list ((3 : ℕ) : ZMod 2355804395742977) [(484334785309, 1)]
  · decide
  · decide +kernel
  · decide +kernel
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact arithmetic_prime_484334785309
  · rw [show (2355804395742977 - 1 : ℕ) = 2355804395742976 by decide +kernel]
    have h : ((3 : ℕ) : ZMod 2355804395742977) ^ 2355804395742976 = ((1 : ℕ) : ZMod 2355804395742977) := by
      reduce_mod_char
    simpa only [Nat.cast_one] using h
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · change IsUnit (((3 : ℕ) : ZMod 2355804395742977) ^ ((2355804395742977 - 1) / 484334785309) - 1)
      rw [show (2355804395742977 - 1 : ℕ) / 484334785309 = 4864 by decide +kernel]
      exact unit_of_coprime_residue
        (show ((3 : ℕ) : ZMod 2355804395742977) ^ 4864 = ((2203716903695776 : ℕ) : ZMod 2355804395742977)
          from by reduce_mod_char)
        (by decide) (by decide +kernel)

theorem arithmetic_prime_6555576717752791 : Nat.Prime 6555576717752791 := by
  apply prime_from_partial_factor_list ((6 : ℕ) : ZMod 6555576717752791) [(418565479, 1)]
  · decide
  · decide +kernel
  · decide +kernel
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact arithmetic_prime_418565479
  · rw [show (6555576717752791 - 1 : ℕ) = 6555576717752790 by decide +kernel]
    have h : ((6 : ℕ) : ZMod 6555576717752791) ^ 6555576717752790 = ((1 : ℕ) : ZMod 6555576717752791) := by
      reduce_mod_char
    simpa only [Nat.cast_one] using h
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · change IsUnit (((6 : ℕ) : ZMod 6555576717752791) ^ ((6555576717752791 - 1) / 418565479) - 1)
      rw [show (6555576717752791 - 1 : ℕ) / 418565479 = 15662010 by decide +kernel]
      exact unit_of_coprime_residue
        (show ((6 : ℕ) : ZMod 6555576717752791) ^ 15662010 = ((6251129374931104 : ℕ) : ZMod 6555576717752791)
          from by reduce_mod_char)
        (by decide) (by decide +kernel)

theorem arithmetic_prime_11424863936333326477 : Nat.Prime 11424863936333326477 := by
  apply prime_from_partial_factor_list ((2 : ℕ) : ZMod 11424863936333326477) [(30607735073, 1)]
  · decide
  · decide +kernel
  · decide +kernel
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact arithmetic_prime_30607735073
  · rw [show (11424863936333326477 - 1 : ℕ) = 11424863936333326476 by decide +kernel]
    have h : ((2 : ℕ) : ZMod 11424863936333326477) ^ 11424863936333326476 = ((1 : ℕ) : ZMod 11424863936333326477) := by
      reduce_mod_char
    simpa only [Nat.cast_one] using h
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · change IsUnit (((2 : ℕ) : ZMod 11424863936333326477) ^ ((11424863936333326477 - 1) / 30607735073) - 1)
      rw [show (11424863936333326477 - 1 : ℕ) / 30607735073 = 373267212 by decide +kernel]
      exact unit_of_coprime_residue
        (show ((2 : ℕ) : ZMod 11424863936333326477) ^ 373267212 = ((254535893344997534 : ℕ) : ZMod 11424863936333326477)
          from by reduce_mod_char)
        (by decide) (by decide +kernel)

theorem arithmetic_prime_12005179200706210793 : Nat.Prime 12005179200706210793 := by
  apply prime_from_partial_factor_list ((3 : ℕ) : ZMod 12005179200706210793) [(2355804395742977, 1)]
  · decide
  · decide +kernel
  · decide +kernel
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact arithmetic_prime_2355804395742977
  · rw [show (12005179200706210793 - 1 : ℕ) = 12005179200706210792 by decide +kernel]
    have h : ((3 : ℕ) : ZMod 12005179200706210793) ^ 12005179200706210792 = ((1 : ℕ) : ZMod 12005179200706210793) := by
      reduce_mod_char
    simpa only [Nat.cast_one] using h
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · change IsUnit (((3 : ℕ) : ZMod 12005179200706210793) ^ ((12005179200706210793 - 1) / 2355804395742977) - 1)
      rw [show (12005179200706210793 - 1 : ℕ) / 2355804395742977 = 5096 by decide +kernel]
      exact unit_of_coprime_residue
        (show ((3 : ℕ) : ZMod 12005179200706210793) ^ 5096 = ((3983949483827556612 : ℕ) : ZMod 12005179200706210793)
          from by reduce_mod_char)
        (by decide) (by decide +kernel)

theorem arithmetic_prime_311925526238386490207 : Nat.Prime 311925526238386490207 := by
  apply prime_from_partial_factor_list ((5 : ℕ) : ZMod 311925526238386490207) [(28672307, 1), (8821, 1)]
  · decide
  · decide +kernel
  · decide +kernel
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact arithmetic_prime_28672307
    · exact arithmetic_prime_8821
  · rw [show (311925526238386490207 - 1 : ℕ) = 311925526238386490206 by decide +kernel]
    have h : ((5 : ℕ) : ZMod 311925526238386490207) ^ 311925526238386490206 = ((1 : ℕ) : ZMod 311925526238386490207) := by
      reduce_mod_char
    simpa only [Nat.cast_one] using h
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · change IsUnit (((5 : ℕ) : ZMod 311925526238386490207) ^ ((311925526238386490207 - 1) / 28672307) - 1)
      rw [show (311925526238386490207 - 1 : ℕ) / 28672307 = 10878982505258 by decide +kernel]
      exact unit_of_coprime_residue
        (show ((5 : ℕ) : ZMod 311925526238386490207) ^ 10878982505258 = ((165985958446426105659 : ℕ) : ZMod 311925526238386490207)
          from by reduce_mod_char)
        (by decide) (by decide +kernel)
    · change IsUnit (((5 : ℕ) : ZMod 311925526238386490207) ^ ((311925526238386490207 - 1) / 8821) - 1)
      rw [show (311925526238386490207 - 1 : ℕ) / 8821 = 35361696660059686 by decide +kernel]
      exact unit_of_coprime_residue
        (show ((5 : ℕ) : ZMod 311925526238386490207) ^ 35361696660059686 = ((119263486933016400879 : ℕ) : ZMod 311925526238386490207)
          from by reduce_mod_char)
        (by decide) (by decide +kernel)

theorem arithmetic_prime_342745918089999794311 : Nat.Prime 342745918089999794311 := by
  apply prime_from_partial_factor_list ((6 : ℕ) : ZMod 342745918089999794311) [(11424863936333326477, 1)]
  · decide
  · decide +kernel
  · decide +kernel
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact arithmetic_prime_11424863936333326477
  · rw [show (342745918089999794311 - 1 : ℕ) = 342745918089999794310 by decide +kernel]
    have h : ((6 : ℕ) : ZMod 342745918089999794311) ^ 342745918089999794310 = ((1 : ℕ) : ZMod 342745918089999794311) := by
      reduce_mod_char
    simpa only [Nat.cast_one] using h
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · change IsUnit (((6 : ℕ) : ZMod 342745918089999794311) ^ ((342745918089999794311 - 1) / 11424863936333326477) - 1)
      rw [show (342745918089999794311 - 1 : ℕ) / 11424863936333326477 = 30 by decide +kernel]
      exact unit_of_coprime_residue
        (show ((6 : ℕ) : ZMod 342745918089999794311) ^ 30 = ((2802552683490569181 : ℕ) : ZMod 342745918089999794311)
          from by reduce_mod_char)
        (by decide) (by decide +kernel)

theorem arithmetic_prime_32272724280919687814387 : Nat.Prime 32272724280919687814387 := by
  apply prime_from_partial_factor_list ((2 : ℕ) : ZMod 32272724280919687814387) [(351589345810753, 1)]
  · decide
  · decide +kernel
  · decide +kernel
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact arithmetic_prime_351589345810753
  · rw [show (32272724280919687814387 - 1 : ℕ) = 32272724280919687814386 by decide +kernel]
    have h : ((2 : ℕ) : ZMod 32272724280919687814387) ^ 32272724280919687814386 = ((1 : ℕ) : ZMod 32272724280919687814387) := by
      reduce_mod_char
    simpa only [Nat.cast_one] using h
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · change IsUnit (((2 : ℕ) : ZMod 32272724280919687814387) ^ ((32272724280919687814387 - 1) / 351589345810753) - 1)
      rw [show (32272724280919687814387 - 1 : ℕ) / 351589345810753 = 91790962 by decide +kernel]
      exact unit_of_coprime_residue
        (show ((2 : ℕ) : ZMod 32272724280919687814387) ^ 91790962 = ((22488021670148746791030 : ℕ) : ZMod 32272724280919687814387)
          from by reduce_mod_char)
        (by decide) (by decide +kernel)

theorem arithmetic_prime_2220041882273434361683633 : Nat.Prime 2220041882273434361683633 := by
  apply prime_from_partial_factor_list ((5 : ℕ) : ZMod 2220041882273434361683633) [(807367291, 1), (103216411, 1)]
  · decide
  · decide +kernel
  · decide +kernel
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact arithmetic_prime_807367291
    · exact arithmetic_prime_103216411
  · rw [show (2220041882273434361683633 - 1 : ℕ) = 2220041882273434361683632 by decide +kernel]
    have h : ((5 : ℕ) : ZMod 2220041882273434361683633) ^ 2220041882273434361683632 = ((1 : ℕ) : ZMod 2220041882273434361683633) := by
      reduce_mod_char
    simpa only [Nat.cast_one] using h
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · change IsUnit (((5 : ℕ) : ZMod 2220041882273434361683633) ^ ((2220041882273434361683633 - 1) / 807367291) - 1)
      rw [show (2220041882273434361683633 - 1 : ℕ) / 807367291 = 2749729778529552 by decide +kernel]
      exact unit_of_coprime_residue
        (show ((5 : ℕ) : ZMod 2220041882273434361683633) ^ 2749729778529552 = ((693463270257477329676028 : ℕ) : ZMod 2220041882273434361683633)
          from by reduce_mod_char)
        (by decide) (by decide +kernel)
    · change IsUnit (((5 : ℕ) : ZMod 2220041882273434361683633) ^ ((2220041882273434361683633 - 1) / 103216411) - 1)
      rw [show (2220041882273434361683633 - 1 : ℕ) / 103216411 = 21508613414909712 by decide +kernel]
      exact unit_of_coprime_residue
        (show ((5 : ℕ) : ZMod 2220041882273434361683633) ^ 21508613414909712 = ((2008876400096893790911851 : ℕ) : ZMod 2220041882273434361683633)
          from by reduce_mod_char)
        (by decide) (by decide +kernel)

theorem arithmetic_prime_165660338134342848213333337 : Nat.Prime 165660338134342848213333337 := by
  apply prime_from_partial_factor_list ((5 : ℕ) : ZMod 165660338134342848213333337) [(6555576717752791, 1)]
  · decide
  · decide +kernel
  · decide +kernel
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact arithmetic_prime_6555576717752791
  · rw [show (165660338134342848213333337 - 1 : ℕ) = 165660338134342848213333336 by decide +kernel]
    have h : ((5 : ℕ) : ZMod 165660338134342848213333337) ^ 165660338134342848213333336 = ((1 : ℕ) : ZMod 165660338134342848213333337) := by
      reduce_mod_char
    simpa only [Nat.cast_one] using h
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · change IsUnit (((5 : ℕ) : ZMod 165660338134342848213333337) ^ ((165660338134342848213333337 - 1) / 6555576717752791) - 1)
      rw [show (165660338134342848213333337 - 1 : ℕ) / 6555576717752791 = 25270139496 by decide +kernel]
      exact unit_of_coprime_residue
        (show ((5 : ℕ) : ZMod 165660338134342848213333337) ^ 25270139496 = ((66631547136461225379374176 : ℕ) : ZMod 165660338134342848213333337)
          from by reduce_mod_char)
        (by decide) (by decide +kernel)

theorem arithmetic_prime_11459847194973730344001368862147 : Nat.Prime 11459847194973730344001368862147 := by
  apply prime_from_partial_factor_list ((3 : ℕ) : ZMod 11459847194973730344001368862147) [(56319889125931, 1), (2232144200777, 1)]
  · decide
  · decide +kernel
  · decide +kernel
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact arithmetic_prime_56319889125931
    · exact arithmetic_prime_2232144200777
  · rw [show (11459847194973730344001368862147 - 1 : ℕ) = 11459847194973730344001368862146 by decide +kernel]
    have h : ((3 : ℕ) : ZMod 11459847194973730344001368862147) ^ 11459847194973730344001368862146 = ((1 : ℕ) : ZMod 11459847194973730344001368862147) := by
      reduce_mod_char
    simpa only [Nat.cast_one] using h
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · change IsUnit (((3 : ℕ) : ZMod 11459847194973730344001368862147) ^ ((11459847194973730344001368862147 - 1) / 56319889125931) - 1)
      rw [show (11459847194973730344001368862147 - 1 : ℕ) / 56319889125931 = 203477801054429766 by decide +kernel]
      exact unit_of_coprime_residue
        (show ((3 : ℕ) : ZMod 11459847194973730344001368862147) ^ 203477801054429766 = ((6093891814438633496480164192373 : ℕ) : ZMod 11459847194973730344001368862147)
          from by reduce_mod_char)
        (by decide) (by decide +kernel)
    · change IsUnit (((3 : ℕ) : ZMod 11459847194973730344001368862147) ^ ((11459847194973730344001368862147 - 1) / 2232144200777) - 1)
      rw [show (11459847194973730344001368862147 - 1 : ℕ) / 2232144200777 = 5134008452941618098 by decide +kernel]
      exact unit_of_coprime_residue
        (show ((3 : ℕ) : ZMod 11459847194973730344001368862147) ^ 5134008452941618098 = ((2396088644398779790151886214259 : ℕ) : ZMod 11459847194973730344001368862147)
          from by reduce_mod_char)
        (by decide) (by decide +kernel)

theorem arithmetic_prime_167682147711592821398735713993001367086093 : Nat.Prime 167682147711592821398735713993001367086093 := by
  apply prime_from_partial_factor_list ((2 : ℕ) : ZMod 167682147711592821398735713993001367086093) [(12005179200706210793, 1), (872881307, 1)]
  · decide
  · decide +kernel
  · decide +kernel
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact arithmetic_prime_12005179200706210793
    · exact arithmetic_prime_872881307
  · rw [show (167682147711592821398735713993001367086093 - 1 : ℕ) = 167682147711592821398735713993001367086092 by decide +kernel]
    have h : ((2 : ℕ) : ZMod 167682147711592821398735713993001367086093) ^ 167682147711592821398735713993001367086092 = ((1 : ℕ) : ZMod 167682147711592821398735713993001367086093) := by
      reduce_mod_char
    simpa only [Nat.cast_one] using h
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · change IsUnit (((2 : ℕ) : ZMod 167682147711592821398735713993001367086093) ^ ((167682147711592821398735713993001367086093 - 1) / 12005179200706210793) - 1)
      rw [show (167682147711592821398735713993001367086093 - 1 : ℕ) / 12005179200706210793 = 13967483942407859558444 by decide +kernel]
      exact unit_of_coprime_residue
        (show ((2 : ℕ) : ZMod 167682147711592821398735713993001367086093) ^ 13967483942407859558444 = ((46248845322711598651260750211249172218617 : ℕ) : ZMod 167682147711592821398735713993001367086093)
          from by reduce_mod_char)
        (by decide) (by decide +kernel)
    · change IsUnit (((2 : ℕ) : ZMod 167682147711592821398735713993001367086093) ^ ((167682147711592821398735713993001367086093 - 1) / 872881307) - 1)
      rw [show (167682147711592821398735713993001367086093 - 1 : ℕ) / 872881307 = 192101888729750082044929980374756 by decide +kernel]
      exact unit_of_coprime_residue
        (show ((2 : ℕ) : ZMod 167682147711592821398735713993001367086093) ^ 192101888729750082044929980374756 = ((62693963928790598713860811700614939959336 : ℕ) : ZMod 167682147711592821398735713993001367086093)
          from by reduce_mod_char)
        (by decide) (by decide +kernel)

theorem arithmetic_prime_304971297664201988898688683700564748747693245597 : Nat.Prime 304971297664201988898688683700564748747693245597 := by
  apply prime_from_partial_factor_list ((2 : ℕ) : ZMod 304971297664201988898688683700564748747693245597) [(32272724280919687814387, 1), (136063891, 1)]
  · decide
  · decide +kernel
  · decide +kernel
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact arithmetic_prime_32272724280919687814387
    · exact arithmetic_prime_136063891
  · rw [show (304971297664201988898688683700564748747693245597 - 1 : ℕ) = 304971297664201988898688683700564748747693245596 by decide +kernel]
    have h : ((2 : ℕ) : ZMod 304971297664201988898688683700564748747693245597) ^ 304971297664201988898688683700564748747693245596 = ((1 : ℕ) : ZMod 304971297664201988898688683700564748747693245597) := by
      reduce_mod_char
    simpa only [Nat.cast_one] using h
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · change IsUnit (((2 : ℕ) : ZMod 304971297664201988898688683700564748747693245597) ^ ((304971297664201988898688683700564748747693245597 - 1) / 32272724280919687814387) - 1)
      rw [show (304971297664201988898688683700564748747693245597 - 1 : ℕ) / 32272724280919687814387 = 9449815733235369385451508 by decide +kernel]
      exact unit_of_coprime_residue
        (show ((2 : ℕ) : ZMod 304971297664201988898688683700564748747693245597) ^ 9449815733235369385451508 = ((246425443088655408196107122452779238981149821336 : ℕ) : ZMod 304971297664201988898688683700564748747693245597)
          from by reduce_mod_char)
        (by decide) (by decide +kernel)
    · change IsUnit (((2 : ℕ) : ZMod 304971297664201988898688683700564748747693245597) ^ ((304971297664201988898688683700564748747693245597 - 1) / 136063891) - 1)
      rw [show (304971297664201988898688683700564748747693245597 - 1 : ℕ) / 136063891 = 2241383040149880682882196009671403184756 by decide +kernel]
      exact unit_of_coprime_residue
        (show ((2 : ℕ) : ZMod 304971297664201988898688683700564748747693245597) ^ 2241383040149880682882196009671403184756 = ((259670454177835542474248603361787284335079119050 : ℕ) : ZMod 304971297664201988898688683700564748747693245597)
          from by reduce_mod_char)
        (by decide) (by decide +kernel)

theorem arithmetic_prime_690075192242979172401950662719273770411957106853 : Nat.Prime 690075192242979172401950662719273770411957106853 := by
  apply prime_from_partial_factor_list ((6 : ℕ) : ZMod 690075192242979172401950662719273770411957106853) [(11459847194973730344001368862147, 1)]
  · decide
  · decide +kernel
  · decide +kernel
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact arithmetic_prime_11459847194973730344001368862147
  · rw [show (690075192242979172401950662719273770411957106853 - 1 : ℕ) = 690075192242979172401950662719273770411957106852 by decide +kernel]
    have h : ((6 : ℕ) : ZMod 690075192242979172401950662719273770411957106853) ^ 690075192242979172401950662719273770411957106852 = ((1 : ℕ) : ZMod 690075192242979172401950662719273770411957106853) := by
      reduce_mod_char
    simpa only [Nat.cast_one] using h
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · change IsUnit (((6 : ℕ) : ZMod 690075192242979172401950662719273770411957106853) ^ ((690075192242979172401950662719273770411957106853 - 1) / 11459847194973730344001368862147) - 1)
      rw [show (690075192242979172401950662719273770411957106853 - 1 : ℕ) / 11459847194973730344001368862147 = 60216788278437516 by decide +kernel]
      exact unit_of_coprime_residue
        (show ((6 : ℕ) : ZMod 690075192242979172401950662719273770411957106853) ^ 60216788278437516 = ((66656448359147840933256343023419756302689643614 : ℕ) : ZMod 690075192242979172401950662719273770411957106853)
          from by reduce_mod_char)
        (by decide) (by decide +kernel)

end OMA.Erdos1052BLSAuxiliaryPrimes2998
