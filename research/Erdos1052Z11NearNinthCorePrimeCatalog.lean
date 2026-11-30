import Erdos1052Z11NearNinthCorePrimeCatalogPart1
import Erdos1052Z11NearNinthCorePrimeCatalogPart2
import Erdos1052Z11NearNinthCorePrimeCatalogPart3
import Erdos1052Z11NearNinthCorePrimeCatalogPart4
import Erdos1052Z11NearNinthCorePrimeCatalogPart5
import Erdos1052Z11NearNinthCorePrimeCatalogPart6
import Erdos1052Z11NearNinthCorePrimeCatalogPart7
import Erdos1052Z11NearNinthCorePrimeCatalogPart8
import Erdos1052Z11NearNinthCorePrimeCatalogPart9
import Erdos1052Z11NearNinthCorePrimeCatalogPart10
import Erdos1052Z11NearNinthCorePrimeCatalogPart11
import Erdos1052Z11NearNinthCorePrimeCatalogPart12
import Erdos1052Z11NearNinthCorePrimeCatalogPart13
import Erdos1052Z11NearNinthCorePrimeCatalogPart14
import Erdos1052Z11NearNinthCorePrimeCatalogPart15
import Erdos1052Z11NearNinthCorePrimeCatalogPart16
import Erdos1052Z11NearNinthCorePrimeCatalogPart17
import Erdos1052Z11NearNinthCorePrimeCatalogPart18
import Erdos1052Z11NearNinthCorePrimeCatalogPart19
import Erdos1052Z11NearNinthCorePrimeCatalogPart20
import Erdos1052Z11NearNinthCorePrimeCatalogPart21
import Erdos1052Z11NearNinthCorePrimeCatalogPart22
import Erdos1052Z11NearNinthCorePrimeCatalogPart23
import Erdos1052Z11NearNinthCoreOrderChecks
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearNinthCorePrimeCatalog

open scoped BigOperators
open OMA.Erdos1052Z11NearPrimeShapeCatalogGenerator
  (nearPrimeShapeCandidatesWithBits near_prime_shape_candidate_mem_with_bits)
open OMA.Erdos1052Z11NearNineCatalogData (nearNinePrimeTree nearNinePrimeList)
open OMA.Erdos1052Z11NearMinimumSupport (availableFactors)
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open OMA.Erdos1052Z11NearExactTenSeedCore (CoreTree)
open private ninthCoreMultiplierTree core_product_covered from Erdos1052Z11NearNinthCoreOrderChecks

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def coreChunks : List (List ℕ) :=
  [ ninthCoreMultipliers.take 1,
    (ninthCoreMultipliers.drop 1).take 1,
    (ninthCoreMultipliers.drop 2).take 1,
    (ninthCoreMultipliers.drop 3).take 1,
    (ninthCoreMultipliers.drop 4).take 1,
    (ninthCoreMultipliers.drop 5).take 1,
    (ninthCoreMultipliers.drop 6).take 1,
    (ninthCoreMultipliers.drop 7).take 1,
    (ninthCoreMultipliers.drop 8).take 1,
    (ninthCoreMultipliers.drop 9).take 1,
    (ninthCoreMultipliers.drop 10).take 1,
    (ninthCoreMultipliers.drop 11).take 1,
    (ninthCoreMultipliers.drop 12).take 1,
    (ninthCoreMultipliers.drop 13).take 1,
    (ninthCoreMultipliers.drop 14).take 1,
    (ninthCoreMultipliers.drop 15).take 1,
    (ninthCoreMultipliers.drop 16).take 1,
    (ninthCoreMultipliers.drop 17).take 1,
    (ninthCoreMultipliers.drop 18).take 1,
    (ninthCoreMultipliers.drop 19).take 1,
    (ninthCoreMultipliers.drop 20).take 1,
    (ninthCoreMultipliers.drop 21).take 1,
    (ninthCoreMultipliers.drop 22).take 1,
    (ninthCoreMultipliers.drop 23).take 1,
    (ninthCoreMultipliers.drop 24).take 1,
    (ninthCoreMultipliers.drop 25).take 1,
    (ninthCoreMultipliers.drop 26).take 2,
    (ninthCoreMultipliers.drop 28).take 1,
    (ninthCoreMultipliers.drop 29).take 1,
    (ninthCoreMultipliers.drop 30).take 1,
    (ninthCoreMultipliers.drop 31).take 2,
    (ninthCoreMultipliers.drop 33).take 2,
    (ninthCoreMultipliers.drop 35).take 1,
    (ninthCoreMultipliers.drop 36).take 1,
    (ninthCoreMultipliers.drop 37).take 1,
    (ninthCoreMultipliers.drop 38).take 1,
    (ninthCoreMultipliers.drop 39).take 2,
    (ninthCoreMultipliers.drop 41).take 1,
    (ninthCoreMultipliers.drop 42).take 1,
    (ninthCoreMultipliers.drop 43).take 1,
    (ninthCoreMultipliers.drop 44).take 1,
    (ninthCoreMultipliers.drop 45).take 1,
    (ninthCoreMultipliers.drop 46).take 1,
    (ninthCoreMultipliers.drop 47).take 1,
    (ninthCoreMultipliers.drop 48).take 2,
    (ninthCoreMultipliers.drop 50).take 1,
    (ninthCoreMultipliers.drop 51).take 2,
    (ninthCoreMultipliers.drop 53).take 2,
    (ninthCoreMultipliers.drop 55).take 2,
    (ninthCoreMultipliers.drop 57).take 2,
    (ninthCoreMultipliers.drop 59).take 2,
    (ninthCoreMultipliers.drop 61).take 2,
    (ninthCoreMultipliers.drop 63).take 2,
    (ninthCoreMultipliers.drop 65).take 2,
    (ninthCoreMultipliers.drop 67).take 2,
    (ninthCoreMultipliers.drop 69).take 1,
    (ninthCoreMultipliers.drop 70).take 2,
    (ninthCoreMultipliers.drop 72).take 2,
    (ninthCoreMultipliers.drop 74).take 2,
    (ninthCoreMultipliers.drop 76).take 3,
    (ninthCoreMultipliers.drop 79).take 4,
    (ninthCoreMultipliers.drop 83).take 3,
    (ninthCoreMultipliers.drop 86).take 3,
    (ninthCoreMultipliers.drop 89).take 5,
    (ninthCoreMultipliers.drop 94).take 4,
    (ninthCoreMultipliers.drop 98).take 4,
    (ninthCoreMultipliers.drop 102).take 3,
    (ninthCoreMultipliers.drop 105).take 5,
    (ninthCoreMultipliers.drop 110).take 4,
    (ninthCoreMultipliers.drop 114).take 6,
    (ninthCoreMultipliers.drop 120).take 4,
    (ninthCoreMultipliers.drop 124).take 5,
    (ninthCoreMultipliers.drop 129).take 6,
    (ninthCoreMultipliers.drop 135).take 5,
    (ninthCoreMultipliers.drop 140).take 5,
    (ninthCoreMultipliers.drop 145).take 6,
    (ninthCoreMultipliers.drop 151).take 6,
    (ninthCoreMultipliers.drop 157).take 7,
    (ninthCoreMultipliers.drop 164).take 7,
    (ninthCoreMultipliers.drop 171).take 7,
    (ninthCoreMultipliers.drop 178).take 9,
    (ninthCoreMultipliers.drop 187).take 11,
    (ninthCoreMultipliers.drop 198).take 9,
    (ninthCoreMultipliers.drop 207).take 12,
    (ninthCoreMultipliers.drop 219).take 14,
    (ninthCoreMultipliers.drop 233).take 17,
    (ninthCoreMultipliers.drop 250).take 20,
    (ninthCoreMultipliers.drop 270).take 1,
    (ninthCoreMultipliers.drop 271).take 20,
    (ninthCoreMultipliers.drop 291).take 7,
    (ninthCoreMultipliers.drop 298).take 20,
    (ninthCoreMultipliers.drop 318).take 20,
    (ninthCoreMultipliers.drop 338).take 3,
    (ninthCoreMultipliers.drop 341).take 20,
    (ninthCoreMultipliers.drop 361).take 20,
    (ninthCoreMultipliers.drop 381).take 20,
    (ninthCoreMultipliers.drop 401).take 20,
    (ninthCoreMultipliers.drop 421).take 3,
    (ninthCoreMultipliers.drop 424).take 20,
    ninthCoreMultipliers.drop 444 ]

private theorem near_ninth_core_rows_check :
    nearNinthCoreRowsCheck ninthCoreMultipliers = true := by
  apply near_ninth_core_check_of_chunks (chunks := coreChunks)
  · decide +kernel
  · simp only [coreChunks, List.all_cons,
      near_ninth_core_chunk_1_check, near_ninth_core_chunk_2_check,
      near_ninth_core_chunk_3_check, near_ninth_core_chunk_4_check,
      near_ninth_core_chunk_5_check, near_ninth_core_chunk_6_check,
      near_ninth_core_chunk_7_check, near_ninth_core_chunk_8_check,
      near_ninth_core_chunk_9_check, near_ninth_core_chunk_10_check,
      near_ninth_core_chunk_11_check, near_ninth_core_chunk_12_check,
      near_ninth_core_chunk_13_check, near_ninth_core_chunk_14_check,
      near_ninth_core_chunk_15_check, near_ninth_core_chunk_16_check,
      near_ninth_core_chunk_17_check, near_ninth_core_chunk_18_check,
      near_ninth_core_chunk_19_check, near_ninth_core_chunk_20_check,
      near_ninth_core_chunk_21_check, near_ninth_core_chunk_22_check,
      near_ninth_core_chunk_23_check, near_ninth_core_chunk_24_check,
      near_ninth_core_chunk_25_check, near_ninth_core_chunk_26_check,
      near_ninth_core_chunk_27_check, near_ninth_core_chunk_28_check,
      near_ninth_core_chunk_29_check, near_ninth_core_chunk_30_check,
      near_ninth_core_chunk_31_check, near_ninth_core_chunk_32_check,
      near_ninth_core_chunk_33_check, near_ninth_core_chunk_34_check,
      near_ninth_core_chunk_35_check, near_ninth_core_chunk_36_check,
      near_ninth_core_chunk_37_check, near_ninth_core_chunk_38_check,
      near_ninth_core_chunk_39_check, near_ninth_core_chunk_40_check,
      near_ninth_core_chunk_41_check, near_ninth_core_chunk_42_check,
      near_ninth_core_chunk_43_check, near_ninth_core_chunk_44_check,
      near_ninth_core_chunk_45_check, near_ninth_core_chunk_46_check,
      near_ninth_core_chunk_47_check, near_ninth_core_chunk_48_check,
      near_ninth_core_chunk_49_check, near_ninth_core_chunk_50_check,
      near_ninth_core_chunk_51_check, near_ninth_core_chunk_52_check,
      near_ninth_core_chunk_53_check, near_ninth_core_chunk_54_check,
      near_ninth_core_chunk_55_check, near_ninth_core_chunk_56_check,
      near_ninth_core_chunk_57_check, near_ninth_core_chunk_58_check,
      near_ninth_core_chunk_59_check, near_ninth_core_chunk_60_check,
      near_ninth_core_chunk_61_check, near_ninth_core_chunk_62_check,
      near_ninth_core_chunk_63_check, near_ninth_core_chunk_64_check,
      near_ninth_core_chunk_65_check, near_ninth_core_chunk_66_check,
      near_ninth_core_chunk_67_check, near_ninth_core_chunk_68_check,
      near_ninth_core_chunk_69_check, near_ninth_core_chunk_70_check,
      near_ninth_core_chunk_71_check, near_ninth_core_chunk_72_check,
      near_ninth_core_chunk_73_check, near_ninth_core_chunk_74_check,
      near_ninth_core_chunk_75_check, near_ninth_core_chunk_76_check,
      near_ninth_core_chunk_77_check, near_ninth_core_chunk_78_check,
      near_ninth_core_chunk_79_check, near_ninth_core_chunk_80_check,
      near_ninth_core_chunk_81_check, near_ninth_core_chunk_82_check,
      near_ninth_core_chunk_83_check, near_ninth_core_chunk_84_check,
      near_ninth_core_chunk_85_check, near_ninth_core_chunk_86_check,
      near_ninth_core_chunk_87_check, near_ninth_core_chunk_88_check,
      near_ninth_core_chunk_89_check, near_ninth_core_chunk_90_check,
      near_ninth_core_chunk_91_check, near_ninth_core_chunk_92_check,
      near_ninth_core_chunk_93_check, near_ninth_core_chunk_94_check,
      near_ninth_core_chunk_95_check, near_ninth_core_chunk_96_check,
      near_ninth_core_chunk_97_check, near_ninth_core_chunk_98_check,
      near_ninth_core_chunk_99_check, near_ninth_core_chunk_100_check,
      List.all_nil, Bool.and_self]

private theorem multipliers_agree : ninthCoreMultipliers = ninthCoreMultiplierTree.toList := by
  decide +kernel

/-- Every prime supported entirely by the near core in the ninth
exterior window belongs to the ninth-prime list. -/
theorem near_ninth_core_candidate_mem {b c z a j : ℕ} {F : Finset ℕ} (hb : b ∈ partners)
    (hc : c ∈ closePrimes) (hzPrime : z.Prime) (hzLo : 58922351164924629223 ≤ z)
    (hzHi : z < 5 * 10 ^ 37 + 15) (ha : 1 ≤ a) (hj : j ≤ 36)
    (hF : F ⊆ availableFactors b c) (hCard : F.card ≤ 4)
    (hShape : z + 1 = 2 ^ a * 11 ^ j * ∏ d ∈ F, d) : z ∈ nearNinePrimeList := by
  let M := ∏ d ∈ F, d
  have hTwo : 2 ≤ (2 : ℕ) ^ a := by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) ha
  have hProductFit : 2 * M ≤ 5 * 10 ^ 37 + 15 := calc
    _ ≤ 2 ^ a * 11 ^ j * M := Nat.mul_le_mul_right M
      (hTwo.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))))
    _ = z + 1 := hShape.symm
    _ ≤ _ := Nat.succ_le_of_lt hzHi
  have hM : M ∈ ninthCoreMultipliers := by
    rw [multipliers_agree]
    exact core_product_covered hb hc hF hCard hProductFit
  have hRow := List.all_eq_true.mp near_ninth_core_rows_check M hM
  have hz : z ∈ nearPrimeShapeCandidatesWithBits 126 (5 * 10 ^ 37 + 15) 36 M :=
    near_prime_shape_candidate_mem_with_bits hzPrime hzLo hzHi (by decide +kernel) ha hj hShape
  exact CoreTree.mem_of_contains (List.all_eq_true.mp hRow z hz)

#print axioms near_ninth_core_candidate_mem

end OMA.Erdos1052Z11NearNinthCorePrimeCatalog
