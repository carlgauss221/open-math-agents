import Erdos1052Z11NearNinthMixedPrimePart01
import Erdos1052Z11NearNinthMixedPrimePart02
import Erdos1052Z11NearNinthMixedPrimePart03
import Erdos1052Z11NearNinthMixedPrimePart04
import Erdos1052Z11NearNinthMixedPrimePart05
import Erdos1052Z11NearNinthMixedPrimePart06
import Erdos1052Z11NearNinthMixedPrimePart07
import Erdos1052Z11NearNinthMixedPrimePart08
import Erdos1052Z11NearNinthMixedPrimePart09
import Erdos1052Z11NearNinthMixedPrimePart10
import Erdos1052Z11NearNinthMixedPrimePart11
import Erdos1052Z11NearNinthMixedPrimePart12
import Erdos1052Z11NearNinthMixedPrimePart13
import Erdos1052Z11NearNinthMixedPrimePart14
import Erdos1052Z11NearNinthMixedPrimePart15
import Erdos1052Z11NearNinthMixedPrimePart16
import Erdos1052Z11NearNinthMixedPrimePart17
import Erdos1052Z11NearNinthMixedPrimePart18
import Erdos1052Z11NearNinthMixedPrimePart19
import Erdos1052Z11NearNinthMixedPrimePart20
import Erdos1052Z11NearNinthMixedPrimePart21
import Erdos1052Z11NearNinthMixedPrimePart22
import Erdos1052Z11NearNinthMixedPrimePart23
import Erdos1052Z11NearNinthMixedPrimePart24
import Erdos1052Z11NearNinthMixedPrimePart25
import Erdos1052Z11NearNinthMixedPrimePart26
import Erdos1052Z11NearNinthMixedPrimePart27

namespace OMA.Erdos1052Z11NearNinthMixedPrimeCatalog

open OMA.Erdos1052Z11NearEightCatalogData (nearEightPrimeList)
open OMA.Erdos1052Z11NearNineCatalogData (nearNinePrimeList)
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open OMA.Erdos1052Z11NearMinimumSupport (availableFactors)
open OMA.Erdos1052Z11NearNinthFastShapeChecks (near_ninth_shape_candidate_mem_of_check)
open OMA.Erdos1052Z11NearNinthMixedPrimeRows

set_option maxRecDepth 24000
set_option maxHeartbeats 9000000

private theorem factor_00_checked : mixedBlockCheck 907039141 0 589 = true :=
  @mixed_block_check_append 907039141 0 78 511
    (@mixed_block_check_append 907039141 0 31 47
      (@mixed_block_check_append 907039141 0 14 17
        (@mixed_block_check_append 907039141 0 4 10
          mixed_rows_00_000_checked
          (@mixed_block_check_append 907039141 4 5 5
            mixed_rows_00_004_checked
            mixed_rows_00_009_checked))
        (@mixed_block_check_append 907039141 14 5 12
          mixed_rows_00_014_checked
          (@mixed_block_check_append 907039141 19 6 6
            mixed_rows_00_019_checked
            mixed_rows_00_025_checked)))
      (@mixed_block_check_append 907039141 31 20 27
        (@mixed_block_check_append 907039141 31 6 14
          mixed_rows_00_031_checked
          (@mixed_block_check_append 907039141 37 7 7
            mixed_rows_00_037_checked
            mixed_rows_00_044_checked))
        (@mixed_block_check_append 907039141 51 8 19
          mixed_rows_00_051_checked
          (@mixed_block_check_append 907039141 59 9 10
            mixed_rows_00_059_checked
            mixed_rows_00_068_checked))))
    (@mixed_block_check_append 907039141 78 84 427
      (@mixed_block_check_append 907039141 78 36 48
        (@mixed_block_check_append 907039141 78 11 25
          mixed_rows_00_078_checked
          (@mixed_block_check_append 907039141 89 12 13
            mixed_rows_00_089_checked
            mixed_rows_00_101_checked))
        (@mixed_block_check_append 907039141 114 14 34
          mixed_rows_00_114_checked
          (@mixed_block_check_append 907039141 128 16 18
            mixed_rows_00_128_checked
            mixed_rows_00_144_checked)))
      (@mixed_block_check_append 907039141 162 77 350
        (@mixed_block_check_append 907039141 162 21 56
          mixed_rows_00_162_checked
          (@mixed_block_check_append 907039141 183 25 31
            mixed_rows_00_183_checked
            mixed_rows_00_208_checked))
        (@mixed_block_check_append 907039141 239 97 253
          (@mixed_block_check_append 907039141 239 40 57
            mixed_rows_00_239_checked
            mixed_rows_00_279_checked)
          (@mixed_block_check_append 907039141 336 115 138
            mixed_rows_00_336_checked
            mixed_rows_00_451_checked))))

private theorem factor_01_checked : mixedBlockCheck 2147477503 0 530 = true :=
  @mixed_block_check_append 2147477503 0 73 457
    (@mixed_block_check_append 2147477503 0 28 45
      (@mixed_block_check_append 2147477503 0 10 18
        (@mixed_block_check_append 2147477503 0 5 5
          mixed_rows_01_000_checked
          mixed_rows_01_005_checked)
        (@mixed_block_check_append 2147477503 10 6 12
          mixed_rows_01_010_checked
          (@mixed_block_check_append 2147477503 16 6 6
            mixed_rows_01_016_checked
            mixed_rows_01_022_checked)))
      (@mixed_block_check_append 2147477503 28 15 30
        (@mixed_block_check_append 2147477503 28 7 8
          mixed_rows_01_028_checked
          mixed_rows_01_035_checked)
        (@mixed_block_check_append 2147477503 43 9 21
          mixed_rows_01_043_checked
          (@mixed_block_check_append 2147477503 52 10 11
            mixed_rows_01_052_checked
            mixed_rows_01_062_checked))))
    (@mixed_block_check_append 2147477503 73 77 380
      (@mixed_block_check_append 2147477503 73 26 51
        (@mixed_block_check_append 2147477503 73 12 14
          mixed_rows_01_073_checked
          mixed_rows_01_085_checked)
        (@mixed_block_check_append 2147477503 99 15 36
          mixed_rows_01_099_checked
          (@mixed_block_check_append 2147477503 114 17 19
            mixed_rows_01_114_checked
            mixed_rows_01_131_checked)))
      (@mixed_block_check_append 2147477503 150 84 296
        (@mixed_block_check_append 2147477503 150 23 61
          mixed_rows_01_150_checked
          (@mixed_block_check_append 2147477503 173 27 34
            mixed_rows_01_173_checked
            mixed_rows_01_200_checked))
        (@mixed_block_check_append 2147477503 234 52 244
          mixed_rows_01_234_checked
          (@mixed_block_check_append 2147477503 286 98 146
            mixed_rows_01_286_checked
            mixed_rows_01_384_checked))))

private theorem factor_02_checked : mixedBlockCheck 2147483647 0 530 = true :=
  @mixed_block_check_append 2147483647 0 73 457
    (@mixed_block_check_append 2147483647 0 28 45
      (@mixed_block_check_append 2147483647 0 10 18
        (@mixed_block_check_append 2147483647 0 5 5
          mixed_rows_02_000_checked
          mixed_rows_02_005_checked)
        (@mixed_block_check_append 2147483647 10 6 12
          mixed_rows_02_010_checked
          (@mixed_block_check_append 2147483647 16 6 6
            mixed_rows_02_016_checked
            mixed_rows_02_022_checked)))
      (@mixed_block_check_append 2147483647 28 15 30
        (@mixed_block_check_append 2147483647 28 7 8
          mixed_rows_02_028_checked
          mixed_rows_02_035_checked)
        (@mixed_block_check_append 2147483647 43 9 21
          mixed_rows_02_043_checked
          (@mixed_block_check_append 2147483647 52 10 11
            mixed_rows_02_052_checked
            mixed_rows_02_062_checked))))
    (@mixed_block_check_append 2147483647 73 76 381
      (@mixed_block_check_append 2147483647 73 25 51
        (@mixed_block_check_append 2147483647 73 12 13
          mixed_rows_02_073_checked
          mixed_rows_02_085_checked)
        (@mixed_block_check_append 2147483647 98 15 36
          mixed_rows_02_098_checked
          (@mixed_block_check_append 2147483647 113 17 19
            mixed_rows_02_113_checked
            mixed_rows_02_130_checked)))
      (@mixed_block_check_append 2147483647 149 87 294
        (@mixed_block_check_append 2147483647 149 23 64
          mixed_rows_02_149_checked
          (@mixed_block_check_append 2147483647 172 28 36
            mixed_rows_02_172_checked
            mixed_rows_02_200_checked))
        (@mixed_block_check_append 2147483647 236 54 240
          mixed_rows_02_236_checked
          (@mixed_block_check_append 2147483647 290 106 134
            mixed_rows_02_290_checked
            mixed_rows_02_396_checked))))

private theorem factor_03_checked : mixedBlockCheck 2618044087 0 511 = true :=
  @mixed_block_check_append 2618044087 0 74 437
    (@mixed_block_check_append 2618044087 0 29 45
      (@mixed_block_check_append 2618044087 0 10 19
        (@mixed_block_check_append 2618044087 0 5 5
          mixed_rows_03_000_checked
          mixed_rows_03_005_checked)
        (@mixed_block_check_append 2618044087 10 6 13
          mixed_rows_03_010_checked
          (@mixed_block_check_append 2618044087 16 6 7
            mixed_rows_03_016_checked
            mixed_rows_03_022_checked)))
      (@mixed_block_check_append 2618044087 29 15 30
        (@mixed_block_check_append 2618044087 29 7 8
          mixed_rows_03_029_checked
          mixed_rows_03_036_checked)
        (@mixed_block_check_append 2618044087 44 9 21
          mixed_rows_03_044_checked
          (@mixed_block_check_append 2618044087 53 10 11
            mixed_rows_03_053_checked
            mixed_rows_03_063_checked))))
    (@mixed_block_check_append 2618044087 74 82 355
      (@mixed_block_check_append 2618044087 74 27 55
        (@mixed_block_check_append 2618044087 74 12 15
          mixed_rows_03_074_checked
          mixed_rows_03_086_checked)
        (@mixed_block_check_append 2618044087 101 16 39
          mixed_rows_03_101_checked
          (@mixed_block_check_append 2618044087 117 18 21
            mixed_rows_03_117_checked
            mixed_rows_03_135_checked)))
      (@mixed_block_check_append 2618044087 156 57 298
        (@mixed_block_check_append 2618044087 156 25 32
          mixed_rows_03_156_checked
          mixed_rows_03_181_checked)
        (@mixed_block_check_append 2618044087 213 41 257
          mixed_rows_03_213_checked
          (@mixed_block_check_append 2618044087 254 65 192
            mixed_rows_03_254_checked
            mixed_rows_03_319_checked))))

private theorem factor_04_checked : mixedBlockCheck 3429742051 0 497 = true :=
  @mixed_block_check_append 3429742051 0 63 434
    (@mixed_block_check_append 3429742051 0 22 41
      (@mixed_block_check_append 3429742051 0 10 12
        (@mixed_block_check_append 3429742051 0 5 5
          mixed_rows_04_000_checked
          mixed_rows_04_005_checked)
        (@mixed_block_check_append 3429742051 10 6 6
          mixed_rows_04_010_checked
          mixed_rows_04_016_checked))
      (@mixed_block_check_append 3429742051 22 14 27
        (@mixed_block_check_append 3429742051 22 7 7
          mixed_rows_04_022_checked
          mixed_rows_04_029_checked)
        (@mixed_block_check_append 3429742051 36 8 19
          mixed_rows_04_036_checked
          (@mixed_block_check_append 3429742051 44 9 10
            mixed_rows_04_044_checked
            mixed_rows_04_053_checked))))
    (@mixed_block_check_append 3429742051 63 79 355
      (@mixed_block_check_append 3429742051 63 25 54
        (@mixed_block_check_append 3429742051 63 12 13
          mixed_rows_04_063_checked
          mixed_rows_04_075_checked)
        (@mixed_block_check_append 3429742051 88 16 38
          mixed_rows_04_088_checked
          (@mixed_block_check_append 3429742051 104 18 20
            mixed_rows_04_104_checked
            mixed_rows_04_122_checked)))
      (@mixed_block_check_append 3429742051 142 54 301
        (@mixed_block_check_append 3429742051 142 24 30
          mixed_rows_04_142_checked
          mixed_rows_04_166_checked)
        (@mixed_block_check_append 3429742051 196 40 261
          mixed_rows_04_196_checked
          (@mixed_block_check_append 3429742051 236 64 197
            mixed_rows_04_236_checked
            mixed_rows_04_300_checked))))

private theorem factor_05_checked : mixedBlockCheck 16240345087 0 390 = true :=
  @mixed_block_check_append 16240345087 0 62 328
    (@mixed_block_check_append 16240345087 0 21 41
      (@mixed_block_check_append 16240345087 0 6 15
        mixed_rows_05_000_checked
        (@mixed_block_check_append 16240345087 6 7 8
          mixed_rows_05_006_checked
          mixed_rows_05_013_checked))
      (@mixed_block_check_append 16240345087 21 17 24
        (@mixed_block_check_append 16240345087 21 8 9
          mixed_rows_05_021_checked
          mixed_rows_05_029_checked)
        (@mixed_block_check_append 16240345087 38 11 13
          mixed_rows_05_038_checked
          mixed_rows_05_049_checked)))
    (@mixed_block_check_append 16240345087 62 56 272
      (@mixed_block_check_append 16240345087 62 15 41
        mixed_rows_05_062_checked
        (@mixed_block_check_append 16240345087 77 18 23
          mixed_rows_05_077_checked
          mixed_rows_05_095_checked))
      (@mixed_block_check_append 16240345087 118 61 211
        (@mixed_block_check_append 16240345087 118 28 33
          mixed_rows_05_118_checked
          mixed_rows_05_146_checked)
        (@mixed_block_check_append 16240345087 179 61 150
          mixed_rows_05_179_checked
          mixed_rows_05_240_checked)))

private theorem factor_06_checked : mixedBlockCheck 27437936767 0 364 = true :=
  @mixed_block_check_append 27437936767 0 52 312
    (@mixed_block_check_append 27437936767 0 21 31
      (@mixed_block_check_append 27437936767 0 6 15
        mixed_rows_06_000_checked
        (@mixed_block_check_append 27437936767 6 7 8
          mixed_rows_06_006_checked
          mixed_rows_06_013_checked))
      (@mixed_block_check_append 27437936767 21 9 22
        mixed_rows_06_021_checked
        (@mixed_block_check_append 27437936767 30 10 12
          mixed_rows_06_030_checked
          mixed_rows_06_040_checked)))
    (@mixed_block_check_append 27437936767 52 54 258
      (@mixed_block_check_append 27437936767 52 13 41
        mixed_rows_06_052_checked
        (@mixed_block_check_append 27437936767 65 18 23
          mixed_rows_06_065_checked
          mixed_rows_06_083_checked))
      (@mixed_block_check_append 27437936767 106 65 193
        (@mixed_block_check_append 27437936767 106 28 37
          mixed_rows_06_106_checked
          mixed_rows_06_134_checked)
        (@mixed_block_check_append 27437936767 171 51 142
          mixed_rows_06_171_checked
          mixed_rows_06_222_checked)))

private theorem factor_07_checked : mixedBlockCheck 165030587263 0 281 = true :=
  @mixed_block_check_append 165030587263 0 44 237
    (@mixed_block_check_append 165030587263 0 18 26
      (@mixed_block_check_append 165030587263 0 8 10
        mixed_rows_07_000_checked
        mixed_rows_07_008_checked)
      (@mixed_block_check_append 165030587263 18 12 14
        mixed_rows_07_018_checked
        mixed_rows_07_030_checked))
    (@mixed_block_check_append 165030587263 44 46 191
      (@mixed_block_check_append 165030587263 44 19 27
        mixed_rows_07_044_checked
        mixed_rows_07_063_checked)
      (@mixed_block_check_append 165030587263 90 41 150
        mixed_rows_07_090_checked
        (@mixed_block_check_append 165030587263 131 94 56
          mixed_rows_07_131_checked
          mixed_rows_07_225_checked)))

private theorem factor_08_checked : mixedBlockCheck 1965081755647 0 197 = true :=
  @mixed_block_check_append 1965081755647 0 29 168
    (@mixed_block_check_append 1965081755647 0 12 17
      mixed_rows_08_000_checked
      mixed_rows_08_012_checked)
    (@mixed_block_check_append 1965081755647 29 25 143
      mixed_rows_08_029_checked
      (@mixed_block_check_append 1965081755647 54 56 87
        mixed_rows_08_054_checked
        mixed_rows_08_110_checked))

private theorem factor_09_checked : mixedBlockCheck 2078764168447 0 197 = true :=
  @mixed_block_check_append 2078764168447 0 30 167
    (@mixed_block_check_append 2078764168447 0 13 17
      mixed_rows_09_000_checked
      mixed_rows_09_013_checked)
    (@mixed_block_check_append 2078764168447 30 26 141
      mixed_rows_09_030_checked
      (@mixed_block_check_append 2078764168447 56 57 84
        mixed_rows_09_056_checked
        mixed_rows_09_113_checked))

private theorem factor_10_checked : mixedBlockCheck 237406436816383 0 78 = true :=
  mixed_rows_10_000_checked

private theorem factor_11_checked : mixedBlockCheck 599713149831883 0 62 = true :=
  mixed_rows_11_000_checked

private theorem factor_12_checked : mixedBlockCheck 28770761984442367 0 20 = true :=
  mixed_rows_12_000_checked

private theorem factor_13_checked : mixedBlockCheck 57541523965341613 0 14 = true :=
  mixed_rows_13_000_checked

private theorem factor_14_checked : mixedBlockCheck 57541523968855453 0 14 = true :=
  mixed_rows_14_000_checked

private theorem mixed_factors_checked {entry : ℕ × ℕ} (hEntry : entry ∈ mixedFactorPrefixes) :
    mixedBlockCheck entry.1 0 entry.2 = true := by
  simp only [mixedFactorPrefixes, List.mem_cons, List.not_mem_nil, or_false] at hEntry
  rcases hEntry with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact factor_00_checked
  · exact factor_01_checked
  · exact factor_02_checked
  · exact factor_03_checked
  · exact factor_04_checked
  · exact factor_05_checked
  · exact factor_06_checked
  · exact factor_07_checked
  · exact factor_08_checked
  · exact factor_09_checked
  · exact factor_10_checked
  · exact factor_11_checked
  · exact factor_12_checked
  · exact factor_13_checked
  · exact factor_14_checked

/-- A ninth exterior prime supplied by an earlier exterior and one free core
factor occurs in the common catalog. -/
theorem near_ninth_mixed_candidate_mem {b c z d f a j : ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes) (hzPrime : z.Prime)
    (hzLo : 58922351164924629223 ≤ z) (hzHi : z < 5 * 10 ^ 37 + 15)
    (hd : d ∈ nearEightPrimeList) (hf : f ∈ availableFactors b c) (hfHi : f ≤ b)
    (ha : 1 ≤ a) (hj : j ≤ 8) (hShape : z + 1 = 2 ^ a * 11 ^ j * d * f) :
    z ∈ nearNinePrimeList := by
  obtain ⟨count, hFactor⟩ := mixed_factor_prefix_mem hb hc hf hfHi
  have haPow : 2 ≤ (2 : ℕ) ^ a := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) ha
  have hjPow : 1 ≤ (11 : ℕ) ^ j := Nat.pow_pos (by decide)
  have hLower : (2 : ℕ) ≤ 2 ^ a * 11 ^ j := calc
    2 ≤ 2 ^ a := haPow
    _ = 2 ^ a * 1 := (Nat.mul_one _).symm
    _ ≤ 2 ^ a * 11 ^ j := Nat.mul_le_mul_left _ hjPow
  have hShape' : z + 1 = 2 ^ a * 11 ^ j * (d * f) := by
    simpa only [mul_assoc] using hShape
  have hFit : 2 * (d * f) ≤ 5 * 10 ^ 37 + 15 := calc
    2 * (d * f) ≤ 2 ^ a * 11 ^ j * (d * f) := Nat.mul_le_mul_right _ hLower
    _ = z + 1 := hShape'.symm
    _ ≤ 5 * 10 ^ 37 + 15 := Nat.succ_le_of_lt hzHi
  have hCheck := mixed_row_check_of_factor hd hFactor hFit (mixed_factors_checked hFactor)
  exact near_ninth_shape_candidate_mem_of_check hCheck hzPrime hzLo hzHi ha hj hShape'

#print axioms near_ninth_mixed_candidate_mem

end OMA.Erdos1052Z11NearNinthMixedPrimeCatalog
