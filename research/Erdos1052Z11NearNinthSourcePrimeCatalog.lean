import Erdos1052Z11NearNinthSourcePrimeCatalogBlock1
import Erdos1052Z11NearNinthSourcePrimeCatalogBlock2
import Erdos1052Z11NearNinthSourcePrimeCatalogBlock3
import Erdos1052Z11NearNinthSourcePrimeCatalogBlock4
import Erdos1052Z11NearNinthSourcePrimeCatalogBlock5
import Erdos1052Z11NearNinthSourcePrimeCatalogBlock6
import Erdos1052Z11NearNinthSourcePrimeCatalogBlock7
import Erdos1052Z11NearNinthSourcePrimeCatalogBlock8
import Erdos1052Z11NearNinthSourcePrimeCatalogBlock9
import Erdos1052Z11NearNinthSourcePrimeCatalogBlock10
import Erdos1052Z11NearNinthSourcePrimeCatalogBlock11
import Erdos1052Z11NearNinthSourcePrimeCatalogBlock12
import Erdos1052Z11NearNinthSourcePrimeCatalogBlock13
import Erdos1052Z11NearNinthSourcePrimeCatalogBlock14
import Erdos1052Z11NearNinthSourcePrimeCatalogBlock15
import Erdos1052Z11NearNinthSourcePrimeCatalogBlock16
import Erdos1052Z11NearNinthSourcePrimeCatalogBlock17
import Erdos1052Z11NearNinthSourcePrimeCatalogBlock18
import Erdos1052Z11NearNinthSourcePrimeCatalogBlock19
import Erdos1052Z11NearNinthSourcePrimeCatalogBlock20
import Erdos1052Z11NearNinthSourcePrimeCatalogBlock21
import Erdos1052Z11NearNinthSourcePrimeCatalogBlock22
import Erdos1052Z11NearNinthSourcePrimeCatalogBlock23
import Erdos1052Z11NearNinthSourcePrimeCatalogBlock24
import Erdos1052Z11NearNinthSourcePrimeCatalogBlock25
import Erdos1052Z11NearNinthSourcePrimeCatalogBlock26
import Erdos1052Z11NearNinthSourcePrimeCatalogBlock27
import Erdos1052Z11NearNinthSourcePrimeCatalogBlock28
import Erdos1052Z11NearNinthSourcePrimeCatalogBlock29
import Erdos1052Z11NearNinthSourcePrimeCatalogBlock30
import Erdos1052Z11NearNinthSourcePrimeCatalogBlock31
import Erdos1052Z11NearNinthSourcePrimeCatalogBlock32
import Erdos1052Z11NearNinthSourcePrimeCatalogBlock33
import Erdos1052Z11NearNinthSourcePrimeCatalogBlock34
import Erdos1052Z11NearNinthSourcePrimeCatalogBlock35
import Erdos1052Z11NearNinthSourcePrimeCatalogBlock36
import Erdos1052Z11NearNinthSourcePrimeCatalogBlock37
import Erdos1052Z11NearNinthSourcePrimeCatalogBlock38
import Erdos1052Z11NearNinthSourcePrimeCatalogBlock39
import Erdos1052Z11NearNinthSourcePrimeCatalogBlock40
import Erdos1052Z11NearNinthSourcePrimeCatalogBlock41
import Erdos1052Z11NearNinthSourcePrimeCatalogBlock42
import Erdos1052Z11NearNinthSourcePrimeCatalogBlock43
import Erdos1052Z11NearNinthSourcePrimeCatalogBlock44
import Erdos1052Z11NearNinthSourcePrimeCatalogBlock45
import Erdos1052Z11NearNinthSourcePrimeCatalogBlock46
import Erdos1052Z11NearNinthSourcePrimeCatalogBlock47
import Erdos1052Z11NearNinthSourcePrimeCatalogBlock48

namespace OMA.Erdos1052Z11NearNinthSourcePrimeCatalog

open OMA.Erdos1052Z11NearEightCatalogData
  (nearEightPrimeList nearEightPrimeTree near_eight_prime_tree_valid near_eight_prime_catalog_length)
open OMA.Erdos1052Z11NearNineCatalogData (nearNinePrimeList)
open OMA.Erdos1052Z11NearNinthSourcePrimeCatalogRows
open OMA.Erdos1052Z11NearExactTenSeedCore (CoreTree)
open OMA.Erdos1052Z11NearNinthFastShapeChecks (near_ninth_shape_candidate_mem_of_check)

set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

private theorem all_sources_checked {i : ℕ} (hi : i < 1452) : rowCheck i = true := by
  by_cases h404 : i < 404
  · by_cases h147 : i < 147
    · by_cases h64 : i < 64
      · by_cases h31 : i < 31
        · by_cases h15 : i < 15
          · by_cases h5 : i < 5
            · exact row_check_of_block rows_0000_checked (by omega) (by omega)
            · by_cases h10 : i < 10
              · exact row_check_of_block rows_0005_checked (by omega) (by omega)
              · exact row_check_of_block rows_0010_checked (by omega) (by omega)
          · by_cases h20 : i < 20
            · exact row_check_of_block rows_0015_checked (by omega) (by omega)
            · by_cases h25 : i < 25
              · exact row_check_of_block rows_0020_checked (by omega) (by omega)
              · exact row_check_of_block rows_0025_checked (by omega) (by omega)
        · by_cases h47 : i < 47
          · by_cases h37 : i < 37
            · exact row_check_of_block rows_0031_checked (by omega) (by omega)
            · by_cases h42 : i < 42
              · exact row_check_of_block rows_0037_checked (by omega) (by omega)
              · exact row_check_of_block rows_0042_checked (by omega) (by omega)
          · by_cases h53 : i < 53
            · exact row_check_of_block rows_0047_checked (by omega) (by omega)
            · by_cases h58 : i < 58
              · exact row_check_of_block rows_0053_checked (by omega) (by omega)
              · exact row_check_of_block rows_0058_checked (by omega) (by omega)
      · by_cases h103 : i < 103
        · by_cases h83 : i < 83
          · by_cases h69 : i < 69
            · exact row_check_of_block rows_0064_checked (by omega) (by omega)
            · by_cases h76 : i < 76
              · exact row_check_of_block rows_0069_checked (by omega) (by omega)
              · exact row_check_of_block rows_0076_checked (by omega) (by omega)
          · by_cases h89 : i < 89
            · exact row_check_of_block rows_0083_checked (by omega) (by omega)
            · by_cases h96 : i < 96
              · exact row_check_of_block rows_0089_checked (by omega) (by omega)
              · exact row_check_of_block rows_0096_checked (by omega) (by omega)
        · by_cases h123 : i < 123
          · by_cases h109 : i < 109
            · exact row_check_of_block rows_0103_checked (by omega) (by omega)
            · by_cases h115 : i < 115
              · exact row_check_of_block rows_0109_checked (by omega) (by omega)
              · exact row_check_of_block rows_0115_checked (by omega) (by omega)
          · by_cases h131 : i < 131
            · exact row_check_of_block rows_0123_checked (by omega) (by omega)
            · by_cases h139 : i < 139
              · exact row_check_of_block rows_0131_checked (by omega) (by omega)
              · exact row_check_of_block rows_0139_checked (by omega) (by omega)
    · by_cases h265 : i < 265
      · by_cases h204 : i < 204
        · by_cases h173 : i < 173
          · by_cases h155 : i < 155
            · exact row_check_of_block rows_0147_checked (by omega) (by omega)
            · by_cases h164 : i < 164
              · exact row_check_of_block rows_0155_checked (by omega) (by omega)
              · exact row_check_of_block rows_0164_checked (by omega) (by omega)
          · by_cases h183 : i < 183
            · exact row_check_of_block rows_0173_checked (by omega) (by omega)
            · by_cases h194 : i < 194
              · exact row_check_of_block rows_0183_checked (by omega) (by omega)
              · exact row_check_of_block rows_0194_checked (by omega) (by omega)
        · by_cases h233 : i < 233
          · by_cases h213 : i < 213
            · exact row_check_of_block rows_0204_checked (by omega) (by omega)
            · by_cases h223 : i < 223
              · exact row_check_of_block rows_0213_checked (by omega) (by omega)
              · exact row_check_of_block rows_0223_checked (by omega) (by omega)
          · by_cases h243 : i < 243
            · exact row_check_of_block rows_0233_checked (by omega) (by omega)
            · by_cases h253 : i < 253
              · exact row_check_of_block rows_0243_checked (by omega) (by omega)
              · exact row_check_of_block rows_0253_checked (by omega) (by omega)
      · by_cases h329 : i < 329
        · by_cases h295 : i < 295
          · by_cases h274 : i < 274
            · exact row_check_of_block rows_0265_checked (by omega) (by omega)
            · by_cases h284 : i < 284
              · exact row_check_of_block rows_0274_checked (by omega) (by omega)
              · exact row_check_of_block rows_0284_checked (by omega) (by omega)
          · by_cases h305 : i < 305
            · exact row_check_of_block rows_0295_checked (by omega) (by omega)
            · by_cases h316 : i < 316
              · exact row_check_of_block rows_0305_checked (by omega) (by omega)
              · exact row_check_of_block rows_0316_checked (by omega) (by omega)
        · by_cases h367 : i < 367
          · by_cases h341 : i < 341
            · exact row_check_of_block rows_0329_checked (by omega) (by omega)
            · by_cases h354 : i < 354
              · exact row_check_of_block rows_0341_checked (by omega) (by omega)
              · exact row_check_of_block rows_0354_checked (by omega) (by omega)
          · by_cases h380 : i < 380
            · exact row_check_of_block rows_0367_checked (by omega) (by omega)
            · by_cases h392 : i < 392
              · exact row_check_of_block rows_0380_checked (by omega) (by omega)
              · exact row_check_of_block rows_0392_checked (by omega) (by omega)
  · by_cases h810 : i < 810
    · by_cases h584 : i < 584
      · by_cases h490 : i < 490
        · by_cases h445 : i < 445
          · by_cases h416 : i < 416
            · exact row_check_of_block rows_0404_checked (by omega) (by omega)
            · by_cases h431 : i < 431
              · exact row_check_of_block rows_0416_checked (by omega) (by omega)
              · exact row_check_of_block rows_0431_checked (by omega) (by omega)
          · by_cases h461 : i < 461
            · exact row_check_of_block rows_0445_checked (by omega) (by omega)
            · by_cases h474 : i < 474
              · exact row_check_of_block rows_0461_checked (by omega) (by omega)
              · exact row_check_of_block rows_0474_checked (by omega) (by omega)
        · by_cases h537 : i < 537
          · by_cases h505 : i < 505
            · exact row_check_of_block rows_0490_checked (by omega) (by omega)
            · by_cases h520 : i < 520
              · exact row_check_of_block rows_0505_checked (by omega) (by omega)
              · exact row_check_of_block rows_0520_checked (by omega) (by omega)
          · by_cases h551 : i < 551
            · exact row_check_of_block rows_0537_checked (by omega) (by omega)
            · by_cases h568 : i < 568
              · exact row_check_of_block rows_0551_checked (by omega) (by omega)
              · exact row_check_of_block rows_0568_checked (by omega) (by omega)
      · by_cases h696 : i < 696
        · by_cases h638 : i < 638
          · by_cases h601 : i < 601
            · exact row_check_of_block rows_0584_checked (by omega) (by omega)
            · by_cases h619 : i < 619
              · exact row_check_of_block rows_0601_checked (by omega) (by omega)
              · exact row_check_of_block rows_0619_checked (by omega) (by omega)
          · by_cases h658 : i < 658
            · exact row_check_of_block rows_0638_checked (by omega) (by omega)
            · by_cases h678 : i < 678
              · exact row_check_of_block rows_0658_checked (by omega) (by omega)
              · exact row_check_of_block rows_0678_checked (by omega) (by omega)
        · by_cases h750 : i < 750
          · by_cases h712 : i < 712
            · exact row_check_of_block rows_0696_checked (by omega) (by omega)
            · by_cases h730 : i < 730
              · exact row_check_of_block rows_0712_checked (by omega) (by omega)
              · exact row_check_of_block rows_0730_checked (by omega) (by omega)
          · by_cases h770 : i < 770
            · exact row_check_of_block rows_0750_checked (by omega) (by omega)
            · by_cases h789 : i < 789
              · exact row_check_of_block rows_0770_checked (by omega) (by omega)
              · exact row_check_of_block rows_0789_checked (by omega) (by omega)
    · by_cases h1089 : i < 1089
      · by_cases h937 : i < 937
        · by_cases h874 : i < 874
          · by_cases h832 : i < 832
            · exact row_check_of_block rows_0810_checked (by omega) (by omega)
            · by_cases h853 : i < 853
              · exact row_check_of_block rows_0832_checked (by omega) (by omega)
              · exact row_check_of_block rows_0853_checked (by omega) (by omega)
          · by_cases h894 : i < 894
            · exact row_check_of_block rows_0874_checked (by omega) (by omega)
            · by_cases h914 : i < 914
              · exact row_check_of_block rows_0894_checked (by omega) (by omega)
              · exact row_check_of_block rows_0914_checked (by omega) (by omega)
        · by_cases h1006 : i < 1006
          · by_cases h958 : i < 958
            · exact row_check_of_block rows_0937_checked (by omega) (by omega)
            · by_cases h981 : i < 981
              · exact row_check_of_block rows_0958_checked (by omega) (by omega)
              · exact row_check_of_block rows_0981_checked (by omega) (by omega)
          · by_cases h1032 : i < 1032
            · exact row_check_of_block rows_1006_checked (by omega) (by omega)
            · by_cases h1059 : i < 1059
              · exact row_check_of_block rows_1032_checked (by omega) (by omega)
              · exact row_check_of_block rows_1059_checked (by omega) (by omega)
      · by_cases h1259 : i < 1259
        · by_cases h1171 : i < 1171
          · by_cases h1116 : i < 1116
            · exact row_check_of_block rows_1089_checked (by omega) (by omega)
            · by_cases h1144 : i < 1144
              · exact row_check_of_block rows_1116_checked (by omega) (by omega)
              · exact row_check_of_block rows_1144_checked (by omega) (by omega)
          · by_cases h1198 : i < 1198
            · exact row_check_of_block rows_1171_checked (by omega) (by omega)
            · by_cases h1229 : i < 1229
              · exact row_check_of_block rows_1198_checked (by omega) (by omega)
              · exact row_check_of_block rows_1229_checked (by omega) (by omega)
        · by_cases h1353 : i < 1353
          · by_cases h1288 : i < 1288
            · exact row_check_of_block rows_1259_checked (by omega) (by omega)
            · by_cases h1319 : i < 1319
              · exact row_check_of_block rows_1288_checked (by omega) (by omega)
              · exact row_check_of_block rows_1319_checked (by omega) (by omega)
          · by_cases h1386 : i < 1386
            · exact row_check_of_block rows_1353_checked (by omega) (by omega)
            · by_cases h1418 : i < 1418
              · exact row_check_of_block rows_1386_checked (by omega) (by omega)
              · exact row_check_of_block rows_1418_checked (by omega) (by omega)

/-- A ninth exterior prime with a single earlier source occurs in the common catalog. -/
theorem near_ninth_source_candidate_mem {z d a j : ℕ}
    (hzPrime : z.Prime) (hzLo : 58922351164924629223 ≤ z) (hzHi : z < 5 * 10 ^ 37 + 15)
    (hd : d ∈ nearEightPrimeList) (ha : 1 ≤ a) (hj : j ≤ 17)
    (hShape : z + 1 = 2 ^ a * 11 ^ j * d) :
    z ∈ nearNinePrimeList := by
  obtain ⟨i, hi, hAt⟩ := List.mem_iff_getElem.mp hd
  have hiBound : i < 1452 := by simpa only [near_eight_prime_catalog_length] using hi
  have hiKey : nearEightPrimeTree.atIndex i = some d := by
    rw [CoreTree.at_index_eq_get near_eight_prime_tree_valid i]
    change nearEightPrimeList[i]? = some d
    rw [List.getElem?_eq_getElem hi, hAt]
  have hRow := all_sources_checked hiBound
  rw [rowCheck, hiKey] at hRow
  exact near_ninth_shape_candidate_mem_of_check hRow hzPrime hzLo hzHi ha hj hShape

#print axioms near_ninth_source_candidate_mem

end OMA.Erdos1052Z11NearNinthSourcePrimeCatalog
