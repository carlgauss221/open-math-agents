import Erdos1052Z11NearTailSmallBinarySeedCheck2446RowsPart000
import Erdos1052Z11NearTailSmallBinarySeedCheck2446RowsPart001
import Erdos1052Z11NearTailSmallBinarySeedCheck2446RowsPart002
import Erdos1052Z11NearTailSmallBinarySeedCheck2446RowsPart003
import Erdos1052Z11NearTailSmallBinarySeedCheck2446RowsPart004
import Erdos1052Z11NearTailSmallBinarySeedCheck2446RowsPart005
import Erdos1052Z11NearTailSmallBinarySeedCheck2446RowsPart006
import Erdos1052Z11NearTailSmallBinarySeedCheck2446RowsPart007
import Erdos1052Z11NearTailSmallBinarySeedCheck2446RowsPart008
import Erdos1052Z11NearTailSmallBinarySeedCheck2446RowsPart009
import Erdos1052Z11NearTailSmallBinarySeedCheck2446RowsPart010
import Erdos1052Z11NearTailSmallBinarySeedCheck2446RowsPart011
import Erdos1052Z11NearTailSmallBinarySeedCheck2446RowsPart012
import Erdos1052Z11NearTailSmallBinarySeedCheck2446RowsPart013
import Erdos1052Z11NearTailSmallBinarySeedCheck2446RowsPart014
import Erdos1052Z11NearTailSmallBinarySeedCheck2446RowsPart015
import Erdos1052Z11NearTailSmallBinarySeedCheck2446RowsPart016
import Erdos1052Z11NearTailSmallBinarySeedCheck2446RowsPart017
import Erdos1052Z11NearTailSmallBinarySeedCheck2446RowsPart018
import Erdos1052Z11NearTailSmallBinarySeedCheck2446RowsPart019
import Erdos1052Z11NearTailSmallBinarySeedCheck2446RowsPart020
import Erdos1052Z11NearTailSmallBinarySeedCheck2446RowsPart021
import Erdos1052Z11NearTailSmallBinarySeedCheck2446RowsPart022
import Erdos1052Z11NearTailSmallBinarySeedCheck2446RowsPart023
import Erdos1052Z11NearTailSmallBinarySeedCheck2446RowsPart024
import Erdos1052Z11NearTailSmallBinarySeedCheck2446RowsPart025
import Erdos1052Z11NearTailSmallBinarySeedCheck2446RowsPart026
import Erdos1052Z11NearTailSmallBinarySeedCheck2446RowsPart027
import Erdos1052Z11NearTailSmallBinarySeedCheck2446RowsPart028
import Erdos1052Z11NearTailSmallBinarySeedCheck2446RowsPart029
import Erdos1052Z11NearTailSmallBinarySeedCheck2446RowsPart030
import Erdos1052Z11NearTailSmallBinarySeedCheck2446RowsPart031
import Erdos1052Z11NearTailSmallBinarySeedCheck2446RowsPart032
import Erdos1052Z11NearTailSmallBinarySeedCheck2446RowsPart033
import Erdos1052Z11NearTailSmallBinarySeedCheck2446RowsPart034
import Erdos1052Z11NearTailSmallBinarySeedCheck2446RowsPart035
import Erdos1052Z11NearTailSmallBinarySeedCheck2446RowsPart036
import Erdos1052Z11NearTailSmallBinarySeedCheck2446RowsPart037
import Erdos1052Z11NearTailSmallBinarySeedCheck2446RowsPart038

namespace OMA.Erdos1052Z11NearTailSmallBinarySeedCheck2446

open OMA.Erdos1052Z11PairCoreSuccessorData2446
open private coreTerminalBlocks exteriorTerminalBlocks mixedTerminalBlocks from
  Erdos1052Z11PairCoreSuccessorTerminalBlocks2446

private theorem near_tail_checked_original_block00 :
    pairCoreTerminalBaseBlock0.all nearTailCheckBoth2446 = true := by
  simpa only [List.drop_zero] using
    (check_near_tail_segments_join2446 (xs := pairCoreTerminalBaseBlock0)
      (offset := 0) (len := 1) near_tail_checked_b00_s00
      (check_near_tail_segments_join2446 (xs := pairCoreTerminalBaseBlock0)
        (offset := 1) (len := 2) near_tail_checked_b00_s01
        (check_near_tail_segments_join2446 (xs := pairCoreTerminalBaseBlock0)
          (offset := 3) (len := 2) near_tail_checked_b00_s02
          (check_near_tail_segments_join2446 (xs := pairCoreTerminalBaseBlock0)
            (offset := 5) (len := 2) near_tail_checked_b00_s03
            (check_near_tail_segments_join2446 (xs := pairCoreTerminalBaseBlock0)
              (offset := 7) (len := 3) near_tail_checked_b00_s04
              (check_near_tail_segments_join2446 (xs := pairCoreTerminalBaseBlock0)
                (offset := 10) (len := 4) near_tail_checked_b00_s05
                (check_near_tail_segments_join2446 (xs := pairCoreTerminalBaseBlock0)
                  (offset := 14) (len := 5) near_tail_checked_b00_s06
                  (check_near_tail_segments_join2446 (xs := pairCoreTerminalBaseBlock0)
                    (offset := 19) (len := 6) near_tail_checked_b00_s07
                    (check_near_tail_segments_join2446 (xs := pairCoreTerminalBaseBlock0)
                      (offset := 25) (len := 6) near_tail_checked_b00_s08
                      (check_near_tail_segments_join2446 (xs := pairCoreTerminalBaseBlock0)
                        (offset := 31) (len := 7) near_tail_checked_b00_s09
                        (check_near_tail_segments_join2446 (xs := pairCoreTerminalBaseBlock0)
                          (offset := 38) (len := 8) near_tail_checked_b00_s10
                          near_tail_checked_b00_s11)))))))))))

private theorem near_tail_checked_original_block01 :
    pairCoreTerminalBaseBlock1.all nearTailCheckBoth2446 = true := by
  simpa only [List.drop_zero] using
    (check_near_tail_segments_join2446 (xs := pairCoreTerminalBaseBlock1)
      (offset := 0) (len := 10) near_tail_checked_b01_s00
      (check_near_tail_segments_join2446 (xs := pairCoreTerminalBaseBlock1)
        (offset := 10) (len := 14) near_tail_checked_b01_s01
        (check_near_tail_segments_join2446 (xs := pairCoreTerminalBaseBlock1)
          (offset := 24) (len := 20) near_tail_checked_b01_s02
          (check_near_tail_segments_join2446 (xs := pairCoreTerminalBaseBlock1)
            (offset := 44) (len := 30) near_tail_checked_b01_s03
            near_tail_checked_b01_s04))))

private theorem near_tail_checked_original_block02 :
    pairCoreTerminalBaseBlock2.all nearTailCheckBoth2446 = true := by
  simpa only [List.drop_zero] using
    (check_near_tail_segments_join2446 (xs := pairCoreTerminalBaseBlock2)
      (offset := 0) (len := 68) near_tail_checked_b02_s00
      near_tail_checked_b02_s01)

private theorem near_tail_checked_original_block03 :
    pairCoreTerminalBaseBlock3.all nearTailCheckBoth2446 = true := by
  exact near_tail_checked_b03_s00

private theorem near_tail_checked_original_block04 :
    pairCoreTerminalBaseBlock4.all nearTailCheckBoth2446 = true := by
  simpa only [List.drop_zero] using
    (check_near_tail_segments_join2446 (xs := pairCoreTerminalBaseBlock4)
      (offset := 0) (len := 7) near_tail_checked_b04_s00
      (check_near_tail_segments_join2446 (xs := pairCoreTerminalBaseBlock4)
        (offset := 7) (len := 8) near_tail_checked_b04_s01
        (check_near_tail_segments_join2446 (xs := pairCoreTerminalBaseBlock4)
          (offset := 15) (len := 8) near_tail_checked_b04_s02
          (check_near_tail_segments_join2446 (xs := pairCoreTerminalBaseBlock4)
            (offset := 23) (len := 8) near_tail_checked_b04_s03
            (check_near_tail_segments_join2446 (xs := pairCoreTerminalBaseBlock4)
              (offset := 31) (len := 9) near_tail_checked_b04_s04
              (check_near_tail_segments_join2446 (xs := pairCoreTerminalBaseBlock4)
                (offset := 40) (len := 9) near_tail_checked_b04_s05
                (check_near_tail_segments_join2446 (xs := pairCoreTerminalBaseBlock4)
                  (offset := 49) (len := 10) near_tail_checked_b04_s06
                  near_tail_checked_b04_s07)))))))

private theorem near_tail_checked_original_block05 :
    pairCoreTerminalBaseBlock5.all nearTailCheckBoth2446 = true := by
  simpa only [List.drop_zero] using
    (check_near_tail_segments_join2446 (xs := pairCoreTerminalBaseBlock5)
      (offset := 0) (len := 11) near_tail_checked_b05_s00
      (check_near_tail_segments_join2446 (xs := pairCoreTerminalBaseBlock5)
        (offset := 11) (len := 11) near_tail_checked_b05_s01
        (check_near_tail_segments_join2446 (xs := pairCoreTerminalBaseBlock5)
          (offset := 22) (len := 12) near_tail_checked_b05_s02
          (check_near_tail_segments_join2446 (xs := pairCoreTerminalBaseBlock5)
            (offset := 34) (len := 13) near_tail_checked_b05_s03
            (check_near_tail_segments_join2446 (xs := pairCoreTerminalBaseBlock5)
              (offset := 47) (len := 13) near_tail_checked_b05_s04
              near_tail_checked_b05_s05)))))

private theorem near_tail_checked_original_block06 :
    pairCoreTerminalBaseBlock6.all nearTailCheckBoth2446 = true := by
  simpa only [List.drop_zero] using
    (check_near_tail_segments_join2446 (xs := pairCoreTerminalBaseBlock6)
      (offset := 0) (len := 14) near_tail_checked_b06_s00
      (check_near_tail_segments_join2446 (xs := pairCoreTerminalBaseBlock6)
        (offset := 14) (len := 15) near_tail_checked_b06_s01
        (check_near_tail_segments_join2446 (xs := pairCoreTerminalBaseBlock6)
          (offset := 29) (len := 15) near_tail_checked_b06_s02
          (check_near_tail_segments_join2446 (xs := pairCoreTerminalBaseBlock6)
            (offset := 44) (len := 16) near_tail_checked_b06_s03
            near_tail_checked_b06_s04))))

private theorem near_tail_checked_original_block07 :
    pairCoreTerminalBaseBlock7.all nearTailCheckBoth2446 = true := by
  simpa only [List.drop_zero] using
    (check_near_tail_segments_join2446 (xs := pairCoreTerminalBaseBlock7)
      (offset := 0) (len := 18) near_tail_checked_b07_s00
      (check_near_tail_segments_join2446 (xs := pairCoreTerminalBaseBlock7)
        (offset := 18) (len := 19) near_tail_checked_b07_s01
        (check_near_tail_segments_join2446 (xs := pairCoreTerminalBaseBlock7)
          (offset := 37) (len := 20) near_tail_checked_b07_s02
          (check_near_tail_segments_join2446 (xs := pairCoreTerminalBaseBlock7)
            (offset := 57) (len := 21) near_tail_checked_b07_s03
            near_tail_checked_b07_s04))))

private theorem near_tail_checked_original_block08 :
    pairCoreTerminalBaseBlock8.all nearTailCheckBoth2446 = true := by
  simpa only [List.drop_zero] using
    (check_near_tail_segments_join2446 (xs := pairCoreTerminalBaseBlock8)
      (offset := 0) (len := 22) near_tail_checked_b08_s00
      (check_near_tail_segments_join2446 (xs := pairCoreTerminalBaseBlock8)
        (offset := 22) (len := 24) near_tail_checked_b08_s01
        (check_near_tail_segments_join2446 (xs := pairCoreTerminalBaseBlock8)
          (offset := 46) (len := 25) near_tail_checked_b08_s02
          near_tail_checked_b08_s03)))

private theorem near_tail_checked_original_block09 :
    pairCoreTerminalBaseBlock9.all nearTailCheckBoth2446 = true := by
  simpa only [List.drop_zero] using
    (check_near_tail_segments_join2446 (xs := pairCoreTerminalBaseBlock9)
      (offset := 0) (len := 28) near_tail_checked_b09_s00
      (check_near_tail_segments_join2446 (xs := pairCoreTerminalBaseBlock9)
        (offset := 28) (len := 29) near_tail_checked_b09_s01
        (check_near_tail_segments_join2446 (xs := pairCoreTerminalBaseBlock9)
          (offset := 57) (len := 31) near_tail_checked_b09_s02
          near_tail_checked_b09_s03)))

private theorem near_tail_checked_original_block10 :
    pairCoreTerminalBaseBlock10.all nearTailCheckBoth2446 = true := by
  simpa only [List.drop_zero] using
    (check_near_tail_segments_join2446 (xs := pairCoreTerminalBaseBlock10)
      (offset := 0) (len := 32) near_tail_checked_b10_s00
      (check_near_tail_segments_join2446 (xs := pairCoreTerminalBaseBlock10)
        (offset := 32) (len := 34) near_tail_checked_b10_s01
        (check_near_tail_segments_join2446 (xs := pairCoreTerminalBaseBlock10)
          (offset := 66) (len := 36) near_tail_checked_b10_s02
          near_tail_checked_b10_s03)))

private theorem near_tail_checked_original_block11 :
    pairCoreTerminalBaseBlock11.all nearTailCheckBoth2446 = true := by
  simpa only [List.drop_zero] using
    (check_near_tail_segments_join2446 (xs := pairCoreTerminalBaseBlock11)
      (offset := 0) (len := 39) near_tail_checked_b11_s00
      (check_near_tail_segments_join2446 (xs := pairCoreTerminalBaseBlock11)
        (offset := 39) (len := 41) near_tail_checked_b11_s01
        near_tail_checked_b11_s02))

private theorem near_tail_checked_original_block12 :
    pairCoreTerminalBaseBlock12.all nearTailCheckBoth2446 = true := by
  simpa only [List.drop_zero] using
    (check_near_tail_segments_join2446 (xs := pairCoreTerminalBaseBlock12)
      (offset := 0) (len := 46) near_tail_checked_b12_s00
      (check_near_tail_segments_join2446 (xs := pairCoreTerminalBaseBlock12)
        (offset := 46) (len := 50) near_tail_checked_b12_s01
        near_tail_checked_b12_s02))

private theorem near_tail_checked_original_block13 :
    pairCoreTerminalBaseBlock13.all nearTailCheckBoth2446 = true := by
  simpa only [List.drop_zero] using
    (check_near_tail_segments_join2446 (xs := pairCoreTerminalBaseBlock13)
      (offset := 0) (len := 56) near_tail_checked_b13_s00
      near_tail_checked_b13_s01)

private theorem near_tail_checked_original_block14 :
    pairCoreTerminalBaseBlock14.all nearTailCheckBoth2446 = true := by
  simpa only [List.drop_zero] using
    (check_near_tail_segments_join2446 (xs := pairCoreTerminalBaseBlock14)
      (offset := 0) (len := 63) near_tail_checked_b14_s00
      near_tail_checked_b14_s01)

private theorem near_tail_checked_original_block15 :
    pairCoreTerminalBaseBlock15.all nearTailCheckBoth2446 = true := by
  simpa only [List.drop_zero] using
    (check_near_tail_segments_join2446 (xs := pairCoreTerminalBaseBlock15)
      (offset := 0) (len := 78) near_tail_checked_b15_s00
      near_tail_checked_b15_s01)

private theorem near_tail_checked_original_block16 :
    pairCoreTerminalBaseBlock16.all nearTailCheckBoth2446 = true := by
  simpa only [List.drop_zero] using
    (check_near_tail_segments_join2446 (xs := pairCoreTerminalBaseBlock16)
      (offset := 0) (len := 91) near_tail_checked_b16_s00
      near_tail_checked_b16_s01)

private theorem near_tail_checked_original_block17 :
    pairCoreTerminalBaseBlock17.all nearTailCheckBoth2446 = true := by
  simpa only [List.drop_zero] using
    (check_near_tail_segments_join2446 (xs := pairCoreTerminalBaseBlock17)
      (offset := 0) (len := 112) near_tail_checked_b17_s00
      near_tail_checked_b17_s01)

private theorem near_tail_checked_original_block18 :
    pairCoreTerminalBaseBlock18.all nearTailCheckBoth2446 = true := by
  exact near_tail_checked_b18_s00

private theorem near_tail_checked_original_block19 :
    pairCoreTerminalBaseBlock19.all nearTailCheckBoth2446 = true := by
  simpa only [List.drop_zero] using
    (check_near_tail_segments_join2446 (xs := pairCoreTerminalBaseBlock19)
      (offset := 0) (len := 162) near_tail_checked_b19_s00
      near_tail_checked_b19_s01)

private theorem near_tail_checked_original_block20 :
    pairCoreTerminalBaseBlock20.all nearTailCheckBoth2446 = true := by
  exact near_tail_checked_b20_s00

private theorem near_tail_checked_original_block21 :
    pairCoreTerminalBaseBlock21.all nearTailCheckBoth2446 = true := by
  exact near_tail_checked_b21_s00

private theorem near_tail_checked_original_block22 :
    pairCoreTerminalBaseBlock22.all nearTailCheckBoth2446 = true := by
  exact near_tail_checked_b22_s00

private theorem near_tail_checked_original_block23 :
    pairCoreTerminalBaseBlock23.all nearTailCheckBoth2446 = true := by
  exact near_tail_checked_b23_s00

private theorem near_tail_checked_original_block24 :
    pairCoreTerminalBaseBlock24.all nearTailCheckBoth2446 = true := by
  exact near_tail_checked_b24_s00

private theorem near_tail_checked_original_block25 :
    pairCoreTerminalBaseBlock25.all nearTailCheckBoth2446 = true := by
  exact near_tail_checked_b25_s00

private theorem near_tail_checked_original_block26 :
    pairCoreTerminalBaseBlock26.all nearTailCheckBoth2446 = true := by
  exact near_tail_checked_b26_s00

private theorem near_tail_checked_original_block27 :
    pairCoreTerminalBaseBlock27.all nearTailCheckBoth2446 = true := by
  exact near_tail_checked_b27_s00

private theorem near_tail_checked_original_block28 :
    pairCoreTerminalBaseBlock28.all nearTailCheckBoth2446 = true := by
  exact near_tail_checked_b28_s00

private theorem near_tail_checked_original_block29 :
    pairCoreTerminalBaseBlock29.all nearTailCheckBoth2446 = true := by
  exact near_tail_checked_b29_s00

private theorem near_tail_checked_original_block30 :
    pairCoreTerminalBaseBlock30.all nearTailCheckBoth2446 = true := by
  exact near_tail_checked_b30_s00

private theorem near_tail_checked_original_block31 :
    pairCoreTerminalBaseBlock31.all nearTailCheckBoth2446 = true := by
  exact near_tail_checked_b31_s00

private theorem near_tail_checked_original_block32 :
    pairCoreTerminalBaseBlock32.all nearTailCheckBoth2446 = true := by
  exact near_tail_checked_b32_s00

private theorem near_tail_checked_original_block33 :
    pairCoreTerminalBaseBlock33.all nearTailCheckBoth2446 = true := by
  exact near_tail_checked_b33_s00

private theorem near_tail_checked_original_block34 :
    pairCoreTerminalBaseBlock34.all nearTailCheckBoth2446 = true := by
  exact near_tail_checked_b34_s00

private theorem near_tail_checked_original_block35 :
    pairCoreTerminalBaseBlock35.all nearTailCheckBoth2446 = true := by
  exact near_tail_checked_b35_s00

private theorem near_tail_checked_original_block36 :
    pairCoreTerminalBaseBlock36.all nearTailCheckBoth2446 = true := by
  exact near_tail_checked_b36_s00

private theorem near_tail_checked_original_block37 :
    pairCoreTerminalBaseBlock37.all nearTailCheckBoth2446 = true := by
  exact near_tail_checked_b37_s00

private theorem near_tail_checked_original_block38 :
    pairCoreTerminalBaseBlock38.all nearTailCheckBoth2446 = true := by
  exact near_tail_checked_b38_s00

private theorem near_tail_checked_original_block39 :
    pairCoreTerminalBaseBlock39.all nearTailCheckBoth2446 = true := by
  exact near_tail_checked_b39_s00

private theorem near_tail_checked_original_block40 :
    pairCoreTerminalBaseBlock40.all nearTailCheckBoth2446 = true := by
  exact near_tail_checked_b40_s00

private theorem near_tail_checked_original_block41 :
    pairCoreTerminalBaseBlock41.all nearTailCheckBoth2446 = true := by
  exact near_tail_checked_b41_s00

private theorem near_tail_checked_original_block42 :
    pairCoreTerminalBaseBlock42.all nearTailCheckBoth2446 = true := by
  exact near_tail_checked_b42_s00

private theorem near_tail_checked_original_block43 :
    pairCoreTerminalBaseBlock43.all nearTailCheckBoth2446 = true := by
  exact near_tail_checked_b43_s00

private theorem near_tail_checked_original_block44 :
    pairCoreTerminalBaseBlock44.all nearTailCheckBoth2446 = true := by
  exact near_tail_checked_b44_s00

private theorem near_tail_checked_original_block45 :
    pairCoreTerminalBaseBlock45.all nearTailCheckBoth2446 = true := by
  exact near_tail_checked_b45_s00

private theorem near_tail_checked_original_block46 :
    pairCoreTerminalBaseBlock46.all nearTailCheckBoth2446 = true := by
  exact near_tail_checked_b46_s00

private theorem near_tail_checked_original_block47 :
    pairCoreTerminalBaseBlock47.all nearTailCheckBoth2446 = true := by
  exact near_tail_checked_b47_s00

private theorem near_tail_checked_original_block48 :
    pairCoreTerminalBaseBlock48.all nearTailCheckBoth2446 = true := by
  exact near_tail_checked_b48_s00

private theorem near_tail_checked_original_block49 :
    pairCoreTerminalBaseBlock49.all nearTailCheckBoth2446 = true := by
  exact near_tail_checked_b49_s00

private theorem near_tail_checked_original_block50 :
    pairCoreTerminalBaseBlock50.all nearTailCheckBoth2446 = true := by
  exact near_tail_checked_b50_s00

private theorem near_tail_checked_original_block51 :
    pairCoreTerminalBaseBlock51.all nearTailCheckBoth2446 = true := by
  simpa only [List.drop_zero] using
    (check_near_tail_segments_join2446 (xs := pairCoreTerminalBaseBlock51)
      (offset := 0) (len := 160) near_tail_checked_b51_s00
      near_tail_checked_b51_s01)

private theorem near_tail_checked_original_block52 :
    pairCoreTerminalBaseBlock52.all nearTailCheckBoth2446 = true := by
  simpa only [List.drop_zero] using
    (check_near_tail_segments_join2446 (xs := pairCoreTerminalBaseBlock52)
      (offset := 0) (len := 152) near_tail_checked_b52_s00
      near_tail_checked_b52_s01)

private theorem near_tail_checked_original_block53 :
    pairCoreTerminalBaseBlock53.all nearTailCheckBoth2446 = true := by
  simpa only [List.drop_zero] using
    (check_near_tail_segments_join2446 (xs := pairCoreTerminalBaseBlock53)
      (offset := 0) (len := 169) near_tail_checked_b53_s00
      near_tail_checked_b53_s01)

private theorem near_tail_checked_original_block54 :
    pairCoreTerminalBaseBlock54.all nearTailCheckBoth2446 = true := by
  exact near_tail_checked_b54_s00

private theorem near_tail_checked_original_block55 :
    pairCoreTerminalBaseBlock55.all nearTailCheckBoth2446 = true := by
  exact near_tail_checked_b55_s00

private theorem near_tail_checked_original_block56 :
    pairCoreTerminalBaseBlock56.all nearTailCheckBoth2446 = true := by
  exact near_tail_checked_b56_s00

private theorem near_tail_checked_original_block57 :
    pairCoreTerminalBaseBlock57.all nearTailCheckBoth2446 = true := by
  exact near_tail_checked_b57_s00

private theorem near_tail_checked_original_block58 :
    pairCoreTerminalBaseBlock58.all nearTailCheckBoth2446 = true := by
  exact near_tail_checked_b58_s00

private theorem near_tail_checked_original_block59 :
    pairCoreTerminalBaseBlock59.all nearTailCheckBoth2446 = true := by
  exact near_tail_checked_b59_s00

private theorem near_tail_checked_original_block60 :
    pairCoreTerminalBaseBlock60.all nearTailCheckBoth2446 = true := by
  exact near_tail_checked_b60_s00

private theorem near_tail_checked_original_block61 :
    pairCoreTerminalBaseBlock61.all nearTailCheckBoth2446 = true := by
  exact near_tail_checked_b61_s00

private theorem near_tail_checked_original_block62 :
    pairCoreTerminalBaseBlock62.all nearTailCheckBoth2446 = true := by
  exact near_tail_checked_b62_s00

private theorem near_tail_checked_original_block63 :
    pairCoreTerminalBaseBlock63.all nearTailCheckBoth2446 = true := by
  exact near_tail_checked_b63_s00

private theorem near_tail_checked_original_block64 :
    pairCoreTerminalBaseBlock64.all nearTailCheckBoth2446 = true := by
  exact near_tail_checked_b64_s00

private theorem near_tail_checked_original_block65 :
    pairCoreTerminalBaseBlock65.all nearTailCheckBoth2446 = true := by
  exact near_tail_checked_b65_s00

private theorem near_tail_checked_original_block66 :
    pairCoreTerminalBaseBlock66.all nearTailCheckBoth2446 = true := by
  exact near_tail_checked_b66_s00

private theorem near_tail_checked_original_block67 :
    pairCoreTerminalBaseBlock67.all nearTailCheckBoth2446 = true := by
  exact near_tail_checked_b67_s00

private theorem near_tail_checked_original_block68 :
    pairCoreTerminalBaseBlock68.all nearTailCheckBoth2446 = true := by
  exact near_tail_checked_b68_s00

private theorem near_tail_checked_original_block69 :
    pairCoreTerminalBaseBlock69.all nearTailCheckBoth2446 = true := by
  exact near_tail_checked_b69_s00

private theorem near_tail_checked_original_block70 :
    pairCoreTerminalBaseBlock70.all nearTailCheckBoth2446 = true := by
  exact near_tail_checked_b70_s00

private theorem near_tail_checked_original_block71 :
    pairCoreTerminalBaseBlock71.all nearTailCheckBoth2446 = true := by
  exact near_tail_checked_b71_s00

private theorem checked_old_block {bases : List ℕ}
    (hBases : bases ∈ pairCoreTerminalBaseBlocks2446) :
    bases.all nearTailCheckBoth2446 = true := by
  simp only [pairCoreTerminalBaseBlocks2446, coreTerminalBlocks, exteriorTerminalBlocks,
    mixedTerminalBlocks, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    or_assoc] at hBases
  rcases hBases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact near_tail_checked_original_block00
  · exact near_tail_checked_original_block01
  · exact near_tail_checked_original_block02
  · exact near_tail_checked_original_block03
  · exact near_tail_checked_original_block04
  · exact near_tail_checked_original_block05
  · exact near_tail_checked_original_block06
  · exact near_tail_checked_original_block07
  · exact near_tail_checked_original_block08
  · exact near_tail_checked_original_block09
  · exact near_tail_checked_original_block10
  · exact near_tail_checked_original_block11
  · exact near_tail_checked_original_block12
  · exact near_tail_checked_original_block13
  · exact near_tail_checked_original_block14
  · exact near_tail_checked_original_block15
  · exact near_tail_checked_original_block16
  · exact near_tail_checked_original_block17
  · exact near_tail_checked_original_block18
  · exact near_tail_checked_original_block19
  · exact near_tail_checked_original_block20
  · exact near_tail_checked_original_block21
  · exact near_tail_checked_original_block22
  · exact near_tail_checked_original_block23
  · exact near_tail_checked_original_block24
  · exact near_tail_checked_original_block25
  · exact near_tail_checked_original_block26
  · exact near_tail_checked_original_block27
  · exact near_tail_checked_original_block28
  · exact near_tail_checked_original_block29
  · exact near_tail_checked_original_block30
  · exact near_tail_checked_original_block31
  · exact near_tail_checked_original_block32
  · exact near_tail_checked_original_block33
  · exact near_tail_checked_original_block34
  · exact near_tail_checked_original_block35
  · exact near_tail_checked_original_block36
  · exact near_tail_checked_original_block37
  · exact near_tail_checked_original_block38
  · exact near_tail_checked_original_block39
  · exact near_tail_checked_original_block40
  · exact near_tail_checked_original_block41
  · exact near_tail_checked_original_block42
  · exact near_tail_checked_original_block43
  · exact near_tail_checked_original_block44
  · exact near_tail_checked_original_block45
  · exact near_tail_checked_original_block46
  · exact near_tail_checked_original_block47
  · exact near_tail_checked_original_block48
  · exact near_tail_checked_original_block49
  · exact near_tail_checked_original_block50
  · exact near_tail_checked_original_block51
  · exact near_tail_checked_original_block52
  · exact near_tail_checked_original_block53
  · exact near_tail_checked_original_block54
  · exact near_tail_checked_original_block55
  · exact near_tail_checked_original_block56
  · exact near_tail_checked_original_block57
  · exact near_tail_checked_original_block58
  · exact near_tail_checked_original_block59
  · exact near_tail_checked_original_block60
  · exact near_tail_checked_original_block61
  · exact near_tail_checked_original_block62
  · exact near_tail_checked_original_block63
  · exact near_tail_checked_original_block64
  · exact near_tail_checked_original_block65
  · exact near_tail_checked_original_block66
  · exact near_tail_checked_original_block67
  · exact near_tail_checked_original_block68
  · exact near_tail_checked_original_block69
  · exact near_tail_checked_original_block70
  · exact near_tail_checked_original_block71

/-- A binary seed cannot supply a prime successor with the covered tail divisor. -/
theorem near_tail_small_binary_seed_not_dvd2446 {t a k A d u : ℕ}
    (hHalf : t = 2657 ∨ t = 2659) (h34 : 34 ≤ a) (h148 : a ≤ 148)
    (hk : k ≤ 33) (hA : A ∈ pairCoreTerminalBases2446)
    (hPart : 11 ^ k * A ≤ 29103830456733703613281250000000000)
    (hD : d = 2 ^ a * (11 ^ k * A) - 1) (hFloor : 25364273089539473407 ≤ d)
    (hMod : d % 3 = 1) (hU : u ∈ nearTailCofactors2446)
    (hBound : d * u ≤ 10 ^ 45 / 2) (hOrder : (d * u) % t = 1) :
    ¬ (2 * d * u - 1) ∣ (1 + 2 ^ (2 * t)) := by
  rw [pair_core_terminal_bases_eq_blocks2446] at hA
  obtain ⟨bases, hBases, hMem⟩ := List.mem_flatten.mp hA
  exact near_tail_small_binary_seed_not_dvd_of_checked_block2446
    (first := nearTailBuckets2657) (second := nearTailBuckets2659)
    (checked_old_block hBases) hHalf h34 h148 hk hMem hPart hD hFloor hMod
    (near_tail_cofactor_index_of_half2446 hHalf hU) hBound hOrder

#print axioms near_tail_small_binary_seed_not_dvd2446

end OMA.Erdos1052Z11NearTailSmallBinarySeedCheck2446
