import Erdos1052Z11NearElevenWidePrimeCount00
import Erdos1052Z11NearElevenWidePrimeCount01
import Erdos1052Z11NearElevenWidePrimeCount02
import Erdos1052Z11NearElevenWidePrimeCount03
import Erdos1052Z11NearElevenWidePrimeCount04
import Erdos1052Z11NearElevenWidePrimeCount05
import Erdos1052Z11NearElevenWidePrimeCount06
import Erdos1052Z11NearElevenWidePrimeCount07
import Erdos1052Z11NearElevenWidePrimeCount08

namespace OMA.Erdos1052Z11NearElevenWidePrimeCounts

open OMA.Erdos1052Z11NearElevenWidePrimeIndexCheck (nearElevenWidePrimeRange)

set_option Elab.async false
set_option maxRecDepth 17000
set_option maxHeartbeats 15000000

private theorem eleven_wide_prime_totalLeftLeft : (nearElevenWidePrimeRange 191 54600).length = 5532 :=
  wide_prime_count_join (start := 191) (left := 27300) (right := 27300)
    (middle := 27491) (length := 54600) (countL := 2962) (countR := 2570)
    (count := 5532) rfl rfl rfl eleven_wide_prime_count_00 eleven_wide_prime_count_01

private theorem eleven_wide_prime_totalLeftRight : (nearElevenWidePrimeRange 54791 54600).length = 4825 :=
  wide_prime_count_join (start := 54791) (left := 27300) (right := 27300)
    (middle := 82091) (length := 54600) (countL := 2454) (countR := 2371)
    (count := 4825) rfl rfl rfl eleven_wide_prime_count_02 eleven_wide_prime_count_03

private theorem eleven_wide_prime_totalLeft : (nearElevenWidePrimeRange 191 109200).length = 10357 :=
  wide_prime_count_join (start := 191) (left := 54600) (right := 54600)
    (middle := 54791) (length := 109200) (countL := 5532) (countR := 4825)
    (count := 10357) rfl rfl rfl eleven_wide_prime_totalLeftLeft eleven_wide_prime_totalLeftRight

private theorem eleven_wide_prime_totalRightLeft : (nearElevenWidePrimeRange 109391 54600).length = 4614 :=
  wide_prime_count_join (start := 109391) (left := 27300) (right := 27300)
    (middle := 136691) (length := 54600) (countL := 2331) (countR := 2283)
    (count := 4614) rfl rfl rfl eleven_wide_prime_count_04 eleven_wide_prime_count_05

private theorem eleven_wide_prime_totalRightRightRight : (nearElevenWidePrimeRange 191291 54527).length = 4430 :=
  wide_prime_count_join (start := 191291) (left := 27300) (right := 27227)
    (middle := 218591) (length := 54527) (countL := 2221) (countR := 2209)
    (count := 4430) rfl rfl rfl eleven_wide_prime_count_07 eleven_wide_prime_count_08

private theorem eleven_wide_prime_totalRightRight : (nearElevenWidePrimeRange 163991 81827).length = 6685 :=
  wide_prime_count_join (start := 163991) (left := 27300) (right := 54527)
    (middle := 191291) (length := 81827) (countL := 2255) (countR := 4430)
    (count := 6685) rfl rfl rfl eleven_wide_prime_count_06 eleven_wide_prime_totalRightRightRight

private theorem eleven_wide_prime_totalRight : (nearElevenWidePrimeRange 109391 136427).length = 11299 :=
  wide_prime_count_join (start := 109391) (left := 54600) (right := 81827)
    (middle := 163991) (length := 136427) (countL := 4614) (countR := 6685)
    (count := 11299) rfl rfl rfl eleven_wide_prime_totalRightLeft eleven_wide_prime_totalRightRight

theorem eleven_wide_prime_total : (nearElevenWidePrimeRange 191 245627).length = 21656 :=
  wide_prime_count_join (start := 191) (left := 109200) (right := 136427)
    (middle := 109391) (length := 245627) (countL := 10357) (countR := 11299)
    (count := 21656) rfl rfl rfl eleven_wide_prime_totalLeft eleven_wide_prime_totalRight

#print axioms eleven_wide_prime_total

end OMA.Erdos1052Z11NearElevenWidePrimeCounts
