import Erdos1052Z11FarLightSmallSupplierAt2446Coverage

namespace OMA.Erdos1052Z11FarLightSmallSupplierAt2446

open OMA.Erdos1052Z11FarNineCatalogData (farNinePrimeList far_late_prime_catalog_lengths)
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)

set_option maxRecDepth 24000
set_option maxHeartbeats 15000000
set_option exponentiation.threshold 6000

private theorem light_mixed_check_of_slices {b lo n m : ℕ} {xs : List ℕ}
    (hFirst : lightMixedMultiplierCheck b ((xs.drop lo).take n) = true)
    (hRest : lightMixedMultiplierCheck b ((xs.drop (lo + n)).take m) = true) :
    lightMixedMultiplierCheck b ((xs.drop lo).take (n + m)) = true := by
  rw [List.take_add, List.drop_drop]
  exact light_mixed_check_append hFirst hRest

theorem light_second_pure_multiplier_checked :
    lightPureMultiplierCheck 57541523968855453 = true := by
  decide +kernel

private theorem light_second_mixed_slice_00 :
    lightMixedMultiplierCheck 57541523968855453 ((farNinePrimeList.drop 0).take 80) = true := by
  decide +kernel

private theorem light_second_mixed_slice_01 :
    lightMixedMultiplierCheck 57541523968855453 ((farNinePrimeList.drop 80).take 80) = true := by
  decide +kernel

private theorem light_second_mixed_slice_02 :
    lightMixedMultiplierCheck 57541523968855453 ((farNinePrimeList.drop 160).take 80) = true := by
  decide +kernel

private theorem light_second_mixed_slice_03 :
    lightMixedMultiplierCheck 57541523968855453 ((farNinePrimeList.drop 240).take 80) = true := by
  decide +kernel

private theorem light_second_mixed_slice_04 :
    lightMixedMultiplierCheck 57541523968855453 ((farNinePrimeList.drop 320).take 80) = true := by
  decide +kernel

private theorem light_second_mixed_slice_05 :
    lightMixedMultiplierCheck 57541523968855453 ((farNinePrimeList.drop 400).take 80) = true := by
  decide +kernel

private theorem light_second_mixed_slice_06 :
    lightMixedMultiplierCheck 57541523968855453 ((farNinePrimeList.drop 480).take 80) = true := by
  decide +kernel

private theorem light_second_mixed_slice_07 :
    lightMixedMultiplierCheck 57541523968855453 ((farNinePrimeList.drop 560).take 80) = true := by
  decide +kernel

private theorem light_second_mixed_slice_08 :
    lightMixedMultiplierCheck 57541523968855453 ((farNinePrimeList.drop 640).take 80) = true := by
  decide +kernel

private theorem light_second_mixed_slice_09 :
    lightMixedMultiplierCheck 57541523968855453 ((farNinePrimeList.drop 720).take 17) = true := by
  decide +kernel

theorem light_second_mixed_multiplier_checked :
    lightMixedMultiplierCheck 57541523968855453 farNinePrimeList = true := by
  have hSlices : lightMixedMultiplierCheck 57541523968855453 ((farNinePrimeList.drop 0).take 737) = true :=
    light_mixed_check_of_slices light_second_mixed_slice_00 (light_mixed_check_of_slices light_second_mixed_slice_01 (light_mixed_check_of_slices light_second_mixed_slice_02 (light_mixed_check_of_slices light_second_mixed_slice_03 (light_mixed_check_of_slices light_second_mixed_slice_04 (light_mixed_check_of_slices light_second_mixed_slice_05 (light_mixed_check_of_slices light_second_mixed_slice_06 (light_mixed_check_of_slices light_second_mixed_slice_07 (light_mixed_check_of_slices light_second_mixed_slice_08 (light_second_mixed_slice_09)))))))))
  rwa [List.drop_zero, List.take_of_length_le (by rw [far_late_prime_catalog_lengths.2])] at hSlices

end OMA.Erdos1052Z11FarLightSmallSupplierAt2446
