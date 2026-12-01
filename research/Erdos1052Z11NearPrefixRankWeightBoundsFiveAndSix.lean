import Erdos1052Z11NearSixCatalogData
import Mathlib.NumberTheory.Padics.PadicVal.Basic

namespace OMA.Erdos1052Z11NearPrefixRankWeightBounds

open OMA.Erdos1052Z11NearSixCatalogData
  (nearFivePrimeList nearSixPrimeList near_five_prime_list_subset_six)

private def weightCheck (cap p : ℕ) : Bool :=
  decide ((p + 1) % (2 ^ (cap + 1)) ≠ 0)

private theorem weight_le_of_check {cap p : ℕ} (hCheck : weightCheck cap p = true) :
    padicValNat 2 (p + 1) ≤ cap := by
  by_contra! hHigh
  have hDvd : (2 : ℕ) ^ (cap + 1) ∣ p + 1 :=
    (pow_dvd_pow 2 (Nat.succ_le_of_lt hHigh)).trans pow_padicValNat_dvd
  exact of_decide_eq_true hCheck (Nat.dvd_iff_mod_eq_zero.mp hDvd)

set_option maxRecDepth 20000 in
private theorem near_six_weights_checked : nearSixPrimeList.all (weightCheck 89) = true := by
  decide +kernel

theorem near_six_weight_le_89 {p : ℕ} (hp : p ∈ nearSixPrimeList) :
    padicValNat 2 (p + 1) ≤ 89 :=
  weight_le_of_check (List.all_eq_true.mp near_six_weights_checked p hp)

theorem near_five_weight_le_89 {p : ℕ} (hp : p ∈ nearFivePrimeList) :
    padicValNat 2 (p + 1) ≤ 89 :=
  near_six_weight_le_89 (near_five_prime_list_subset_six p hp)

#print axioms near_five_weight_le_89
#print axioms near_six_weight_le_89

end OMA.Erdos1052Z11NearPrefixRankWeightBounds
