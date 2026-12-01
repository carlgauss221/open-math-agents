import Erdos1052Z11EarlyNearSeedPrefixExclusion
import Erdos1052Z11FarNineCatalogData
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11EarlyFarSeedPrefixExclusion

open OMA.Erdos1052Z11FarNineCatalogData (farNinePrimeTree farNinePrimeList)
open OMA.Erdos1052Z11PrimeBinarySeedOrder (four_mul_index_dvd_prime_sub_one_of_binary_seed)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open private earlySeedTreeCheck earlySeedCell early_cell_of_tree early_eleven_quotient_mem
  earlyBinaryIndices early_binary_indices_eq early_binary_indices_prime_odd earlyBinaryCell
  from Erdos1052Z11EarlyNearSeedPrefixExclusion

set_option maxRecDepth 24000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 10000

private theorem early_far_tree_checked : earlySeedTreeCheck farNinePrimeTree = true := by
  decide +kernel

private theorem far_cell_of_catalog {p : ℕ} (hCat : p ∈ farNinePrimeList) :
    earlySeedCell p = true :=
  early_cell_of_tree early_far_tree_checked hCat

/-- No entry of the far prefix catalog divides any of the five normalized
eleven seeds from the first exponent window. -/
theorem early_far_prime_not_dvd_eleven {e p : ℕ}
    (hCat : p ∈ farNinePrimeList)
    (he : e ∈ ({838, 842, 898, 914, 1006} : Finset ℕ)) :
    ¬ p ∣ (1 + 11 ^ e) / 122 := by
  have hCell := far_cell_of_catalog hCat
  have hQuotients := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hCell).1).2
  have hNonzero := List.all_eq_true.mp hQuotients ((1 + 11 ^ e) / 122) (early_eleven_quotient_mem he)
  exact fun hDvd => (of_decide_eq_true hNonzero) (Nat.dvd_iff_mod_eq_zero.mp hDvd)

/-- A prime in the far prefix catalog cannot divide the normalized binary
seed at any of the eleven early half-indices. -/
theorem early_far_prime_not_dvd_binary {p s : ℕ}
    (hCat : p ∈ farNinePrimeList)
    (hs : s ∈ ({2557, 2591, 2657, 2659, 2897, 2971, 3011, 3041, 3083, 3217, 3251} : Finset ℕ))
    (hpPrime : p.Prime) : ¬ p ∣ (2 ^ (2 * s) + 1) / 5 := by
  have hsList : s ∈ earlyBinaryIndices := List.mem_toFinset.mp (early_binary_indices_eq.symm ▸ hs)
  obtain ⟨hsPrime, hsOdd⟩ := early_binary_indices_prime_odd s hsList
  have hCell := far_cell_of_catalog hCat
  have hpLo : 5 < p := of_decide_eq_true
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hCell).1).1
  have hBinary := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hCell).2 s hsList
  have hm4 : (2 * s) % 4 = 2 := by
    have hOdd := Nat.odd_iff.mp hsOdd
    omega
  intro hDvd
  have hRaw := hDvd.trans (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4))
  have hOrder := Nat.dvd_iff_mod_eq_zero.mp
    (four_mul_index_dvd_prime_sub_one_of_binary_seed hpPrime hpLo hsPrime hsOdd hRaw)
  rw [earlyBinaryCell, if_pos hOrder] at hBinary
  exact (of_decide_eq_true hBinary) (Nat.dvd_iff_mod_eq_zero.mp hRaw)

#print axioms early_far_prime_not_dvd_eleven
#print axioms early_far_prime_not_dvd_binary

end OMA.Erdos1052Z11EarlyFarSeedPrefixExclusion
