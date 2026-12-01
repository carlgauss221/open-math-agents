import Erdos1052Z11NearLastSmallLowPowersSupport
import Erdos1052Z11NearExactTenSeedCoreTree

namespace OMA.Erdos1052Z11NearLastSmallTreeCoverage

open OMA.Erdos1052Z11NearLastSmallFastSeedCheck (fast_last_small_seed_check_eq)
open OMA.Erdos1052Z11NearLastSmallLowPowersSupport (checkLowMultiplier)
open OMA.Erdos1052Z11NearLastSmallCoreMultipliers (nearLastSmallMultipliersAtPower)
open OMA.Erdos1052Z11NearLastSmallSeedRowCheck (nearLastSmallSeedRows)

/-- It suffices to check any list covering the core multipliers. -/
theorem last_small_rows_of_membership {b c j : ℕ} {xs : List ℕ}
    (hCoverage : ∀ m ∈ nearLastSmallMultipliersAtPower b c j, m ∈ xs)
    (hChecked : xs.all checkLowMultiplier = true) : nearLastSmallSeedRows b c j = true := by
  apply List.all_eq_true.mpr
  intro m hm
  have hResult := List.all_eq_true.mp hChecked m (hCoverage m hm)
  apply List.all_eq_true.mpr
  intro d hd
  exact fast_last_small_seed_check_eq _ ▸ List.all_eq_true.mp hResult d hd

end OMA.Erdos1052Z11NearLastSmallTreeCoverage
