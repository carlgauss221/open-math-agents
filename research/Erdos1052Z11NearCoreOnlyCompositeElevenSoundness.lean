import Erdos1052Z11NearCoreOnlyCompositeElevenRows

namespace OMA.Erdos1052Z11NearCoreOnlyCompositeElevenSoundness

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open OMA.Erdos1052Z11CompositeElevenHalfDataAtTwenty (compositeElevenHalfIndicesAtTwenty)
open OMA.Erdos1052Z11NearLastSmallCoreMultipliers (nearLastSmallMultipliersAtPower)
open OMA.Erdos1052Z11ElevenGcdResidueCheck
  (elevenGcdResidueCheck eleven_seed_not_dvd_of_gcd_residue_check)
open OMA.Erdos1052Z11NearCoreOnlyCompositeElevenRows
  (compositeElevenIndexProduct coreOnlySmallDivisors coreOnlyCompositeElevenCheck
    coreOnlyCompositeElevenRow core_only_composite_eleven_row_checked)

set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

private theorem coprime_core_only_wheel {x : ℕ} (hx : x.Prime)
    (hxLo : 25364273089539473407 ≤ x) : Nat.gcd x coreOnlySmallDivisors.prod = 1 := by
  apply hx.coprime_iff_not_dvd.mpr
  intro hDvd
  obtain ⟨d, hd, hxd⟩ := (Prime.dvd_prod_iff hx.prime).mp hDvd
  obtain ⟨hdPos, hdSmall⟩ := (by decide +kernel :
    ∀ d ∈ coreOnlySmallDivisors, 0 < d ∧ d < 25364273089539473407) d hd
  exact hdSmall.not_ge (hxLo.trans (Nat.le_of_dvd hdPos hxd))

private theorem composite_index_product_odd : Odd compositeElevenIndexProduct := by
  decide +kernel

private theorem composite_indices_odd : ∀ t ∈ compositeElevenHalfIndicesAtTwenty, Odd t := by
  decide +kernel

/-- The modular check excludes the eleven seed at every composite index
in the catalog for a prime candidate in the checked interval. -/
theorem not_dvd_composite_eleven_of_checked_candidate {x t : ℕ}
    (hx : x.Prime) (hxLo : 25364273089539473407 ≤ x) (hxHi : x ≤ 10 ^ 45 - 36)
    (ht : t ∈ compositeElevenHalfIndicesAtTwenty) (hCell : coreOnlyCompositeElevenCheck x = true) :
    ¬ x ∣ 1 + 11 ^ (2 * t) := by
  have hWheel := coprime_core_only_wheel hx hxLo
  rw [coreOnlyCompositeElevenCheck,
    if_neg (fun h => h.elim hxLo.not_gt hxHi.not_gt), if_pos hWheel] at hCell
  have htDvd : t ∣ compositeElevenIndexProduct :=
    Finset.dvd_prod_of_mem (fun i : ℕ => i) ht
  have h122 : 122 < x := (by decide : (122 : ℕ) < 25364273089539473407).trans_le hxLo
  exact eleven_seed_not_dvd_of_gcd_residue_check hx h122 composite_index_product_odd
    (composite_indices_odd t ht) htDvd hCell

/-- The checked core-only multipliers exclude every composite eleven half-index
in the twenty-exterior catalog. -/
theorem near_core_only_last_small_not_dvd_composite_eleven {b c j x t : ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes) (hj : j ≤ 42) (hParity : j % 2 = 0)
    (hx : x.Prime) (hxLo : 25364273089539473407 ≤ x) (hxHi : x ≤ 10 ^ 45 - 36)
    (ht : t ∈ compositeElevenHalfIndicesAtTwenty)
    (hMul : x + 1 ∈ nearLastSmallMultipliersAtPower b c j) :
    ¬ x ∣ 1 + 11 ^ (2 * t) := by
  have hRow : coreOnlyCompositeElevenRow b c j = true :=
    core_only_composite_eleven_row_checked hb hc hj hParity
  have hCell := List.all_eq_true.mp hRow (x + 1) hMul
  change coreOnlyCompositeElevenCheck (x + 1 - 1) = true at hCell
  rw [show x + 1 - 1 = x by omega] at hCell
  exact not_dvd_composite_eleven_of_checked_candidate hx hxLo hxHi ht hCell

#print axioms not_dvd_composite_eleven_of_checked_candidate
#print axioms near_core_only_last_small_not_dvd_composite_eleven

end OMA.Erdos1052Z11NearCoreOnlyCompositeElevenSoundness
