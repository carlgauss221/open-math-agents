import Erdos1052Z11HighSmallExteriorCatalogKernel

namespace OMA.Erdos1052Z11Core45SmallSeedHeavyLinkAt2362

open OMA.Erdos1052Z11HighSmallExteriorCatalog (highSmallExteriorCatalog)
open OMA.Erdos1052Z11HighSmallExteriorShape (highSmallCoreMultipliers)

set_option maxRecDepth 22000
set_option maxHeartbeats 15000000
set_option exponentiation.threshold 512

def smallSeedHalfIndicesAt2362 : List ℕ := [2657, 2659, 1181]

private def highSmallLinkOrderCheck (p : ℕ) : Bool :=
  (List.range 17).all fun j => highSmallCoreMultipliers.all fun g =>
    let x := 2 * 11 ^ j * p * g - 1
    if x < 10 ^ 45 then
      smallSeedHalfIndicesAt2362.all fun t => decide ((x - 1) % (4 * t) ≠ 0)
    else true

private theorem high_small_link_orders_checked :
    highSmallExteriorCatalog.all highSmallLinkOrderCheck = true := by
  decide +kernel

/-- Every link in the finite catalogue below the small-exterior cutoff
fails the order condition for each of the three seed half-indices. -/
theorem small_seed_heavy_link_order_excluded_at_2362 {p j g x t : ℕ}
    (hp : p ∈ highSmallExteriorCatalog) (hj : j < 17) (hg : g ∈ highSmallCoreMultipliers)
    (ht : t ∈ smallSeedHalfIndicesAt2362)
    (hx : x + 1 = 2 * 11 ^ j * p * g) (hxHi : x < 10 ^ 45) :
    ¬ 4 * t ∣ x - 1 := by
  have hAtP := List.all_eq_true.mp high_small_link_orders_checked p hp
  unfold highSmallLinkOrderCheck at hAtP
  have hAtJ := List.all_eq_true.mp hAtP j (List.mem_range.mpr hj)
  have hAtG := List.all_eq_true.mp hAtJ g hg
  let y := 2 * 11 ^ j * p * g - 1
  have hy : y = x := by dsimp only [y]; omega
  change (if y < 10 ^ 45 then
      smallSeedHalfIndicesAt2362.all (fun t => decide ((y - 1) % (4 * t) ≠ 0))
    else true) = true at hAtG
  rw [hy, if_pos hxHi] at hAtG
  have hResidue := of_decide_eq_true (List.all_eq_true.mp hAtG t ht)
  exact fun hOrder => hResidue (Nat.dvd_iff_mod_eq_zero.mp hOrder)

#print axioms high_small_link_orders_checked
#print axioms small_seed_heavy_link_order_excluded_at_2362

end OMA.Erdos1052Z11Core45SmallSeedHeavyLinkAt2362
