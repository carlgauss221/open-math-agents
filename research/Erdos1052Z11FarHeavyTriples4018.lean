import Erdos1052Z11HighSmallExteriorCatalogKernel
import Mathlib.Data.Finset.Powerset

namespace OMA.Erdos1052Z11FarHeavyTriples4018

open scoped BigOperators
open OMA.Erdos1052Z11HighSmallExteriorCatalog (highSmallExteriorCatalog)

set_option maxRecDepth 12000
set_option maxHeartbeats 6000000

/-- The catalogued exteriors with binary successor weight at least 108. -/
def farHeavyNine4018 : Finset ℕ :=
  {20104573436246852577670081786740211711,
    152040836611616822618629993512222851071,
    170141183460469231731687303715884105727,
    935776509032580774524280170437362581503,
    3344898405455570097609859857268902723583,
    239558786312340678278215723631964820865023,
    1811663321487076379479006409966733957791743,
    103611573007391739343563018938761530765737983,
    337298771127775675015727738873806467777953791}

private theorem far_heavy_nine4018_eq_filter :
    farHeavyNine4018 =
      highSmallExteriorCatalog.toFinset.filter (fun p => 108 ≤ padicValNat 2 (p + 1)) := by
  decide +kernel

theorem high_small_mem_far_heavy_nine4018 {p : ℕ}
    (hp : p ∈ highSmallExteriorCatalog) (hw : 108 ≤ padicValNat 2 (p + 1)) :
    p ∈ farHeavyNine4018 := by
  rw [far_heavy_nine4018_eq_filter]
  exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hp, hw⟩

theorem far_heavy_nine4018_card : farHeavyNine4018.card = 9 := by
  decide +kernel

/-- Every successor in this catalog is a product of powers of two and eleven. -/
theorem far_heavy_nine4018_pure_shape {p : ℕ} (hp : p ∈ farHeavyNine4018) :
    p + 1 = 2 ^ padicValNat 2 (p + 1) * 11 ^ padicValNat 11 (p + 1) :=
  (by decide +kernel : ∀ p ∈ farHeavyNine4018,
    p + 1 = 2 ^ padicValNat 2 (p + 1) * 11 ^ padicValNat 11 (p + 1)) p hp

/-- Three-element subsets whose combined binary successor weight reaches the cutoff. -/
def farHeavyTriples4018 (lo : ℕ) : Finset (Finset ℕ) :=
  (farHeavyNine4018.powersetCard 3).filter (fun S => lo ≤ ∑ p ∈ S, padicValNat 2 (p + 1))

theorem far_heavy_triples4018_card :
    (farHeavyTriples4018 383).card = 24 ∧ (farHeavyTriples4018 387).card = 17 := by
  decide +kernel

#print axioms high_small_mem_far_heavy_nine4018
#print axioms far_heavy_nine4018_card
#print axioms far_heavy_nine4018_pure_shape
#print axioms far_heavy_triples4018_card

end OMA.Erdos1052Z11FarHeavyTriples4018
