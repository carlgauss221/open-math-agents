import Erdos1052Z11NearOneParentCompositeElevenRowsData
import Erdos1052Z11NearOneParentPrimeSeedWheel
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearOneParentPrimeSeedRowsData

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open OMA.Erdos1052Z11NearLastSmallCoreMultipliers (nearLastSmallMultipliersAtPower)
open OMA.Erdos1052Z11NearLastSmallParentProducts (lastSmallParentList)
open OMA.Erdos1052Z11NearPrimeSeedsCheck (nearPrimeSeedsCheckWithFuel)
open OMA.Erdos1052Z11NearOneParentPrimeSeedWheel (oneParentPrimeSeedWheel)
open OMA.Erdos1052Z11NearOneParentCompositeElevenRowsData (oneParentCompositeElevenMultipliers)
open private parentsUpTo mem_parents_up_to from Erdos1052Z11NearLastSmallParentProducts
open private profileMultipliers mem_profile_multipliers from Erdos1052Z11NearOneParentCompositeElevenRowsData

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 12000000

/-- Catalogued parents within the size bound whose candidate passes the small divisor filter. -/
def oneParentPrimeSeedActiveParents (m : ℕ) : List ℕ :=
  (parentsUpTo ((10 ^ 45 - 35) / m)).filter fun p =>
    let x := m * p - 1
    decide (x % 4 = 1 ∧ Nat.gcd x oneParentPrimeSeedWheel = 1)

def oneParentPrimeSeedMultiplierCheck (m : ℕ) : Bool :=
  (oneParentPrimeSeedActiveParents m).all fun p => nearPrimeSeedsCheckWithFuel 90 (m * p - 1)

def oneParentPrimeSeedRow (j : ℕ) : Bool :=
  (oneParentCompositeElevenMultipliers j).all oneParentPrimeSeedMultiplierCheck

/-- Every fitting pair passes the checked row if its successor candidate is coprime to the wheel. -/
theorem one_parent_prime_seed_check_of_row {b c j m p : ℕ}
    (hRow : oneParentPrimeSeedRow j = true) (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hmPos : 0 < m) (hm : m ∈ nearLastSmallMultipliersAtPower b c j)
    (hp : p ∈ lastSmallParentList) (hpLo : 25364273089539473407 ≤ p)
    (hFit : m * p ≤ 10 ^ 45 - 35)
    (hWheel : Nat.gcd (m * p - 1) oneParentPrimeSeedWheel = 1) :
    nearPrimeSeedsCheckWithFuel 90 (m * p - 1) = true := by
  by_cases hMod : (m * p - 1) % 4 = 1
  · have hmFit : m * 25364273089539473407 ≤ 10 ^ 45 - 35 :=
      (Nat.mul_le_mul_left m hpLo).trans hFit
    have hmRow : m ∈ oneParentCompositeElevenMultipliers j :=
      List.mem_eraseDups.mpr
        (List.mem_filter.mpr ⟨mem_profile_multipliers hb hc hm, decide_eq_true hmFit⟩)
    have hpFit : p ≤ (10 ^ 45 - 35) / m :=
      (Nat.le_div_iff_mul_le hmPos).mpr (by rwa [Nat.mul_comm p m])
    have hpActive : p ∈ oneParentPrimeSeedActiveParents m :=
      List.mem_filter.mpr ⟨mem_parents_up_to hp hpFit, decide_eq_true ⟨hMod,hWheel⟩⟩
    have hChecked : oneParentPrimeSeedMultiplierCheck m = true := List.all_eq_true.mp hRow m hmRow
    exact List.all_eq_true.mp hChecked p hpActive
  · exact if_neg hMod

#print axioms one_parent_prime_seed_check_of_row

end OMA.Erdos1052Z11NearOneParentPrimeSeedRowsData
