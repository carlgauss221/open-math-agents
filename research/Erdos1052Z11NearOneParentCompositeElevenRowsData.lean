import Erdos1052Z11NearCoreOnlyCompositeElevenRows
import Erdos1052Z11NearLastSmallParentProducts
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearOneParentCompositeElevenRowsData

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open OMA.Erdos1052Z11NearLastSmallCoreMultipliers (nearLastSmallMultipliersAtPower)
open OMA.Erdos1052Z11NearLastSmallParentProducts (lastSmallParentList)
open OMA.Erdos1052Z11NearCoreOnlyCompositeElevenRows (coreOnlyCompositeElevenCheck)
open private parentsUpTo mem_parents_up_to from Erdos1052Z11NearLastSmallParentProducts

set_option maxRecDepth 16000
set_option maxHeartbeats 6500000

private def profileMultipliers (j : ℕ) : List ℕ :=
  nearLastSmallMultipliersAtPower 57541523965341613 25364273089539473407 j ++
  nearLastSmallMultipliersAtPower 57541523965341613 40509232342592651263 j ++
  nearLastSmallMultipliersAtPower 57541523968855453 25364273089539473407 j ++
  nearLastSmallMultipliersAtPower 57541523968855453 40509232342592651263 j

/-- Combine the four profile lists and retain the multipliers that fit an exterior parent. -/
def oneParentCompositeElevenMultipliers (j : ℕ) : List ℕ :=
  ((profileMultipliers j).filter
    (fun m => decide (m * 25364273089539473407 ≤ 10 ^ 45 - 35))).eraseDups

/-- Check every catalogued parent within the remaining size for a multiplier. -/
def oneParentCompositeElevenMultiplierCheck (m : ℕ) : Bool :=
  (parentsUpTo ((10 ^ 45 - 35) / m)).all fun p => coreOnlyCompositeElevenCheck (m * p - 1)

def oneParentCompositeElevenRow (j : ℕ) : Bool :=
  (oneParentCompositeElevenMultipliers j).all oneParentCompositeElevenMultiplierCheck

private theorem mem_profile_multipliers {b c j m : ℕ} (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hm : m ∈ nearLastSmallMultipliersAtPower b c j) : m ∈ profileMultipliers j := by
  simp only [partners, closePrimes, Finset.mem_insert, Finset.mem_singleton] at hb hc
  simp only [profileMultipliers, List.mem_append]
  rcases hb with rfl | rfl <;> rcases hc with rfl | rfl
  · exact Or.inl (Or.inl (Or.inl hm))
  · exact Or.inl (Or.inl (Or.inr hm))
  · exact Or.inl (Or.inr hm)
  · exact Or.inr hm

/-- A fitting multiplier and parent are covered by the checked row. -/
theorem one_parent_composite_eleven_check_of_row {b c j m p : ℕ}
    (hRow : oneParentCompositeElevenRow j = true) (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hmPos : 0 < m) (hm : m ∈ nearLastSmallMultipliersAtPower b c j)
    (hp : p ∈ lastSmallParentList) (hpLo : 25364273089539473407 ≤ p)
    (hFit : m * p ≤ 10 ^ 45 - 35) : coreOnlyCompositeElevenCheck (m * p - 1) = true := by
  have hmFit : m * 25364273089539473407 ≤ 10 ^ 45 - 35 :=
    (Nat.mul_le_mul_left m hpLo).trans hFit
  have hmRow : m ∈ oneParentCompositeElevenMultipliers j :=
    List.mem_eraseDups.mpr
      (List.mem_filter.mpr ⟨mem_profile_multipliers hb hc hm, decide_eq_true hmFit⟩)
  have hpFit : p ≤ (10 ^ 45 - 35) / m :=
    (Nat.le_div_iff_mul_le hmPos).mpr (by rwa [Nat.mul_comm p m])
  have hChecked : oneParentCompositeElevenMultiplierCheck m = true :=
    List.all_eq_true.mp hRow m hmRow
  exact List.all_eq_true.mp hChecked p (mem_parents_up_to hp hpFit)

#print axioms one_parent_composite_eleven_check_of_row

end OMA.Erdos1052Z11NearOneParentCompositeElevenRowsData
