import Erdos1052Z11NearLastSmallFastSeedCheck

namespace OMA.Erdos1052Z11NearLastSmallLowPowersSupport

open OMA.Erdos1052Z11NearLastSmallFastSeedCheck
  (fastLastSmallSeedCheck fast_last_small_seed_check_eq)
open OMA.Erdos1052Z11NearLastSmallParentProducts (nearLastSmallParentProducts)
open OMA.Erdos1052Z11NearLastSmallCoreMultipliers (nearLastSmallMultipliersAtPower)
open OMA.Erdos1052Z11NearLastSmallSeedRowCheck (nearLastSmallSeedRows)

def checkLowParent (m d : ℕ) : Bool := fastLastSmallSeedCheck (m * d - 1)

def checkLowMultiplier (m : ℕ) : Bool := (nearLastSmallParentProducts m).all (checkLowParent m)

theorem all_drop_of_slice {α : Type} {l : List α} {f : α → Bool} {i k : ℕ}
    (hFirst : ((l.drop i).take k).all f = true)
    (hRest : (l.drop (i+k)).all f = true) :
    (l.drop i).all f = true := by
  have hDrop : (l.drop i).drop k = l.drop (i + k) := List.drop_drop
  rw [← hDrop] at hRest
  rw [← List.take_append_drop k (l.drop i), List.all_append, hFirst, hRest]
  rfl

theorem low_checked_groups {xss : List (List ℕ)}
    (h : xss.all (fun xs => xs.all checkLowMultiplier) = true) :
    xss.flatten.all checkLowMultiplier = true := by
  apply List.all_eq_true.mpr
  intro m hm
  obtain ⟨xs, hxs, hMem⟩ := List.mem_flatten.mp hm
  exact List.all_eq_true.mp (List.all_eq_true.mp h xs hxs) m hMem

theorem low_rows_of_multipliers {b c j : ℕ} {xs : List ℕ}
    (hCoverage : List.Sublist ((nearLastSmallMultipliersAtPower b c j).mergeSort (· ≤ ·))
      (xs.mergeSort (· ≤ ·)))
    (hChecked : xs.all checkLowMultiplier = true) : nearLastSmallSeedRows b c j = true := by
  apply List.all_eq_true.mpr
  intro m hm
  have hMem : m ∈ xs := List.mem_mergeSort.mp (hCoverage.subset (List.mem_mergeSort.mpr hm))
  have hResult := List.all_eq_true.mp hChecked m hMem
  apply List.all_eq_true.mpr
  intro d hd
  exact fast_last_small_seed_check_eq _ ▸ List.all_eq_true.mp hResult d hd

end OMA.Erdos1052Z11NearLastSmallLowPowersSupport
