import Erdos1052Z11NearExactTwelveEighthBroadCatalogChecks
import Erdos1052Z11NearExactTwelveEighthBroadCatalogOmittedData
import Erdos1052Z11NearExactTwelveEighthBroadCatalogSharedData

namespace OMA.Erdos1052Z11NearExactTwelveEighthBroadCatalog

open OMA.Erdos1052Z11NearExactTenSeedCore (CoreTree)
open OMA.Erdos1052Z11NearExactTwelveBeforeEighth (beforeEighthList)
open OMA.Erdos1052Z11NearExactTwelveEighthSeedSupport
  (eighthSeedCap eighthSeedCoreMultiplierList eighthSeedMixedFactorList)

/-- A common row is checked once for all profiles that can use its multiplier. -/
def wProfileTree : ℕ → CoreTree
  | 0 => firstNearWTree
  | 1 => firstFartherWTree
  | 2 => secondNearWTree
  | 3 => secondFartherWTree
  | _ => .leaf []

def wSharedRowCheck (aMax jCount : ℕ) (row : ℕ × ℕ) : Bool :=
  (wRawRow aMax jCount row.1).all fun x => wOmittedTree.contains x ||
    (List.range 4).all (fun i => !row.2.testBit i || (wProfileTree i).contains x)

def wRowsForProfile (rows : List (ℕ × ℕ)) (i : ℕ) : List ℕ :=
  (rows.filter (fun row => row.2.testBit i)).map Prod.fst

def wMixedMultipliers (b c : ℕ) : List ℕ :=
  (beforeEighthList b c).flatMap fun d =>
    (eighthSeedMixedFactorList b c).filterMap fun f =>
      if 2 * (d * f) ≤ eighthSeedCap then some (d * f) else none

theorem w_row_check_of_shared {rows : List (ℕ × ℕ)} {i aMax jCount d : ℕ}
    (hi : i < 4) (hd : d ∈ wRowsForProfile rows i)
    (hAll : rows.all (wSharedRowCheck aMax jCount) = true) :
    wRowCheck wOmittedTree.contains (wProfileTree i) aMax jCount d = true := by
  unfold wRowsForProfile at hd
  obtain ⟨⟨d',mask⟩,hRow,hEq⟩ := List.mem_map.mp hd
  obtain ⟨hProfileRow,hBit⟩ := List.mem_filter.mp hRow
  change d' = d at hEq
  subst d'
  change mask.testBit i = true at hBit
  apply List.all_eq_true.mpr
  intro x hx
  have hCheck := List.all_eq_true.mp hAll (d,mask) hProfileRow
  change (wRawRow aMax jCount d).all _ = true at hCheck
  have hAt := List.all_eq_true.mp hCheck x hx
  simp only [Bool.or_eq_true] at hAt ⊢
  rcases hAt with hOmitted | hProfiles
  · exact Or.inr hOmitted
  · have hTree := List.all_eq_true.mp hProfiles i (List.mem_range.mpr hi)
    simpa only [hBit, Bool.not_true, Bool.false_or] using Or.inl hTree

theorem w_shared_all_of_slice {xs : List (ℕ × ℕ)} {test : ℕ × ℕ → Bool} {i k : ℕ}
    (hChunk : ((xs.drop i).take k).all test = true)
    (hRest : (xs.drop (i+k)).all test = true) :
    (xs.drop i).all test = true := by
  calc
    _ = (((xs.drop i).take k) ++ (xs.drop i).drop k).all test := by rw [List.take_append_drop]
    _ = true := by simp only [List.all_append, hChunk, List.drop_drop, hRest, Bool.and_self]

end OMA.Erdos1052Z11NearExactTwelveEighthBroadCatalog
