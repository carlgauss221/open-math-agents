import Erdos1052Z11FarNineCatalogData
import Erdos1052Z11FarSmallBinaryCoreOrderArithmetic
import Batteries.Tactic.OpenPrivate
import Mathlib.Data.Finset.Powerset

namespace OMA.Erdos1052Z11FarSmallBinaryOneExteriorChecks

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11FarNineCatalogData (farNinePrimeTree farNinePrimeList farTwoFreeMultiplierList)
open OMA.Erdos1052Z11FarSmallBinaryCoreOrderArithmetic (smallCoreListCheck)
open OMA.Erdos1052Z11NearExactTenSeedCore (CoreTree)
open private free from Erdos1052Z11Core45FarSieveData

set_option maxRecDepth 16000
set_option maxHeartbeats 8500000

private def twoFreeCovered (b : ℕ) : Prop :=
    ∀ k ∈ Finset.range 3, ∀ F ∈ (free b).powersetCard k,
      (∏ d ∈ F, d) ∈ farTwoFreeMultiplierList

private theorem first_two_free_covered : twoFreeCovered 57541523965341613 := by
  unfold twoFreeCovered
  decide +kernel

private theorem second_two_free_covered : twoFreeCovered 57541523968855453 := by
  unfold twoFreeCovered
  decide +kernel

/-- Every product of at most two free factors of either far core occurs in the common list. -/
theorem far_two_free_multiplier_mem {b : ℕ} {F : Finset ℕ}
    (hb : b ∈ partners) (hF : F ⊆ free b) (hCard : F.card ≤ 2) :
    (∏ d ∈ F, d) ∈ farTwoFreeMultiplierList := by
  have hbCases : ∀ d ∈ partners, d = 57541523965341613 ∨ d = 57541523968855453 := by
    decide +kernel
  have hChecked : twoFreeCovered b := by
    rcases hbCases b hb with rfl | rfl
    · exact first_two_free_covered
    · exact second_two_free_covered
  exact hChecked F.card (Finset.mem_range.mpr (by omega))
    F (Finset.mem_powersetCard.mpr ⟨hF, rfl⟩)

def oneExteriorProducts (d : ℕ) : List ℕ :=
  farTwoFreeMultiplierList.filterMap fun M =>
    let p := d * M
    if 2 * p ≤ 10 ^ 45 then some p else none

theorem mem_oneExteriorProducts {d M : ℕ} (hM : M ∈ farTwoFreeMultiplierList)
    (hBound : 2 * (d * M) ≤ 10 ^ 45) : d * M ∈ oneExteriorProducts d := by
  apply List.mem_filterMap.mpr
  exact ⟨M, hM, if_pos hBound⟩

def oneExteriorParentsCheck (ds : List ℕ) : Bool :=
  ds.all fun d => smallCoreListCheck (oneExteriorProducts d)

private def parentBlocks : ℕ → CoreTree → List (List ℕ)
  | 0, tree => [tree.toList]
  | _ + 1, .leaf ds => [ds]
  | n + 1, .branch _ _ left right => parentBlocks n left ++ parentBlocks n right

private theorem flatten_parentBlocks (n : ℕ) (tree : CoreTree) :
    (parentBlocks n tree).flatten = tree.toList := by
  induction n generalizing tree with
  | zero => simp [parentBlocks]
  | succ n ih =>
    cases tree <;> simp [parentBlocks, CoreTree.toList, ih]

def oneExteriorParentBlocks : List (List ℕ) := parentBlocks 5 farNinePrimeTree

theorem flatten_oneExteriorParentBlocks :
    oneExteriorParentBlocks.flatten = farNinePrimeList :=
  flatten_parentBlocks 5 farNinePrimeTree

theorem length_oneExteriorParentBlocks :
    oneExteriorParentBlocks.length = 32 := by
  decide +kernel

#print axioms far_two_free_multiplier_mem

end OMA.Erdos1052Z11FarSmallBinaryOneExteriorChecks
