import Erdos1052Z11FarSmallBinaryOneExteriorSupport
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11ThreeFreeMultipliers

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11FarNineCatalogData (farTwoFreeMultiplierList)
open OMA.Erdos1052Z11FarSmallBinaryOneExteriorChecks (far_two_free_multiplier_mem)
open private free from Erdos1052Z11Core45FarSieveData

set_option maxRecDepth 20000
set_option maxHeartbeats 9000000

private def extraTripleProducts : List ℕ :=
    [4182967753219401692829174181, 5099547094445338896491820301, 5099561684408355739403156749,
     6680609848291698127635057073, 6680628961724481737193222577, 8144500273665519901022186617,
     12073562757561010055231133367, 15816848196183380155759787491, 19282664132433560917570074811,
     19282719300736029356420247739]

/-- The common catalogue of products of at most three distinct unused
prime factors of either core below the exterior-prime times free-factor bound. -/
def farThreeFreeMultiplierList : List ℕ :=
  farTwoFreeMultiplierList ++ extraTripleProducts

private def threeCovered (b : ℕ) : Prop :=
  ∀ F ∈ (free b).powersetCard 3, (∏ d ∈ F, d) < 25364273089539473407 * 907039141 →
    (∏ d ∈ F, d) ∈ farThreeFreeMultiplierList

private theorem first_three_covered : threeCovered 57541523965341613 := by
  unfold threeCovered
  decide +kernel

private theorem second_three_covered : threeCovered 57541523968855453 := by
  unfold threeCovered
  decide +kernel

theorem far_three_free_multiplier_mem {b : ℕ} {F : Finset ℕ}
    (hb : b ∈ partners) (hF : F ⊆ free b) (hCard : F.card ≤ 3)
    (hProd : (∏ d ∈ F, d) < 25364273089539473407 * 907039141) :
    (∏ d ∈ F, d) ∈ farThreeFreeMultiplierList := by
  by_cases hTwo : F.card ≤ 2
  · exact List.mem_append.mpr (Or.inl (far_two_free_multiplier_mem hb hF hTwo))
  · have hbCases : ∀ d ∈ partners, d = 57541523965341613 ∨ d = 57541523968855453 := by
      decide +kernel
    have hChecked : threeCovered b := by
      rcases hbCases b hb with rfl | rfl
      · exact first_three_covered
      · exact second_three_covered
    exact hChecked F (Finset.mem_powersetCard.mpr ⟨hF, by omega⟩) hProd

#print axioms far_three_free_multiplier_mem

end OMA.Erdos1052Z11ThreeFreeMultipliers
