import Erdos1052Z11ExteriorCatalogAt4041Kernel
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11ExteriorCatalogAt4041

open OMA.Erdos1052Z11ExteriorCatalog (exteriorGood)
open OMA.Erdos1052Z11ExteriorCatalogAt4041Data
  (exteriorFloor4041 exteriorCap4041 exteriorPrimeCatalog4041 exteriorLinkMultipliers4041)
open private exteriorCatalogCheck from Erdos1052Z11ExteriorCatalogAt4043Common

set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

private theorem links_ge_two_checked : exteriorLinkMultipliers4041.all (fun k => decide (2 ≤ k)) = true := by
  decide +kernel

private theorem exterior_link_check_of_large {d : ℕ} (hLarge : (exteriorCap4041 + 1) / 2 < d) :
    exteriorLinkCheck4041 d = true := by
  have hTwice : exteriorCap4041 + 1 < 2 * d := by
    rw [Nat.mul_comm 2 d]
    exact (Nat.div_lt_iff_lt_mul (by decide)).mp hLarge
  apply List.all_eq_true.mpr
  intro k hk
  have hkLo : 2 ≤ k := of_decide_eq_true (List.all_eq_true.mp links_ge_two_checked k hk)
  have hOutside : exteriorCap4041 < k * d - 1 := by
    have hProduct := Nat.mul_le_mul_right d hkLo
    omega
  have hGood : exteriorGood exteriorFloor4041 exteriorCap4041 (k * d - 1) = false := by
    unfold exteriorGood
    exact decide_eq_false (fun h => hOutside.not_ge h.2.1)
  change exteriorCatalogCheck exteriorFloor4041 exteriorCap4041 exteriorTree4041 (k * d - 1) = true
  simp only [exteriorCatalogCheck, hGood, Bool.not_false, Bool.true_or]

private theorem suffix_above_half : (exteriorPrimeCatalog4041.drop 3215).all
    (fun d => decide ((exteriorCap4041 + 1) / 2 < d)) = true := by
  decide +kernel

theorem exterior_link_suffix_4041_checked :
    (exteriorPrimeCatalog4041.drop 3215).all exteriorLinkCheck4041 = true :=
  List.all_eq_true.mpr fun d hd => exterior_link_check_of_large
    (of_decide_eq_true (List.all_eq_true.mp suffix_above_half d hd))

#print axioms exterior_link_suffix_4041_checked

end OMA.Erdos1052Z11ExteriorCatalogAt4041
