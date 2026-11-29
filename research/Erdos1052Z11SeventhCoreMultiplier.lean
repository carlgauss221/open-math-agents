import Erdos1052Z11SixthCoreMultiplier
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SeventhCoreMultiplier

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11SixthCoreMultiplier (sixthMultiplierList)
open OMA.Erdos1052Z11SupportedSieveAfterCore38 (successor_shape_for_core)
open private free free_data free_lower from Erdos1052Z11Core45FarSieveData

set_option maxRecDepth 22000
set_option maxHeartbeats 6500000

/-- Multipliers supported by the original core up to the seventh exterior cutoff. -/
def seventhMultiplierList (b : ℕ) : List ℕ :=
  sixthMultiplierList b ++
    if b = 57541523965341613 then
      [52192414469354370427074433, 61784564105757619132569601, 61784740873319251546472449,
        75323123291853724916633929, 98676292217354193885874717, 98971013306099161211106229,
        123569128203906465627232339, 123569481739029708686102611, 150646246574431402849692331,
        197352584422556396686268263, 466523057661036483012364801, 493511994212573653021267201]
    else
      [52192414472541560842285873, 61784564105757619132569601, 61784740873319251546472449,
        75323123291853724916633929, 98676292217354193885874717, 98971013306099161211106229,
        123569128211452357976373859, 123569481746575622624277091, 150646246583630790884356411,
        197352584434607961494754103, 467247103043284965343100929, 493511994212573653021267201]

theorem seventh_multiplier_counts :
    (seventhMultiplierList 57541523965341613).toFinset.card = 78 ∧
      (seventhMultiplierList 57541523968855453).toFinset.card = 80 := by
  decide +kernel

private theorem checked_singletons : ∀ b ∈ partners,
    insert 1 (free b) ⊆ (seventhMultiplierList b).toFinset := by
  decide +kernel

private theorem checked_pairs : ∀ b ∈ partners, ∀ c ∈ free b, ∀ d ∈ free b,
    c ≠ d → 2 * (c * d) ≤ 1200000000000000000000000000 →
      c * d ∈ (seventhMultiplierList b).toFinset := by
  decide +kernel

private theorem multipliers_cover {b : ℕ} {T : Finset ℕ}
    (hb : b ∈ partners) (hT : T ⊆ free b)
    (hBound : 2 * (∏ c ∈ T, c) ≤ 1200000000000000000000000000) :
    (∏ c ∈ T, c) ∈ (seventhMultiplierList b).toFinset := by
  have hProduct : 907039141 ^ T.card ≤ ∏ c ∈ T, c := by
    rw [← Finset.prod_const (s := T)]
    exact Finset.prod_le_prod' fun c hc => free_lower b hb c (hT hc)
  have hCard : T.card ≤ 2 := by
    by_contra! h
    have hPow := Nat.pow_le_pow_right (by decide : 0 < (907039141 : ℕ)) (show 3 ≤ T.card from h)
    have hTwice := Nat.mul_le_mul_left 2 (hPow.trans hProduct)
    exact (by decide : ¬ 2 * 907039141 ^ 3 ≤ 1200000000000000000000000000) (hTwice.trans hBound)
  have hCases : T.card = 0 ∨ T.card = 1 ∨ T.card = 2 := by omega
  rcases hCases with hZero | hOne | hTwo
  · rw [Finset.card_eq_zero.mp hZero, Finset.prod_empty]
    exact checked_singletons b hb (Finset.mem_insert_self _ _)
  · obtain ⟨c, rfl⟩ := Finset.card_eq_one.mp hOne
    rw [Finset.prod_singleton]
    exact checked_singletons b hb (Finset.mem_insert_of_mem (hT (Finset.mem_singleton_self _)))
  · obtain ⟨c, d, hNe, rfl⟩ := Finset.card_eq_two.mp hTwo
    have hc := hT (Finset.mem_insert_self c {d})
    have hd := hT (Finset.mem_insert_of_mem (Finset.mem_singleton_self d))
    have hOut : c ∉ ({d} : Finset ℕ) := by simpa using hNe
    rw [Finset.prod_insert hOut, Finset.prod_singleton] at hBound ⊢
    exact checked_pairs b hb c hc d hd hNe hBound

/-- A bounded exterior prime with all odd successor factors other than 11 in the
original core has a multiplier from the extended list. -/
theorem shape_in_seventh_multipliers {m e b v : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ r ∈ P, r)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ P)
    (hvP : v ∈ P) (hvOut : v ∉ coreWith2179742219647188991 b)
    (hFactors : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 11 → r ∣ v + 1 → r ∈ coreWith2179742219647188991 b)
    (hvHi : v < 1200000000000000000000000000) :
    ∃ a j d : ℕ, 0 < a ∧ d ∈ (seventhMultiplierList b).toFinset ∧ v + 1 = 2 ^ a * 11 ^ j * d := by
  obtain ⟨hFree, hEleven, hCover⟩ := free_data b hb
  obtain ⟨a, j, ha, T, hT, hEq⟩ :=
    successor_shape_for_core hP E hm4 he4 hCore hFree hEleven hCover hvP hvOut hFactors
  let d := ∏ c ∈ T, c
  have hTwo : 2 ≤ 2 ^ a * 11 ^ j :=
    (show 2 ^ 1 ≤ 2 ^ a from Nat.pow_le_pow_right (by decide) ha).trans
      (Nat.le_mul_of_pos_right _ (by positivity))
  have hd : d ∈ (seventhMultiplierList b).toFinset :=
    multipliers_cover hb hT ((Nat.mul_le_mul_right d hTwo).trans (hEq ▸ Nat.succ_le_of_lt hvHi))
  exact ⟨a, j, d, ha, hd, hEq⟩

end OMA.Erdos1052Z11SeventhCoreMultiplier
