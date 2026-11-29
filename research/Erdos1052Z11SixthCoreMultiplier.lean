import Erdos1052Z11FifthCoreMultiplier
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SixthCoreMultiplier

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11FifthCoreMultiplier (fifthMultiplierList)
open OMA.Erdos1052Z11SupportedSieveAfterCore38 (successor_shape_for_core)
open private free free_data free_lower from Erdos1052Z11Core45FarSieveData

set_option maxRecDepth 22000
set_option maxHeartbeats 6500000

/-- Multipliers supported by the original core up to the sixth exterior cutoff. -/
def sixthMultiplierList (b : ℕ) : List ℕ :=
  fifthMultiplierList b ++
    if b = 57541523965341613 then
      [621540518122870617877321, 814242839527223340821533, 1287870497517236974628149,
        1287874182154829541717301, 1570075465813506332225821, 2056861408516072705612033,
        4084941541707906801470209, 6513942801446697543653761, 16454891483425602434542261,
        26096207236284059927686747, 39179323687823990589529729]
    else
      [621540518122870617877321, 814242839527223340821533, 1287870497517236974628149,
        1287874182154829541717301, 1570075465813506332225821, 2056861408516072705612033,
        3855562459773121575160321, 6513942801446697543653761, 9739548506481515955008821,
        16454891483425602434542261, 26096207236284059927686747, 39179323687823990589529729]

theorem sixth_multiplier_counts :
    (sixthMultiplierList 57541523965341613).toFinset.card = 66 ∧
      (sixthMultiplierList 57541523968855453).toFinset.card = 68 := by
  decide +kernel

private theorem checked_singletons : ∀ b ∈ partners,
    insert 1 (free b) ⊆ (sixthMultiplierList b).toFinset := by
  decide +kernel

private theorem checked_pairs : ∀ b ∈ partners, ∀ c ∈ free b, ∀ d ∈ free b,
    c ≠ d → 2 * (c * d) ≤ 100000000000000000000000000 →
      c * d ∈ (sixthMultiplierList b).toFinset := by
  decide +kernel

private theorem multipliers_cover {b : ℕ} {T : Finset ℕ}
    (hb : b ∈ partners) (hT : T ⊆ free b)
    (hBound : 2 * (∏ c ∈ T, c) ≤ 100000000000000000000000000) :
    (∏ c ∈ T, c) ∈ (sixthMultiplierList b).toFinset := by
  have hProduct : 907039141 ^ T.card ≤ ∏ c ∈ T, c := by
    rw [← Finset.prod_const (s := T)]
    exact Finset.prod_le_prod' fun c hc => free_lower b hb c (hT hc)
  have hCard : T.card ≤ 2 := by
    by_contra! h
    have hPow := Nat.pow_le_pow_right (by decide : 0 < (907039141 : ℕ)) (show 3 ≤ T.card from h)
    have hTwice := Nat.mul_le_mul_left 2 (hPow.trans hProduct)
    exact (by decide : ¬ 2 * 907039141 ^ 3 ≤ 100000000000000000000000000) (hTwice.trans hBound)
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
theorem shape_in_sixth_multipliers {m e b t : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ r ∈ P, r)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ P)
    (htP : t ∈ P) (htOut : t ∉ coreWith2179742219647188991 b)
    (hFactors : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 11 → r ∣ t + 1 → r ∈ coreWith2179742219647188991 b)
    (htHi : t < 100000000000000000000000000) :
    ∃ a j d : ℕ, 0 < a ∧ d ∈ (sixthMultiplierList b).toFinset ∧ t + 1 = 2 ^ a * 11 ^ j * d := by
  obtain ⟨hFree, hEleven, hCover⟩ := free_data b hb
  obtain ⟨a, j, ha, T, hT, hEq⟩ :=
    successor_shape_for_core hP E hm4 he4 hCore hFree hEleven hCover htP htOut hFactors
  let d := ∏ c ∈ T, c
  have hTwo : 2 ≤ 2 ^ a * 11 ^ j :=
    (show 2 ^ 1 ≤ 2 ^ a from Nat.pow_le_pow_right (by decide) ha).trans
      (Nat.le_mul_of_pos_right _ (by positivity))
  have hd : d ∈ (sixthMultiplierList b).toFinset :=
    multipliers_cover hb hT ((Nat.mul_le_mul_right d hTwo).trans (hEq ▸ Nat.succ_le_of_lt htHi))
  exact ⟨a, j, d, ha, hd, hEq⟩

end OMA.Erdos1052Z11SixthCoreMultiplier
