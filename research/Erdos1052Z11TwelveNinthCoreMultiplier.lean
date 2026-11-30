import Erdos1052Z11SeventhCoreMultiplier
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11TwelveNinthCoreMultiplier

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11SeventhCoreMultiplier (seventhMultiplierList)
open OMA.Erdos1052Z11SupportedSieveAfterCore38 (successor_shape_for_core)
open private free free_data free_lower from Erdos1052Z11Core45FarSieveData

set_option maxRecDepth 12000
set_option maxHeartbeats 2500000

/-- Core multipliers in the ninth successor window for exactly twelve exterior primes. -/
def ninthMultiplierList (b : ℕ) : List ℕ :=
  seventhMultiplierList b ++
    [789410162766701765134636123, 789410348067537103501807489, 1246662207217005382343195701,
      1868982812926989529040644609, 1868988160145010012035043841, 1977111510510219625461296731,
      2278524173246313211419833161, 2984957438267497594635981853, 4182967753219401692829174181,
      4680947379031622955361769473, 4680960771367820467690930177, 4748055746296519095587771521,
      5099547094445338896491820301, 5099561684408355739403156749, 5706661229331578364059046217,
      6680609848291698127635057073, 6680628961724481737193222577] ++
    if b = 57541523965341613 then [1178485369356229008535893301, 1578820696037858277047785171]
    else [934494206086094397141709411, 1578820696134270796777140451]

theorem ninth_multiplier_counts :
    (ninthMultiplierList 57541523965341613).toFinset.card = 97 ∧
      (ninthMultiplierList 57541523968855453).toFinset.card = 99 := by
  decide +kernel

private theorem singleton_coverage : ∀ b ∈ partners,
    insert 1 (free b) ⊆ (ninthMultiplierList b).toFinset := by
  decide +kernel

private theorem pair_coverage : ∀ b ∈ partners, ∀ c ∈ free b, ∀ d ∈ free b,
    c ≠ d → 2 * (c * d) ≤ 13400000000000000000000000000 →
      c * d ∈ (ninthMultiplierList b).toFinset := by
  decide +kernel

private theorem triple_coverage : ∀ b ∈ partners, ∀ c ∈ free b, ∀ d ∈ free b, ∀ f ∈ free b,
    c ≠ d → c ≠ f → d ≠ f → 2 * (c * (d * f)) ≤ 13400000000000000000000000000 →
      c * (d * f) ∈ (ninthMultiplierList b).toFinset := by
  decide +kernel

private theorem multiplier_coverage {b : ℕ} {T : Finset ℕ}
    (hb : b ∈ partners) (hT : T ⊆ free b)
    (hBound : 2 * (∏ c ∈ T, c) ≤ 13400000000000000000000000000) :
    (∏ c ∈ T, c) ∈ (ninthMultiplierList b).toFinset := by
  have hProduct : 907039141 ^ T.card ≤ ∏ c ∈ T, c := by
    rw [← Finset.prod_const (s := T)]
    exact Finset.prod_le_prod' fun c hc => free_lower b hb c (hT hc)
  have hCard : T.card ≤ 3 := by
    by_contra! h
    have hPow := Nat.pow_le_pow_right (by decide : 0 < (907039141 : ℕ)) (show 4 ≤ T.card from h)
    have hTwice := Nat.mul_le_mul_left 2 (hPow.trans hProduct)
    exact (by decide : ¬ 2 * 907039141 ^ 4 ≤ 13400000000000000000000000000) (hTwice.trans hBound)
  have hCases : T.card = 0 ∨ T.card = 1 ∨ T.card = 2 ∨ T.card = 3 := by omega
  rcases hCases with hZero | hOne | hTwo | hThree
  · rw [Finset.card_eq_zero.mp hZero, Finset.prod_empty]
    exact singleton_coverage b hb (Finset.mem_insert_self _ _)
  · obtain ⟨c, rfl⟩ := Finset.card_eq_one.mp hOne
    rw [Finset.prod_singleton]
    exact singleton_coverage b hb (Finset.mem_insert_of_mem (hT (Finset.mem_singleton_self _)))
  · obtain ⟨c, d, hNe, rfl⟩ := Finset.card_eq_two.mp hTwo
    have hc := hT (Finset.mem_insert_self c {d})
    have hd := hT (Finset.mem_insert_of_mem (Finset.mem_singleton_self d))
    have hOut : c ∉ ({d} : Finset ℕ) := by simpa using hNe
    rw [Finset.prod_insert hOut, Finset.prod_singleton] at hBound ⊢
    exact pair_coverage b hb c hc d hd hNe hBound
  · obtain ⟨c, d, f, hcd, hcf, hdf, rfl⟩ := Finset.card_eq_three.mp hThree
    have hc := hT (Finset.mem_insert_self c {d, f})
    have hd := hT (Finset.mem_insert_of_mem (Finset.mem_insert_self d {f}))
    have hf := hT (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self f)))
    have hcOut : c ∉ ({d, f} : Finset ℕ) := by simp [hcd, hcf]
    have hdOut : d ∉ ({f} : Finset ℕ) := by simpa using hdf
    rw [Finset.prod_insert hcOut, Finset.prod_insert hdOut, Finset.prod_singleton] at hBound ⊢
    exact triple_coverage b hb c hc d hd f hf hcd hcf hdf hBound

/-- An exterior prime in the ninth window with a core-supported successor yields a listed multiplier. -/
theorem shape_in_ninth_multipliers {m e b y : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ r ∈ P, r)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ P)
    (hyP : y ∈ P) (hyOut : y ∉ coreWith2179742219647188991 b)
    (hFactors : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 11 → r ∣ y + 1 → r ∈ coreWith2179742219647188991 b)
    (hyHi : y < 13400000000000000000000000000) :
    ∃ a j d : ℕ, 0 < a ∧ d ∈ (ninthMultiplierList b).toFinset ∧ y + 1 = 2 ^ a * 11 ^ j * d := by
  obtain ⟨hFree, hEleven, hCover⟩ := free_data b hb
  obtain ⟨a, j, ha, T, hT, hEq⟩ :=
    successor_shape_for_core hP E hm4 he4 hCore hFree hEleven hCover hyP hyOut hFactors
  let d := ∏ c ∈ T, c
  have hTwo : 2 ≤ 2 ^ a * 11 ^ j :=
    (show 2 ^ 1 ≤ 2 ^ a from Nat.pow_le_pow_right (by decide) ha).trans
      (Nat.le_mul_of_pos_right _ (by positivity))
  have hd : d ∈ (ninthMultiplierList b).toFinset :=
    multiplier_coverage hb hT ((Nat.mul_le_mul_right d hTwo).trans (hEq ▸ Nat.succ_le_of_lt hyHi))
  exact ⟨a, j, d, ha, hd, hEq⟩

end OMA.Erdos1052Z11TwelveNinthCoreMultiplier
