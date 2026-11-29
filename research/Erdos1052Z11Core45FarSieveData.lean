import Erdos1052Z11ExteriorCore45Certificates
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11Core45FarSieveData

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11ExteriorCore45Certificates (outerLimit)
open OMA.Erdos1052Z11SupportedSieveAfterCore38 (successor_shape_for_core)

set_option maxRecDepth 22000
set_option maxHeartbeats 6500000

section
open private freeList from Erdos1052Z11SupportedSieve217974At57541523965341613

private def firstFreeList : List ℕ := freeList
end

section
open private freeList from Erdos1052Z11SupportedSieve217974At57541523968855453

private def secondFreeList : List ℕ := freeList
end

private def freeList (b : ℕ) : List ℕ :=
  if b = 57541523965341613 then firstFreeList else secondFreeList

private def free (b : ℕ) : Finset ℕ := (freeList b).toFinset

private def pairProducts (b : ℕ) : List ℕ :=
  if b = 57541523965341613 then
    [1947846149637944923, 1947851722486427227, 2374668459772609267,
      3110910283790618191, 24887282595951997147, 149689202109757061083,
      1782406067636826779227, 1885520465689746184027, 4611672819992893441,
      5622190778694674761, 7365293895615578653, 58922351935869052801,
      354399473454170844289, 5622206863957545289, 7365314967950739997,
      58922520514552549249, 354400487402098988161, 8979215896555802437,
      71833728112324246729, 432057353158034663881, 94105045522458889117,
      566012344837136096413]
  else
    [1947846149637944923, 1947851722486427227, 2374668459772609267,
      3110910283790618191, 14730628657256050267, 24887282595951997147,
      149689202109757061083, 1885520465689746184027, 4611672819992893441,
      5622190778694674761, 7365293895615578653, 34875775715289077761,
      58922351935869052801, 354399473454170844289, 5622206863957545289,
      7365314967950739997, 34875875495969292289, 58922520514552549249,
      354400487402098988161, 8979215896555802437, 42517939425859850569,
      71833728112324246729, 432057353158034663881, 55700194467635153437,
      94105045522458889117, 566012344837136096413, 445601561571365113729]

/-- The allowed multipliers for the full exterior interval of either 45-prime core. -/
def multiplierList (b : ℕ) : List ℕ := 1 :: (freeList b ++ pairProducts b)

private theorem free_data : ∀ b ∈ partners,
    free b ⊆ coreWith2179742219647188991 b ∧ 11 ∉ free b ∧
    ∀ q ∈ coreWith2179742219647188991 b,
      q = 5 ∨ q = 61 ∨ q ∈ free b ∨ ∃ r ∈ coreWith2179742219647188991 b, q ∣ r + 1 := by
  decide +kernel

private theorem free_lower : ∀ b ∈ partners, ∀ q ∈ free b, 907039141 ≤ q := by
  decide +kernel

private theorem checked_pairs : ∀ b ∈ partners,
    ∀ q ∈ free b, ∀ r ∈ free b,
      q ≠ r → 2 * (q * r) ≤ outerLimit → q * r ∈ (multiplierList b).toFinset := by
  decide +kernel

private theorem multipliers_cover {b : ℕ} {T : Finset ℕ}
    (hb : b ∈ partners) (hT : T ⊆ free b)
    (hBound : 2 * (∏ q ∈ T, q) ≤ outerLimit) :
    (∏ q ∈ T, q) ∈ (multiplierList b).toFinset := by
  have hProduct : 907039141 ^ T.card ≤ ∏ q ∈ T, q := by
    rw [← Finset.prod_const (s := T)]
    exact Finset.prod_le_prod' fun q hq => free_lower b hb q (hT hq)
  have hCard : T.card ≤ 2 := by
    by_contra! h
    have hPow := Nat.pow_le_pow_right (by decide : 0 < (907039141 : ℕ)) (show 3 ≤ T.card from h)
    have hTwice := Nat.mul_le_mul_left 2 (hPow.trans hProduct)
    exact (by decide : ¬ 2 * 907039141 ^ 3 ≤ outerLimit) (hTwice.trans hBound)
  have hCases : T.card = 0 ∨ T.card = 1 ∨ T.card = 2 := by omega
  rcases hCases with hZero | hOne | hTwo
  · rw [Finset.card_eq_zero.mp hZero, Finset.prod_empty]
    exact List.mem_toFinset.mpr List.mem_cons_self
  · obtain ⟨q, rfl⟩ := Finset.card_eq_one.mp hOne
    rw [Finset.prod_singleton]
    apply List.mem_toFinset.mpr
    simp only [multiplierList, List.mem_cons, List.mem_append]
    exact Or.inr (Or.inl (List.mem_toFinset.mp (hT (Finset.mem_singleton_self _))))
  · obtain ⟨q, r, hne, rfl⟩ := Finset.card_eq_two.mp hTwo
    have hq := hT (Finset.mem_insert_self q {r})
    have hr := hT (Finset.mem_insert_of_mem (Finset.mem_singleton_self r))
    have hout : q ∉ ({r} : Finset ℕ) := by simpa using hne
    rw [Finset.prod_insert hout, Finset.prod_singleton] at hBound ⊢
    exact checked_pairs b hb q hq r hr hne hBound

/-- A bounded exterior prime whose odd successor factors lie in the core
has a multiplier in the finite list. -/
theorem shape_in_multipliers {m e b p : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ P)
    (hp : p ∈ P) (hpOut : p ∉ coreWith2179742219647188991 b)
    (hFactors : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ p + 1 → q ∈ coreWith2179742219647188991 b)
    (hHi : p < outerLimit) :
    ∃ a j d : ℕ, 0 < a ∧ d ∈ (multiplierList b).toFinset ∧ p + 1 = 2 ^ a * 11 ^ j * d := by
  obtain ⟨hFree, hEleven, hCover⟩ := free_data b hb
  obtain ⟨a, j, ha, T, hT, hEq⟩ :=
    successor_shape_for_core hP E hm4 he4 hCore hFree hEleven hCover hp hpOut hFactors
  let d := ∏ q ∈ T, q
  have hTwo : 2 ≤ 2 ^ a * 11 ^ j :=
    (show 2 ^ 1 ≤ 2 ^ a from Nat.pow_le_pow_right (by decide) ha).trans
      (Nat.le_mul_of_pos_right _ (by positivity))
  have hD : d ∈ (multiplierList b).toFinset :=
    multipliers_cover hb hT ((Nat.mul_le_mul_right d hTwo).trans (hEq ▸ Nat.succ_le_of_lt hHi))
  exact ⟨a, j, d, ha, hD, hEq⟩

end OMA.Erdos1052Z11Core45FarSieveData
