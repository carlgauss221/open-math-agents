import Erdos1052Z11NearExactTwelveEighthSeedSupportData
import Erdos1052Z11NearExactTwelveEighthSuccessorShapes
import Mathlib.Data.Finset.Powerset

namespace OMA.Erdos1052Z11NearExactTwelveEighthSeedSupport

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open OMA.Erdos1052Z11NearMinimumSupport (availableFactors)

set_option maxRecDepth 24000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

private theorem core_products_checked :
    ∀ b ∈ partners, ∀ c ∈ closePrimes, ∀ n ∈ Finset.range 4,
      ∀ F ∈ (availableFactors b c).powersetCard n,
      2 * (∏ f ∈ F, f) ≤ eighthSeedCap →
        (∏ f ∈ F, f) ∈ eighthSeedCoreMultiplierList b c := by
  decide +kernel

private theorem mixed_factors_checked :
    ∀ b ∈ partners, ∀ c ∈ closePrimes, ∀ f ∈ availableFactors b c,
      f ≤ 165030587263 → f ∈ eighthSeedMixedFactorList b c := by
  decide +kernel

private theorem exponent_eq_one_of_mod_four {w a r : ℕ}
    (hw : w % 4 = 1) (ha : 1 ≤ a) (hShape : w + 1 = 2 ^ a * r) : a = 1 := by
  by_contra hNe
  have ha2 : 2 ≤ a := by omega
  have hDvd : 4 ∣ w + 1 := by
    rw [hShape]
    exact dvd_mul_of_dvd_left (pow_dvd_pow 2 ha2) r
  have hMod := Nat.mod_eq_zero_of_dvd hDvd
  rw [Nat.add_mod, hw] at hMod
  norm_num at hMod

private theorem eighth_seed_mem_exponent_row {j count base w : ℕ}
    (hj : j < count) (hwLo : eighthSeedFloor < w) (hwHi : w < eighthSeedCap)
    (hw4 : w % 4 = 1) (hShape : w + 1 = base * 11 ^ j) :
    w ∈ eighthSeedExponentRow base count := by
  induction j generalizing base count with
  | zero =>
    cases count with
    | zero => omega
    | succ count =>
      have hBase : base = w + 1 := by simpa only [pow_zero, Nat.mul_one] using hShape.symm
      simp only [hBase, eighthSeedExponentRow, if_pos (Nat.succ_le_of_lt hwHi),
        Nat.add_sub_cancel, hwLo, hw4, and_true, if_true, List.mem_cons, true_or]
  | succ j ih =>
    cases count with
    | zero => omega
    | succ count =>
      have hBase : base ≤ eighthSeedCap := calc
        base ≤ base * 11 ^ (j + 1) := Nat.le_mul_of_pos_right _
          (Nat.pow_pos (by decide : 0 < (11 : ℕ)))
        _ = w + 1 := hShape.symm
        _ ≤ eighthSeedCap := Nat.succ_le_of_lt hwHi
      have hNext : w + 1 = (base * 11) * 11 ^ j := by
        rw [hShape, pow_succ]
        ac_rfl
      have hRest := ih (by omega : j < count) hNext
      rw [eighthSeedExponentRow, if_pos hBase]
      dsimp only
      split
      · exact List.mem_cons_of_mem _ hRest
      · exact hRest

/-- The list and the abstract support set agree on a listed basis. -/
theorem eighth_seed_candidates_eq_toFinset (b c : ℕ) (basis : List ℕ) :
    eighthSeedCandidates b c basis.toFinset = (eighthSeedCandidateList b c basis).toFinset := by
  ext w
  simp only [eighthSeedCandidates, eighthSeedCandidateList, Finset.mem_union,
    Finset.mem_biUnion, List.mem_toFinset, List.mem_append, List.mem_flatMap]

/-- The successor forms for an eighth minimum congruent to one modulo four
are covered by rows with a single factor of two. -/
theorem eighth_seed_candidate_of_shape {b c w : ℕ} {basis : Finset ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hwLo : eighthSeedFloor < w) (hwHi : w < eighthSeedCap) (hw4 : w % 4 = 1)
    (hShape :
      (∃ a j : ℕ, ∃ F : Finset ℕ, 1 ≤ a ∧ a ≤ 103 ∧ j ≤ 29 ∧ F ⊆ availableFactors b c ∧
        F.card ≤ 3 ∧ w + 1 = 2 ^ a * 11 ^ j * ∏ d ∈ F, d) ∨
      (∃ a j d : ℕ, 1 ≤ a ∧ a ≤ 38 ∧ j ≤ 10 ∧ d ∈ basis ∧ w + 1 = 2 ^ a * 11 ^ j * d) ∨
      (∃ a j d f : ℕ, 1 ≤ a ∧ a ≤ 9 ∧ j ≤ 2 ∧ d ∈ basis ∧ f ∈ availableFactors b c ∧
        f ≤ 165030587263 ∧ w + 1 = 2 ^ a * 11 ^ j * d * f)) :
    w ∈ eighthSeedCandidates b c basis := by
  unfold eighthSeedCandidates
  rcases hShape with ⟨a, j, F, ha, _, hJ, hF, hCard, hEq⟩ |
    ⟨a, j, d, ha, _, hJ, hd, hEq⟩ | ⟨a, j, d, f, ha, _, hJ, hd, hf, hfSize, hEq⟩
  · let d := ∏ f ∈ F, f
    change w + 1 = 2 ^ a * 11 ^ j * d at hEq
    have haOne := exponent_eq_one_of_mod_four hw4 ha (show w + 1 = 2 ^ a * (11 ^ j * d) by
      simpa only [Nat.mul_assoc] using hEq)
    have hEqOne : w + 1 = (2 * d) * 11 ^ j := by
      rw [hEq, haOne, pow_one]
      ac_rfl
    have hdSize : 2 * d ≤ eighthSeedCap := calc
      2 * d ≤ (2 * d) * 11 ^ j := Nat.le_mul_of_pos_right _
        (Nat.pow_pos (by decide : 0 < (11 : ℕ)))
      _ = w + 1 := hEqOne.symm
      _ ≤ eighthSeedCap := Nat.succ_le_of_lt hwHi
    have hd : d ∈ eighthSeedCoreMultiplierList b c :=
      core_products_checked b hb c hc F.card (Finset.mem_range.mpr (by omega))
        F (Finset.mem_powersetCard.mpr ⟨hF, rfl⟩) hdSize
    exact Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_flatMap.mpr
      ⟨d, hd, eighth_seed_mem_exponent_row (Nat.lt_succ_of_le hJ) hwLo hwHi hw4 hEqOne⟩))
  · have haOne := exponent_eq_one_of_mod_four hw4 ha (show w + 1 = 2 ^ a * (11 ^ j * d) by
      simpa only [Nat.mul_assoc] using hEq)
    have hEqOne : w + 1 = (2 * d) * 11 ^ j := by
      rw [hEq, haOne, pow_one]
      ac_rfl
    have hRow := eighth_seed_mem_exponent_row (Nat.lt_succ_of_le hJ) hwLo hwHi hw4 hEqOne
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨d, hd, List.mem_toFinset.mpr (List.mem_append_left _ hRow)⟩)
  · have haOne := exponent_eq_one_of_mod_four hw4 ha
      (show w + 1 = 2 ^ a * (11 ^ j * (d * f)) by simpa only [Nat.mul_assoc] using hEq)
    have hEqOne : w + 1 = (2 * d * f) * 11 ^ j := by
      rw [hEq, haOne, pow_one]
      ac_rfl
    have hfList := mixed_factors_checked b hb c hc f hf hfSize
    have hRow := eighth_seed_mem_exponent_row (Nat.lt_succ_of_le hJ) hwLo hwHi hw4 hEqOne
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨d, hd, List.mem_toFinset.mpr (List.mem_append_right _ (List.mem_flatMap.mpr ⟨f, hfList, hRow⟩))⟩)

end OMA.Erdos1052Z11NearExactTwelveEighthSeedSupport
