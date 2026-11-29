import Erdos1052Z11ExteriorPaths
import Erdos1052Z11ExteriorSeedBounds
import Erdos1052Z11CoreSupportedRoots
import Erdos1052Z11PureSuccessorTail
import Erdos1052Z11DivisorsAfterSmall1289301463Source
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11ExteriorAbundance

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts two_pow_mul_pow_of_odd_primes_eq B_nonneg)
open OMA.Erdos1052Z11ExteriorPaths (exterior_path_bound availableCoreFactors)
open OMA.Erdos1052Z11ExteriorSeedBounds (seedRatio seedRatio_nonneg seedRatio_le abundance_eq_of_balance)
open OMA.Erdos1052Z11PureSuccessorTail (tailDelta pure_successor_prod_le)
open OMA.Erdos1052Z11CoreSupportedRoots (core_supported_prod_le)
open private supported_eleven from Erdos1052Z11UniqueSource862117
open private W B from Erdos1052Z11Without240283
open private factors_in_core_of_lt_twice_floor from Erdos1052Z11DivisorsAfterSmall1289301463Source

/-- Bound the exterior abundance by counting core-supported paths and summing the pure tail. -/
theorem exterior_prod_le {m e L J : ℕ} {P C : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hCore : C ⊆ P) (hL : 3 ≤ L) (hLow : ∀ p ∈ P \ C, L ≤ p)
    (hDelta : tailDelta L J < 1) :
    (∏ p ∈ P \ C, W p) ≤
      B L ^ (availableCoreFactors C).card * (1 / (1 - tailDelta L J)) := by
  classical
  obtain ⟨R, hR, hFactors, hPath⟩ := exterior_path_bound (C := C) hP E
  have hUnique := (facts hP (supported_eleven (e := e)) E).2.2.1
  let supported (p : ℕ) : Prop :=
    ∃ c ∈ availableCoreFactors C, c.Prime ∧ c ≠ 2 ∧ c ≠ 11 ∧ c ∣ p + 1
  have hSupported := core_supported_prod_le hP E hL
    (fun p hp => (Finset.mem_sdiff.mp (hR (Finset.mem_filter.mp hp).1)).1 :
      R.filter supported ⊆ P)
    (fun p hp => hLow p (hR (Finset.mem_filter.mp hp).1))
    (fun p hp => (Finset.mem_filter.mp hp).2)
  have hPure : ∀ p ∈ R.filter (fun p => ¬ supported p), ∃ k j : ℕ, p + 1 = 2 ^ k * 11 ^ j := by
    intro p hp
    obtain ⟨hpR, hpPure⟩ := Finset.mem_filter.mp hp
    refine two_pow_mul_pow_of_odd_primes_eq (Nat.succ_ne_zero p) ?_
    intro c hc hcTwo hcD
    by_contra hcEleven
    have hcC : c ∈ C := (Finset.mem_insert.mp (hFactors p hpR c hc hcTwo hcD)).resolve_left hcEleven
    obtain ⟨hpP, hpOut⟩ := Finset.mem_sdiff.mp (hR hpR)
    have hcFree : c ∈ availableCoreFactors C := by
      refine Finset.mem_filter.mpr ⟨hcC, fun q hq hqD => hpOut ?_⟩
      exact (hUnique c hc hcTwo (by simpa using hcEleven) p hpP q (hCore hq) hcD hqD).symm ▸ hq
    exact hpPure ⟨c, hcFree, hc, hcTwo, hcEleven, hcD⟩
  have hPureLow : ∀ p ∈ R.filter (fun p => ¬ supported p), L ≤ p :=
    fun p hp => hLow p (hR (Finset.mem_filter.mp hp).1)
  have hTail := pure_successor_prod_le hL hPureLow hPure hDelta
  refine hPath.trans ?_
  rw [← Finset.prod_filter_mul_prod_filter_not R supported B]
  exact mul_le_mul hSupported hTail
    (Finset.prod_nonneg fun p hp => B_nonneg ((by decide : 1 ≤ 3).trans (hL.trans (hPureLow p hp))))
    (pow_nonneg (B_nonneg ((by decide : 1 ≤ 3).trans hL)) _)

/-- A strict core-and-tail cap forces a simple prime outside the core below the cutoff. -/
theorem exists_exterior_lt {m e m₀ e₀ L J : ℕ} {P C : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hCore : C ⊆ P) (hm : m₀ ≤ m) (he : e₀ ≤ e)
    (hL : 3 ≤ L) (hDelta : tailDelta L J < 1)
    (hCap : seedRatio m₀ e₀ * (∏ p ∈ C, W p) *
      (B L ^ (availableCoreFactors C).card * (1 / (1 - tailDelta L J))) < 2) :
    ∃ p ∈ P \ C, p < L := by
  by_contra! hLow
  have hOutside := exterior_prod_le hP E hCore hL hLow hDelta
  have hPos (S : Finset ℕ) : 0 ≤ ∏ p ∈ S, W p :=
    Finset.prod_nonneg fun p _ => by unfold W; positivity
  have hSplit := Finset.prod_sdiff (f := W) hCore
  have hBalance := abundance_eq_of_balance hP E
  have hIdent : (2 : ℚ) = seedRatio m e * (∏ p ∈ C, W p) * (∏ p ∈ P \ C, W p) := by
    rw [← hSplit] at hBalance
    rw [← hBalance]
    ring
  have hUpper : (2 : ℚ) ≤ seedRatio m₀ e₀ * (∏ p ∈ C, W p) *
      (B L ^ (availableCoreFactors C).card * (1 / (1 - tailDelta L J))) := by
    rw [hIdent]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (seedRatio_le hm he) (hPos C))
      hOutside (hPos _) (mul_nonneg (seedRatio_nonneg _ _) (hPos C))
  exact (not_lt_of_ge hUpper) hCap

/-- The least exterior prime below the cutoff has all odd successor factors other than 11 in the core. -/
theorem least_exterior_lt {m e m₀ e₀ L J : ℕ} {P C : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hCore : C ⊆ P) (hm : m₀ ≤ m) (he : e₀ ≤ e)
    (hL : 3 ≤ L) (hDelta : tailDelta L J < 1)
    (hCap : seedRatio m₀ e₀ * (∏ p ∈ C, W p) *
      (B L ^ (availableCoreFactors C).card * (1 / (1 - tailDelta L J))) < 2) :
    ∃ p ∈ P \ C, p < L ∧ (∀ q ∈ P \ C, p ≤ q) ∧
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ p + 1 → q ∈ C) := by
  obtain ⟨x, hx, hxUpper⟩ := exists_exterior_lt hP E hCore hm he hL hDelta hCap
  let D := P \ C
  have hD : D.Nonempty := ⟨x, hx⟩
  let p := D.min' hD
  have hp := D.min'_mem hD
  have hMin (q : ℕ) (hq : q ∈ D) : p ≤ q := D.min'_le q hq
  have hpP := (Finset.mem_sdiff.mp hp).1
  have hpSize := (hP p hpP).1.two_le
  have hpBound : p + 1 < 2 * p := by omega
  refine ⟨p, hp, (hMin x hx).trans_lt hxUpper, hMin, ?_⟩
  exact factors_in_core_of_lt_twice_floor hP E
    (fun q hq hqOut => hMin q (Finset.mem_sdiff.mpr ⟨hq, hqOut⟩)) hpP hpBound

end OMA.Erdos1052Z11ExteriorAbundance
