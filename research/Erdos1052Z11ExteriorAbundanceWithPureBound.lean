import Erdos1052Z11ExteriorPaths
import Erdos1052Z11CoreSupportedRoots
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11ExteriorAbundanceWithPureBound

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts two_pow_mul_pow_of_odd_primes_eq B_nonneg)
open OMA.Erdos1052Z11ExteriorPaths (exterior_path_bound availableCoreFactors)
open OMA.Erdos1052Z11CoreSupportedRoots (core_supported_prod_le)
open private supported_eleven from Erdos1052Z11UniqueSource862117
open private W B from Erdos1052Z11Without240283

/-- Bound the exterior abundance using a supplied estimate for the pure roots. -/
theorem exterior_prod_le_with_pure_bound {m e L : ℕ} {P C : Finset ℕ} {U : ℚ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hCore : C ⊆ P) (hL : 3 ≤ L) (hLow : ∀ p ∈ P \ C, L ≤ p)
    (hPure : ∀ R : Finset ℕ, (∀ p ∈ R, p.Prime ∧ L ≤ p) →
      (∀ p ∈ R, ∃ a j : ℕ, p + 1 = 2 ^ a * 11 ^ j) → (∏ p ∈ R, B p) ≤ U) :
    (∏ p ∈ P \ C, W p) ≤ B L ^ (availableCoreFactors C).card * U := by
  classical
  obtain ⟨R, hR, hFactors, hPath⟩ := exterior_path_bound (C := C) hP E
  have hUnique := (facts hP (supported_eleven (e := e)) E).2.2.1
  let supported (p : ℕ) : Prop :=
    ∃ c ∈ availableCoreFactors C, c.Prime ∧ c ≠ 2 ∧ c ≠ 11 ∧ c ∣ p + 1
  have hRootMem : R ⊆ P := fun _ hp => (Finset.mem_sdiff.mp (hR hp)).1
  have hSupported := core_supported_prod_le hP E hL
    (fun _ hp => hRootMem (Finset.mem_filter.mp hp).1 : R.filter supported ⊆ P)
    (fun p hp => hLow p (hR (Finset.mem_filter.mp hp).1))
    (fun _ hp => (Finset.mem_filter.mp hp).2)
  have hPureShape : ∀ p ∈ R.filter (fun p => ¬ supported p),
      ∃ a j : ℕ, p + 1 = 2 ^ a * 11 ^ j := by
    intro p hp
    obtain ⟨hpR, hpPure⟩ := Finset.mem_filter.mp hp
    refine two_pow_mul_pow_of_odd_primes_eq (Nat.succ_ne_zero p) ?_
    intro c hc hcTwo hcD
    by_contra hcEleven
    have hcC := (Finset.mem_insert.mp (hFactors p hpR c hc hcTwo hcD)).resolve_left hcEleven
    obtain ⟨hpP, hpOut⟩ := Finset.mem_sdiff.mp (hR hpR)
    have hcFree : c ∈ availableCoreFactors C := by
      refine Finset.mem_filter.mpr ⟨hcC, fun q hq hqD => hpOut ?_⟩
      exact (hUnique c hc hcTwo (by simpa using hcEleven) p hpP q (hCore hq) hcD hqD).symm ▸ hq
    exact hpPure ⟨c, hcFree, hc, hcTwo, hcEleven, hcD⟩
  have hPureData : ∀ p ∈ R.filter (fun p => ¬ supported p), p.Prime ∧ L ≤ p := by
    intro p hp
    have hpR := (Finset.mem_filter.mp hp).1
    exact ⟨(hP p (hRootMem hpR)).1, hLow p (hR hpR)⟩
  have hTail := hPure _ hPureData hPureShape
  refine hPath.trans ?_
  rw [← Finset.prod_filter_mul_prod_filter_not R supported B]
  exact mul_le_mul hSupported hTail
    (Finset.prod_nonneg fun p hp => B_nonneg (hPureData p hp).1.pos)
    (pow_nonneg (B_nonneg ((by decide : 1 ≤ 3).trans hL)) _)

end OMA.Erdos1052Z11ExteriorAbundanceWithPureBound
