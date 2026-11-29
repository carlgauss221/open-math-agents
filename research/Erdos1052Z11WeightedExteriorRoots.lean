import Erdos1052Z11ExteriorPaths
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11WeightedExteriorRoots

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts two_pow_mul_pow_of_odd_primes_eq B_anti B_nonneg one_add_le_B)
open OMA.Erdos1052Z11ExteriorPaths (exterior_path_bound)
open private supported_eleven from Erdos1052Z11UniqueSource862117
open private W B weight_one from Erdos1052Z11Without240283

private theorem supported_prod_le_weighted {m e : ℕ} {P R S : Finset ℕ} {floor : ℕ → ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hRP : R ⊆ P) (hFloor : ∀ r ∈ S, 2 ≤ floor r)
    (hSupplier : ∀ p ∈ R, ∃ r ∈ S, r.Prime ∧ r ≠ 2 ∧ r ≠ 11 ∧ r ∣ p + 1 ∧ floor r ≤ p) :
    (∏ p ∈ R, B p) ≤ ∏ r ∈ S, B (floor r) := by
  classical
  choose! pick hPick using hSupplier
  have hUnique := (facts hP (supported_eleven (e := e)) E).2.2.1
  have hInjective : Set.InjOn pick (R : Set ℕ) := by
    intro p hp q hq hEq
    obtain ⟨_, hPrime, hTwo, hEleven, hDvd, _⟩ := hPick p hp
    obtain ⟨_, _, _, _, hDvd', _⟩ := hPick q hq
    exact hUnique _ hPrime hTwo (by simpa using hEleven) p (hRP hp) q (hRP hq)
      hDvd (hEq.symm ▸ hDvd')
  have hImage : R.image pick ⊆ S := by
    intro r hr
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hr
    exact (hPick p hp).1
  calc
    (∏ p ∈ R, B p) ≤ ∏ p ∈ R, B (floor (pick p)) := by
      apply Finset.prod_le_prod (fun p hp => B_nonneg (hP p (hRP hp)).1.pos)
      intro p hp
      obtain ⟨hr, _, _, _, _, hBound⟩ := hPick p hp
      exact B_anti (hFloor _ hr) hBound
    _ = ∏ r ∈ R.image pick, B (floor r) :=
      (Finset.prod_image (f := fun r => B (floor r)) hInjective).symm
    _ ≤ ∏ r ∈ S, B (floor r) :=
      Finset.prod_le_prod_of_subset_of_one_le hImage
        (fun r hr => B_nonneg ((by decide : 1 ≤ 2).trans (hFloor r (hImage hr))))
        (fun r hr _ => (weight_one _).trans (one_add_le_B (hFloor r hr)))

/-- Bound exterior abundance with a separate lower cutoff for each supported root
and a supplied product estimate for the pure roots. -/
theorem exterior_prod_le_weighted {m e L : ℕ} {P C S : Finset ℕ} {floor : ℕ → ℕ} {U : ℚ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hL : 3 ≤ L) (hLow : ∀ p ∈ P \ C, L ≤ p)
    (hFloor : ∀ r ∈ S, 2 ≤ floor r)
    (hRoot : ∀ p ∈ P \ C,
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ p + 1 → q ∈ C) →
      (∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ≠ 11 ∧ q ∣ p + 1) →
      ∃ r ∈ S, r.Prime ∧ r ≠ 2 ∧ r ≠ 11 ∧ r ∣ p + 1 ∧ floor r ≤ p)
    (hPure : ∀ R : Finset ℕ, (∀ p ∈ R, p.Prime ∧ L ≤ p) →
      (∀ p ∈ R, ∃ a j : ℕ, p + 1 = 2 ^ a * 11 ^ j) → (∏ p ∈ R, B p) ≤ U) :
    (∏ p ∈ P \ C, W p) ≤ (∏ r ∈ S, B (floor r)) * U := by
  classical
  obtain ⟨R, hR, hFactors, hPath⟩ := exterior_path_bound (C := C) hP E
  let supported (p : ℕ) : Prop := ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ≠ 11 ∧ q ∣ p + 1
  have hRootMem : R ⊆ P := fun _ hp => (Finset.mem_sdiff.mp (hR hp)).1
  have hSupplier : ∀ p ∈ R.filter supported,
      ∃ r ∈ S, r.Prime ∧ r ≠ 2 ∧ r ≠ 11 ∧ r ∣ p + 1 ∧ floor r ≤ p := by
    intro p hp
    obtain ⟨hpR, hpSupported⟩ := Finset.mem_filter.mp hp
    refine hRoot p (hR hpR) ?_ hpSupported
    intro q hqPrime hqTwo hqEleven hqDvd
    exact (Finset.mem_insert.mp (hFactors p hpR q hqPrime hqTwo hqDvd)).resolve_left hqEleven
  have hWeighted := supported_prod_le_weighted hP E
    ((Finset.filter_subset supported R).trans hRootMem) hFloor hSupplier
  have hPureShape : ∀ p ∈ R.filter (fun p => ¬ supported p),
      ∃ a j : ℕ, p + 1 = 2 ^ a * 11 ^ j := by
    intro p hp
    have hpPure := (Finset.mem_filter.mp hp).2
    refine two_pow_mul_pow_of_odd_primes_eq (Nat.succ_ne_zero p) ?_
    intro q hqPrime hqTwo hqDvd
    by_contra hqEleven
    exact hpPure ⟨q, hqPrime, hqTwo, hqEleven, hqDvd⟩
  have hPureData : ∀ p ∈ R.filter (fun p => ¬ supported p), p.Prime ∧ L ≤ p := by
    intro p hp
    have hpR := (Finset.mem_filter.mp hp).1
    exact ⟨(hP p (hRootMem hpR)).1, hLow p (hR hpR)⟩
  refine hPath.trans ?_
  rw [← Finset.prod_filter_mul_prod_filter_not R supported B]
  exact mul_le_mul hWeighted (hPure _ hPureData hPureShape)
    (Finset.prod_nonneg fun p hp => B_nonneg ((by decide : 1 ≤ 3).trans (hL.trans (hPureData p hp).2)))
    (Finset.prod_nonneg fun r hr => B_nonneg ((by decide : 1 ≤ 2).trans (hFloor r hr)))

end OMA.Erdos1052Z11WeightedExteriorRoots
