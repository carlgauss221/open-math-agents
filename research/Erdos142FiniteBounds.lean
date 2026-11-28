import FormalConjecturesForMathlib.Combinatorics.AP.Basic
import Init.Data.Nat.Bitwise.Lemmas

/-! Lower bounds for Erdős problem 142, using finite witness sets.

Bit `i` in a witness mask is set exactly when `i` belongs to the set.
The kernel checks the cardinalities and the absence of progressions.
-/

namespace Erdos142FiniteBounds

open Set

private def apStarts (mask step : ℕ) : ℕ → ℕ
  | 0 => mask
  | length + 1 => apStarts mask step length &&& (mask >>> ((length + 1) * step))

private theorem testBit_apStarts (mask step length start : ℕ)
    (h : ∀ i ≤ length, mask.testBit (start + i * step) = true) :
    (apStarts mask step length).testBit start = true := by
  induction length with
  | zero => simpa [apStarts] using h 0 le_rfl
  | succ length ih =>
    have hfirst := ih (fun i hi => h i (by omega))
    have hlast : mask.testBit ((length + 1) * step + start) = true := by
      rw [Nat.add_comm]
      exact h _ le_rfl
    simp [apStarts, hfirst, hlast]

private def points (mask N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun i => mask.testBit i)

private abbrev Valid (mask k N : ℕ) : Prop :=
  ∀ step : Fin (N / (k - 1) + 1), 0 < step.val → apStarts mask step.val (k - 1) = 0

private theorem bound_of_certificate {mask k N count : ℕ} (hk : 1 < k)
    (hcount : (points mask N).card = count) (hcheck : Valid mask k N) :
    count ≤ Set.IsAPOfLengthFree.maxCard k N := by
  have hfree : ((points mask N : Finset ℕ) : Set ℕ).IsAPOfLengthFree k := by
    intro T hsub hT
    exfalso
    obtain ⟨start, step, hcard, hterms⟩ := hT
    have hpoint (i : ℕ) (hi : i < k) : start + i * step ∈ T := by
      rw [hterms]
      exact ⟨i, by exact_mod_cast hi, by simp⟩
    have hstep : 0 < step := by
      by_contra! hzero
      have hz : step = 0 := by omega
      have hsingleton : T = {start} := by
        apply Set.Subset.antisymm
        · rw [hterms, hz]
          rintro _ ⟨i, -, rfl⟩
          simp
        · apply Set.singleton_subset_iff.mpr
          simpa using hpoint 0 (by omega)
      have hgt : (1 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast hk
      exact hgt.ne (by simpa [hsingleton] using hcard)
    have hmem (i : ℕ) (hi : i < k) : start + i * step ∈ points mask N :=
      hsub (hpoint i hi)
    have hlast := (Finset.mem_Icc.mp (Finset.mem_filter.mp
      (hmem (k - 1) (by omega))).1).2
    have hstep_bound : step ≤ N / (k - 1) := by
      apply (Nat.le_div_iff_mul_le (by omega)).2
      rw [Nat.mul_comm]
      omega
    have hnone := hcheck ⟨step, Nat.lt_succ_of_le hstep_bound⟩ hstep
    have hstart := testBit_apStarts mask step (k - 1) start (fun i hi =>
      (Finset.mem_filter.mp (hmem i (by omega))).2)
    simp [hnone] at hstart
  rw [← hcount]
  unfold Set.IsAPOfLengthFree.maxCard
  refine le_csSup ?_ ⟨points mask N, Finset.filter_subset _ _, hfree, rfl⟩
  refine ⟨N, ?_⟩
  rintro _ ⟨S, hS, -, rfl⟩
  simpa using Finset.card_le_card hS

theorem r4_155 : 59 ≤ Set.IsAPOfLengthFree.maxCard 4 155 :=
  bound_of_certificate (mask := 0xed1da831d8b000016e0ec700021b706e0edc002)
    (by decide) (by decide) (by decide)

theorem r5_119 : 68 ≤ Set.IsAPOfLengthFree.maxCard 5 119 :=
  bound_of_certificate (mask := 0xf136adc3d4201de77a0ef7bd076bde)
    (by decide) (by decide) (by decide)

theorem r5_124 : 69 ≤ Set.IsAPOfLengthFree.maxCard 5 124 :=
  bound_of_certificate (mask := 0x120ef7bc1086e6bdc2191ef5bc8b7bde)
    (by decide) (by decide) (by decide)

theorem r5_128 : 70 ≤ Set.IsAPOfLengthFree.maxCard 5 128 :=
  bound_of_certificate (mask := 0x1821036a9b3d4e41de75a0ef7bd077bde)
    (by decide) (by decide) (by decide)

theorem r5_129 : 71 ≤ Set.IsAPOfLengthFree.maxCard 5 129 :=
  bound_of_certificate (mask := 0x3821036a9b3d4e41de75a0ef7bd077bde)
    (by decide) (by decide) (by decide)

theorem r5_131 : 72 ≤ Set.IsAPOfLengthFree.maxCard 5 131 :=
  bound_of_certificate (mask := 0xb821036a9b3d4e41de75a0ef7bd077bde)
    (by decide) (by decide) (by decide)

theorem r6_151 : 96 ≤ Set.IsAPOfLengthFree.maxCard 6 151 :=
  bound_of_certificate (mask := 0x86f7bdbc847adef7900f7bde07bdef03def7be)
    (by decide) (by decide) (by decide)

theorem r6_156 : 97 ≤ Set.IsAPOfLengthFree.maxCard 6 156 :=
  bound_of_certificate (mask := 0x10def7b7908f5bdef201ef7bc0f7bde07bdef7c2)
    (by decide) (by decide) (by decide)

end Erdos142FiniteBounds
