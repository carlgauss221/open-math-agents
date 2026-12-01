import Erdos1052Z11UniversalSuccessorChecks2446Kernel
import Erdos1052Z11ExtendedSuccessorData2446
import Erdos1052Z11FourCoreSuccessorData2446
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FourCoreSuccessorChecks2446

open OMA.Erdos1052Z11ExtendedSuccessorData2446 (extendedExteriorLimit2446)
open OMA.Erdos1052Z11UniversalSuccessorChecks2446 (SuccessorWitness2446)
open OMA.Erdos1052Z11FourCoreSuccessorData2446
  (fourCoreExteriorLimit2446 fourCoreExteriorPrimes2446 fourCoreExteriorTree2446)
open OMA.Erdos1052Z11NearExactTenSeedCore (CoreTree)
open private FermatCheck not_prime_of_fermat_check from Erdos1052Z11CompositeSeedBlocksThrough1294

private def elevenStart (start : ℕ) : ℕ :=
  let lower := (extendedExteriorLimit2446 + 1) / start
  if lower = 0 then 0 else Nat.log 11 lower + 1

/-- Enumerate the required successor forms strictly above the previous cutoff. -/
def fourCoreSuccessorCandidates2446 (A : ℕ) : List ℕ :=
  (List.range' 1 ((fourCoreExteriorLimit2446 + 1) / A).log2).flatMap fun a =>
    let start := 2 ^ a * A
    let jMin := elevenStart start
    let jEnd := Nat.log 11 ((fourCoreExteriorLimit2446 + 1) / start) + 1
    ((List.range' jMin (jEnd - jMin)).map (fun j => start * 11 ^ j - 1)).filter
      (fun p => decide (p % 3 = 1))

private theorem four_core_successor_mem_candidates {A a j p : ℕ} (ha : 1 ≤ a)
    (hLower : extendedExteriorLimit2446 < p) (hMod : p % 3 = 1) (hLimit : p ≤ fourCoreExteriorLimit2446)
    (hEq : p + 1 = 2 ^ a * 11 ^ j * A) : p ∈ fourCoreSuccessorCandidates2446 A := by
  let start := 2 ^ a * A
  let lower := (extendedExteriorLimit2446 + 1) / start
  let upper := (fourCoreExteriorLimit2446 + 1) / start
  have hApos : 0 < A := by
    by_contra! hA
    have hZero : A = 0 := by omega
    simp [hZero] at hEq
  have hStartPos : 0 < start := Nat.mul_pos (Nat.pow_pos Nat.zero_lt_two) hApos
  have hForm : p + 1 = start * 11 ^ j := by
    simpa only [start, Nat.mul_right_comm] using hEq
  have hStartBound : start ≤ p + 1 := by
    rw [hForm]
    exact Nat.le_mul_of_pos_right start (by positivity)
  have hPowerTwo : 2 ^ a ≤ (fourCoreExteriorLimit2446 + 1) / A :=
    (Nat.le_div_iff_mul_le hApos).mpr (hStartBound.trans (Nat.succ_le_succ hLimit))
  have hQuotientPos : 0 < (fourCoreExteriorLimit2446 + 1) / A :=
    (Nat.pow_pos Nat.zero_lt_two).trans_le hPowerTwo
  have haBound := (Nat.le_log2 hQuotientPos.ne').mpr hPowerTwo
  have hPowerEleven : 11 ^ j ≤ upper := by
    apply (Nat.le_div_iff_mul_le hStartPos).mpr
    rw [Nat.mul_comm (11 ^ j) start, ← hForm]
    exact Nat.succ_le_succ hLimit
  have hjUpper := Nat.le_log_of_pow_le (by decide : 1 < 11) hPowerEleven
  have hjLower : elevenStart start ≤ j := by
    change (if lower = 0 then 0 else Nat.log 11 lower + 1) ≤ j
    split
    · exact Nat.zero_le j
    · rename_i hNonzero
      by_contra! hTooSmall
      have hLog : j ≤ Nat.log 11 lower := by omega
      have hPow := (Nat.le_log_iff_pow_le (by decide : 1 < 11) hNonzero).mp hLog
      have hProduct : 11 ^ j * start ≤ extendedExteriorLimit2446 + 1 :=
        (Nat.le_div_iff_mul_le hStartPos).mp hPow
      rw [Nat.mul_comm (11 ^ j) start, ← hForm] at hProduct
      omega
  apply List.mem_flatMap.mpr
  refine ⟨a, List.mem_range'_1.mpr ⟨ha, by omega⟩, ?_⟩
  apply List.mem_filter.mpr
  refine ⟨List.mem_map.mpr ⟨j, List.mem_range'_1.mpr ⟨hjLower, ?_⟩, ?_⟩, decide_eq_true hMod⟩
  · change j < elevenStart start + (Nat.log 11 upper + 1 - elevenStart start)
    omega
  · rw [← hForm]
    exact Nat.add_sub_cancel p 1

private instance (p a : ℕ) : Decidable (FermatCheck p a 128) := by
  unfold FermatCheck
  infer_instance

private def fourCoreWitnessCheck (p : ℕ) : SuccessorWitness2446 → Bool
  | .included => fourCoreExteriorTree2446.contains p
  | .factor d => decide (1 < d ∧ d < p ∧ d ∣ p)
  | .fermat a => decide (0 < a ∧ a < p ∧ FermatCheck p a 128)

private theorem four_core_successor_mem_of_witness {p : ℕ} {witness : SuccessorWitness2446}
    (hCheck : fourCoreWitnessCheck p witness = true) (hp : p.Prime) :
    p ∈ fourCoreExteriorPrimes2446 := by
  cases witness with
  | included => exact CoreTree.mem_of_contains hCheck
  | factor d =>
    have ⟨hdOne, hdLt, hd⟩ : 1 < d ∧ d < p ∧ d ∣ p := of_decide_eq_true hCheck
    exact ((hp.eq_one_or_self_of_dvd d hd).elim hdOne.ne' hdLt.ne).elim
  | fermat a =>
    have ⟨haPos, haLt, hFermat⟩ : 0 < a ∧ a < p ∧ FermatCheck p a 128 :=
      of_decide_eq_true hCheck
    exact (not_prime_of_fermat_check haPos haLt hFermat hp).elim

/-- Check one witness for each new successor in the computed order. -/
def verifyFourCoreSuccessorRows2446 : List ℕ → List SuccessorWitness2446 → Bool
  | [], [] => true
  | p :: ps, witness :: witnesses =>
    fourCoreWitnessCheck p witness && verifyFourCoreSuccessorRows2446 ps witnesses
  | _, _ => false

private theorem four_core_successor_mem_of_rows {ps : List ℕ} {rows : List SuccessorWitness2446}
    {p : ℕ} (hCheck : verifyFourCoreSuccessorRows2446 ps rows = true)
    (hpMem : p ∈ ps) (hp : p.Prime) : p ∈ fourCoreExteriorPrimes2446 := by
  induction ps generalizing rows with
  | nil => simp at hpMem
  | cons q qs ih =>
    cases rows with
    | nil => simp [verifyFourCoreSuccessorRows2446] at hCheck
    | cons witness witnesses =>
      obtain ⟨hWitness, hTail⟩ := Bool.and_eq_true_iff.mp hCheck
      rcases List.mem_cons.mp hpMem with rfl | hMem
      · exact four_core_successor_mem_of_witness hWitness hp
      · exact ih hTail hMem

/-- All eligible prime successors in the new interval are catalogued for these bases. -/
def FourCoreSuccessorBasesCovered2446 (bases : List ℕ) : Prop :=
  ∀ {A a j p : ℕ}, A ∈ bases → 1 ≤ a → p.Prime → extendedExteriorLimit2446 < p →
    p % 3 = 1 → p ≤ fourCoreExteriorLimit2446 → p + 1 = 2 ^ a * 11 ^ j * A → p ∈ fourCoreExteriorPrimes2446

theorem four_core_successor_bases_covered_of_rows2446 {bases : List ℕ} {rows : List SuccessorWitness2446}
    (hCheck : verifyFourCoreSuccessorRows2446 (bases.flatMap fourCoreSuccessorCandidates2446) rows = true) :
    FourCoreSuccessorBasesCovered2446 bases := by
  intro A a j p hA ha hp hLower hMod hLimit hEq
  have hCandidate := four_core_successor_mem_candidates ha hLower hMod hLimit hEq
  exact four_core_successor_mem_of_rows hCheck (List.mem_flatMap.mpr ⟨A, hA, hCandidate⟩) hp

theorem four_core_successor_bases_append2446 {left right : List ℕ}
    (hLeft : FourCoreSuccessorBasesCovered2446 left) (hRight : FourCoreSuccessorBasesCovered2446 right) :
    FourCoreSuccessorBasesCovered2446 (left ++ right) := by
  intro A a j p hA ha hp hLower hMod hLimit hEq
  rcases List.mem_append.mp hA with hA | hA
  · exact hLeft hA ha hp hLower hMod hLimit hEq
  · exact hRight hA ha hp hLower hMod hLimit hEq

#print axioms four_core_successor_bases_covered_of_rows2446

end OMA.Erdos1052Z11FourCoreSuccessorChecks2446
