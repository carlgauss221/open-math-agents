import Erdos1052Z11UniversalSuccessorData2446
import Erdos1052Z11CompositeSeedBlocksThrough1294
import Mathlib.Data.Nat.Log
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11UniversalSuccessorChecks2446

open OMA.Erdos1052Z11UniversalSuccessorData2446
  (exteriorLimit2446 universalExteriorPrimes2446 universalExteriorTree2446)
open OMA.Erdos1052Z11NearExactTenSeedCore (CoreTree)
open private FermatCheck not_prime_of_fermat_check from Erdos1052Z11CompositeSeedBlocksThrough1294

private def admissibleSuccessor (p : ℕ) : Bool :=
  decide (25364273089539473407 ≤ p ∧
    (p ≤ 40937834332561810274 → p = 25364273089539473407 ∨ p = 40509232342592651263) ∧
    p % 3 = 1)

/-- Enumerate the powers of two and eleven that fit the cutoff for one base. -/
def successorCandidates2446 (A : ℕ) : List ℕ :=
  (List.range' 1 ((exteriorLimit2446 + 1) / A).log2).flatMap fun a =>
    let start := 2 ^ a * A
    ((List.range (Nat.log 11 ((exteriorLimit2446 + 1) / start) + 1)).map
      (fun j => start * 11 ^ j - 1)).filter admissibleSuccessor

private theorem successor_mem_candidates2446 {A a j p : ℕ} (ha : 1 ≤ a)
    (hFloor : 25364273089539473407 ≤ p)
    (hClose : p ≤ 40937834332561810274 → p = 25364273089539473407 ∨ p = 40509232342592651263)
    (hMod : p % 3 = 1) (hLimit : p ≤ exteriorLimit2446)
    (hEq : p + 1 = 2 ^ a * 11 ^ j * A) : p ∈ successorCandidates2446 A := by
  let start := 2 ^ a * A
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
  have hPowerTwo : 2 ^ a ≤ (exteriorLimit2446 + 1) / A :=
    (Nat.le_div_iff_mul_le hApos).mpr (hStartBound.trans (Nat.succ_le_succ hLimit))
  have hQuotientPos : 0 < (exteriorLimit2446 + 1) / A :=
    (Nat.pow_pos Nat.zero_lt_two).trans_le hPowerTwo
  have haBound := (Nat.le_log2 hQuotientPos.ne').mpr hPowerTwo
  have hPowerEleven : 11 ^ j ≤ (exteriorLimit2446 + 1) / start := by
    apply (Nat.le_div_iff_mul_le hStartPos).mpr
    rw [Nat.mul_comm (11 ^ j) start, ← hForm]
    exact Nat.succ_le_succ hLimit
  have hjBound := Nat.le_log_of_pow_le (by decide : 1 < 11) hPowerEleven
  apply List.mem_flatMap.mpr
  refine ⟨a, List.mem_range'_1.mpr ⟨ha, by omega⟩, ?_⟩
  apply List.mem_filter.mpr
  refine ⟨List.mem_map.mpr ⟨j, List.mem_range.mpr (Nat.lt_succ_of_le hjBound), ?_⟩,
    decide_eq_true ⟨hFloor, hClose, hMod⟩⟩
  rw [← hForm]
  exact Nat.add_sub_cancel p 1

/-- A catalogue membership test or a certificate of compositeness. -/
inductive SuccessorWitness2446 where
  | included
  | factor (divisor : ℕ)
  | fermat (base : ℕ)

private instance (p a : ℕ) : Decidable (FermatCheck p a 110) := by
  unfold FermatCheck
  infer_instance

private def successorWitnessCheck (p : ℕ) : SuccessorWitness2446 → Bool
  | .included => universalExteriorTree2446.contains p
  | .factor d => decide (1 < d ∧ d < p ∧ d ∣ p)
  | .fermat a => decide (0 < a ∧ a < p ∧ FermatCheck p a 110)

private theorem successor_mem_of_witness {p : ℕ} {witness : SuccessorWitness2446}
    (hCheck : successorWitnessCheck p witness = true) (hp : p.Prime) :
    p ∈ universalExteriorPrimes2446 := by
  cases witness with
  | included => exact CoreTree.mem_of_contains hCheck
  | factor d =>
    have ⟨hdOne, hdLt, hd⟩ : 1 < d ∧ d < p ∧ d ∣ p := of_decide_eq_true hCheck
    exact ((hp.eq_one_or_self_of_dvd d hd).elim hdOne.ne' hdLt.ne).elim
  | fermat a =>
    have ⟨haPos, haLt, hFermat⟩ : 0 < a ∧ a < p ∧ FermatCheck p a 110 :=
      of_decide_eq_true hCheck
    exact (not_prime_of_fermat_check haPos haLt hFermat hp).elim

/-- Check one witness per candidate in the computed order. -/
def verifySuccessorRows2446 : List ℕ → List SuccessorWitness2446 → Bool
  | [], [] => true
  | p :: ps, witness :: witnesses =>
    successorWitnessCheck p witness && verifySuccessorRows2446 ps witnesses
  | _, _ => false

private theorem successor_mem_of_rows {ps : List ℕ} {rows : List SuccessorWitness2446}
    {p : ℕ} (hCheck : verifySuccessorRows2446 ps rows = true) (hpMem : p ∈ ps) (hp : p.Prime) :
    p ∈ universalExteriorPrimes2446 := by
  induction ps generalizing rows with
  | nil => simp at hpMem
  | cons q qs ih =>
    cases rows with
    | nil => simp [verifySuccessorRows2446] at hCheck
    | cons witness witnesses =>
      obtain ⟨hWitness, hTail⟩ := Bool.and_eq_true_iff.mp hCheck
      rcases List.mem_cons.mp hpMem with rfl | hMem
      · exact successor_mem_of_witness hWitness hp
      · exact ih hTail hMem

/-- Every prime of the required form for a base in a checked block is catalogued. -/
def SuccessorBasesCovered2446 (bases : List ℕ) : Prop :=
  ∀ {A a j p : ℕ}, A ∈ bases → 1 ≤ a → p.Prime → 25364273089539473407 ≤ p →
    (p ≤ 40937834332561810274 → p = 25364273089539473407 ∨ p = 40509232342592651263) →
    p % 3 = 1 → p ≤ exteriorLimit2446 → p + 1 = 2 ^ a * 11 ^ j * A → p ∈ universalExteriorPrimes2446

theorem successor_bases_covered_of_rows2446 {bases : List ℕ} {rows : List SuccessorWitness2446}
    (hCheck : verifySuccessorRows2446 (bases.flatMap successorCandidates2446) rows = true) :
    SuccessorBasesCovered2446 bases := by
  intro A a j p hA ha hp hFloor hClose hMod hLimit hEq
  have hCandidate := successor_mem_candidates2446 ha hFloor hClose hMod hLimit hEq
  exact successor_mem_of_rows hCheck (List.mem_flatMap.mpr ⟨A, hA, hCandidate⟩) hp

theorem successor_bases_append2446 {left right : List ℕ}
    (hLeft : SuccessorBasesCovered2446 left) (hRight : SuccessorBasesCovered2446 right) :
    SuccessorBasesCovered2446 (left ++ right) := by
  intro A a j p hA ha hp hFloor hClose hMod hLimit hEq
  rcases List.mem_append.mp hA with hA | hA
  · exact hLeft hA ha hp hFloor hClose hMod hLimit hEq
  · exact hRight hA ha hp hFloor hClose hMod hLimit hEq

#print axioms successor_bases_covered_of_rows2446

end OMA.Erdos1052Z11UniversalSuccessorChecks2446
