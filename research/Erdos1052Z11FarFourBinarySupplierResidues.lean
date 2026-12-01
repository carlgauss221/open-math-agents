import Erdos1052Z11FarLowerBinaryCatalog
import Erdos1052Z11FarBinarySuccessorResidues52109
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarFourBinarySupplierResidues

open OMA.Erdos1052Z11FarLowerBinaryCatalog (farLowerBinaryHalfIndices)
open OMA.Erdos1052Z11NestedSophieDivisibility (sophieMinus sophiePlus)
open private raw_sophie_blocks_ge from Erdos1052Z11AtLeastTwoLargeNonseeds
open private shift_not_dvd_of_residue_margin from Erdos1052Z11BinarySuccessorResidues14203

set_option maxRecDepth 18000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 15000

private def RawBlockResidues (F : ℕ) : Prop :=
  F % 11 ^ 4 ≠ 1 ∧ F % 11 ^ 4 ≠ 5 ∧ F.Coprime 6 ∧
    F % 11 ^ 260 + 10 * 11 ^ 3 * 10 ^ 239 < 11 ^ 260

private instance (F : ℕ) : Decidable (RawBlockResidues F) := by
  unfold RawBlockResidues
  infer_instance

private def rowCheck (s : ℕ) : Bool :=
  decide (2657 ≤ s ∧ RawBlockResidues (sophieMinus s) ∧ RawBlockResidues (sophiePlus s))

private def residueBlocks : List (List ℕ) :=
  ([0, 8, 16, 24, 32, 40, 48, 56, 64, 72, 80, 88] : List ℕ).map
    (fun i => (farLowerBinaryHalfIndices.drop i).take 8)

private theorem residue_blocks_cover : residueBlocks.flatten = farLowerBinaryHalfIndices := by
  decide +kernel

private theorem residue_blocks_checked : residueBlocks.all (fun xs => xs.all rowCheck) = true := by
  simp only [residueBlocks, List.map_cons, List.map_nil, List.all_cons, List.all_nil, Bool.and_eq_true_iff]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem row_checked {s : ℕ} (hs : s ∈ farLowerBinaryHalfIndices) :
    2657 ≤ s ∧ RawBlockResidues (sophieMinus s) ∧ RawBlockResidues (sophiePlus s) := by
  have hAll : farLowerBinaryHalfIndices.all rowCheck = true := by
    rw [← residue_blocks_cover, List.all_flatten]
    exact residue_blocks_checked
  exact of_decide_eq_true (List.all_eq_true.mp hAll s hs)

theorem far_lower_binary_half_index_ge_2657 {s : ℕ} (hs : s ∈ farLowerBinaryHalfIndices) :
    2657 ≤ s := (row_checked hs).1

private theorem block_residues {s F : ℕ} (hs : s ∈ farLowerBinaryHalfIndices)
    (hSign : F = sophieMinus s ∨ F = sophiePlus s) : RawBlockResidues F := by
  rcases hSign with rfl | rfl
  · exact (row_checked hs).2.1
  · exact (row_checked hs).2.2

private theorem block_size {s F : ℕ} (hs : s ∈ farLowerBinaryHalfIndices)
    (hSign : F = sophieMinus s ∨ F = sophiePlus s) : (2 : ℕ) ^ 2656 ≤ F := by
  have hsLo := far_lower_binary_half_index_ge_2657 hs
  obtain ⟨hMinus, hPlus⟩ := raw_sophie_blocks_ge (by omega : 3 ≤ s)
  have hPow : (2 : ℕ) ^ 2656 ≤ 2 ^ (s - 1) := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
  rcases hSign with rfl | rfl
  · exact hPow.trans hMinus
  · exact hPow.trans hPlus

private theorem block_shift_not_dvd {s F z : ℕ} (hs : s ∈ farLowerBinaryHalfIndices)
    (hSign : F = sophieMinus s ∨ F = sophiePlus s)
    (hz : 0 < z) (hzHi : z ≤ 10 * 11 ^ 3 * 10 ^ 239) : ¬ (11 : ℕ) ^ 260 ∣ F + z :=
  shift_not_dvd_of_residue_margin hz hzHi (block_residues hs hSign).2.2.2

private theorem pair_residue_of_successors {M d p u F : ℕ}
    (hF : F = d * p * u) (hp : M ∣ p + 1) (hu : M ∣ u + 1) : F ≡ d [MOD M] := by
  have hpMod : p + 1 ≡ 0 [MOD M] := Nat.modEq_zero_iff_dvd.mpr hp
  have huMod : u + 1 ≡ 0 [MOD M] := Nat.modEq_zero_iff_dvd.mpr hu
  have hTail : p * u + (u + 1) ≡ p * u [MOD M] := by
    simpa only [Nat.add_zero] using (Nat.ModEq.refl (p * u)).add huMod
  have hLead : p * u + (u + 1) ≡ 1 [MOD M] := by
    simpa only [Nat.add_mul, Nat.one_mul, Nat.zero_mul, Nat.zero_add, Nat.add_assoc] using
      (hpMod.mul (Nat.ModEq.refl u)).add (Nat.ModEq.refl 1)
  rw [hF, Nat.mul_assoc]
  simpa only [Nat.mul_one] using (Nat.ModEq.refl d).mul (hTail.symm.trans hLead)

/-- One member of a two-prime raw block carries at most three powers of eleven. -/
theorem raw_sophie_pair_has_low_valuation {s d p u F : ℕ}
    (hs : s ∈ farLowerBinaryHalfIndices) (hSign : F = sophieMinus s ∨ F = sophiePlus s)
    (hd : 0 < d) (hdHi : d ≤ 5) (hF : F = d * p * u) :
    padicValNat 11 (p + 1) ≤ 3 ∨ padicValNat 11 (u + 1) ≤ 3 := by
  obtain ⟨hOne, hFive, hCoprime, _⟩ := block_residues hs hSign
  have hdF : d ∣ F := by rw [hF]; exact (dvd_mul_right d p).trans (dvd_mul_right _ u)
  have hdList : d ∈ ([1, 2, 3, 4, 5] : List ℕ) := by simp; omega
  have hdCases := (by decide : ∀ c ∈ ([1, 2, 3, 4, 5] : List ℕ), c.Coprime 6 → c = 1 ∨ c = 5)
    d hdList (hCoprime.coprime_dvd_left hdF)
  by_contra hBoth
  have hp : (11 : ℕ) ^ 4 ∣ p + 1 :=
    (pow_dvd_pow 11 (show 4 ≤ padicValNat 11 (p + 1) by omega)).trans pow_padicValNat_dvd
  have hu : (11 : ℕ) ^ 4 ∣ u + 1 :=
    (pow_dvd_pow 11 (show 4 ≤ padicValNat 11 (u + 1) by omega)).trans pow_padicValNat_dvd
  have hMod := pair_residue_of_successors hF hp hu
  change F % (11 : ℕ) ^ 4 = d % 11 ^ 4 at hMod
  rw [Nat.mod_eq_of_lt (hdHi.trans_lt (by decide : (5 : ℕ) < 11 ^ 4))] at hMod
  exact hdCases.elim (fun h => hOne (hMod.trans h)) (fun h => hFive (hMod.trans h))

/-- The two low-valuation terms cannot both exceed the square-root cutoff. -/
theorem one_small_of_low_binary_successor_pair {p q : ℕ}
    (hp : padicValNat 11 (p + 1) ≤ 3) (hq : padicValNat 11 (q + 1) ≤ 3)
    (hBound : (p + 1) * (q + 1) ≤
      4 * 11 ^ (padicValNat 11 (p + 1) + padicValNat 11 (q + 1)) * 10 ^ 478) :
    p ≤ 2 * 11 ^ 3 * 10 ^ 239 ∨ q ≤ 2 * 11 ^ 3 * 10 ^ 239 := by
  let H := (2 : ℕ) * 11 ^ 3 * 10 ^ 239
  have hExp : padicValNat 11 (p + 1) + padicValNat 11 (q + 1) ≤ 6 := by omega
  have hUpper : (p + 1) * (q + 1) ≤ H * H := calc
    _ ≤ 4 * 11 ^ (padicValNat 11 (p + 1) + padicValNat 11 (q + 1)) * 10 ^ 478 := hBound
    _ ≤ 4 * 11 ^ 6 * 10 ^ 478 := Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hExp))
    _ = _ := by decide +kernel
  by_contra hNeither
  change ¬ (p ≤ H ∨ q ≤ H) at hNeither
  have hpL : H ≤ p + 1 := by omega
  have hqL : H < q + 1 := by omega
  have hPos : 0 < H := by decide +kernel
  exact hUpper.not_gt ((Nat.mul_lt_mul_of_pos_left hqL hPos).trans_le
    (Nat.mul_le_mul_right (q + 1) hpL))

/-- The raw block and the smaller partner force an incompatible shift at eleven. -/
theorem raw_sophie_pair_small_partner_impossible {s d p u F : ℕ}
    (hs : s ∈ farLowerBinaryHalfIndices) (hSign : F = sophieMinus s ∨ F = sophiePlus s)
    (hd : 0 < d) (hdHi : d ≤ 5) (hp : 0 < p) (hF : F = d * p * u)
    (hpVal : padicValNat 11 (p + 1) ≤ 3) (hpSize : p ≤ 2 * 11 ^ 3 * 10 ^ 239)
    (hProduct : (p + 1) * (u + 1) ≤
      4 * 11 ^ (padicValNat 11 (p + 1) + padicValNat 11 (u + 1)) * 10 ^ 478) : False := by
  have hLo := block_size hs hSign
  have huVal : 260 ≤ padicValNat 11 (u + 1) := by
    by_contra hLow
    have hExp : padicValNat 11 (p + 1) + padicValNat 11 (u + 1) ≤ 262 := by omega
    have hUpper : F < (2 : ℕ) ^ 2656 := calc
      _ = d * (p * u) := hF.trans (Nat.mul_assoc _ _ _)
      _ ≤ 5 * ((p + 1) * (u + 1)) := Nat.mul_le_mul hdHi (Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _))
      _ ≤ 5 * (4 * 11 ^ (padicValNat 11 (p + 1) + padicValNat 11 (u + 1)) * 10 ^ 478) :=
        Nat.mul_le_mul_left 5 hProduct
      _ ≤ 5 * (4 * 11 ^ 262 * 10 ^ 478) := Nat.mul_le_mul_left 5
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right (by decide) hExp)))
      _ < _ := by decide +kernel
    exact hUpper.not_ge hLo
  have huDvd : (11 : ℕ) ^ 260 ∣ u + 1 := (pow_dvd_pow 11 huVal).trans pow_padicValNat_dvd
  have hCorrection : d * p ≤ 10 * 11 ^ 3 * 10 ^ 239 := calc
    _ ≤ 5 * (2 * 11 ^ 3 * 10 ^ 239) := Nat.mul_le_mul hdHi hpSize
    _ = _ := by rw [← Nat.mul_assoc, ← Nat.mul_assoc]
  refine block_shift_not_dvd hs hSign (Nat.mul_pos hd hp) hCorrection ?_
  have hShift : F + d * p = d * p * (u + 1) := by rw [hF, Nat.mul_add, Nat.mul_one]
  rw [hShift]
  exact huDvd.mul_left (d * p)

/-- A singleton raw block already violates the large-factor-free successor bound. -/
theorem raw_sophie_singleton_impossible {s d p F : ℕ}
    (hs : s ∈ farLowerBinaryHalfIndices) (hSign : F = sophieMinus s ∨ F = sophiePlus s)
    (hd : 0 < d) (hdHi : d ≤ 5) (hF : F = d * p)
    (hBound : p + 1 ≤ 2 * 11 ^ (padicValNat 11 (p + 1)) * 10 ^ 478) : False := by
  have hLo := block_size hs hSign
  have hpVal : 260 ≤ padicValNat 11 (p + 1) := by
    by_contra! hLow
    have hExp : padicValNat 11 (p + 1) ≤ 259 := by omega
    have hUpper : F < (2 : ℕ) ^ 2656 := calc
      _ = d * p := hF
      _ ≤ 5 * (p + 1) := Nat.mul_le_mul hdHi (Nat.le_succ _)
      _ ≤ 5 * (2 * 11 ^ (padicValNat 11 (p + 1)) * 10 ^ 478) := Nat.mul_le_mul_left 5 hBound
      _ ≤ 5 * (2 * 11 ^ 259 * 10 ^ 478) := Nat.mul_le_mul_left 5
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) hExp)))
      _ < _ := by decide +kernel
    exact hUpper.not_ge hLo
  have hpDvd : (11 : ℕ) ^ 260 ∣ p + 1 := (pow_dvd_pow 11 hpVal).trans pow_padicValNat_dvd
  refine block_shift_not_dvd hs hSign hd (hdHi.trans (by decide)) ?_
  have hShift : F + d = d * (p + 1) := by rw [hF, Nat.mul_add, Nat.mul_one]
  rw [hShift]
  exact hpDvd.mul_left d

#print axioms far_lower_binary_half_index_ge_2657
#print axioms raw_sophie_pair_has_low_valuation
#print axioms one_small_of_low_binary_successor_pair
#print axioms raw_sophie_pair_small_partner_impossible
#print axioms raw_sophie_singleton_impossible

end OMA.Erdos1052Z11FarFourBinarySupplierResidues
