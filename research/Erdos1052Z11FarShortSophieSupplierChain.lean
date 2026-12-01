import Erdos1052Z11SixLargeElevenSupplier

namespace OMA.Erdos1052Z11FarShortSophieSupplierChain

open OMA.Erdos1052Z11SixLargeElevenSupplier (ShortSuccessorChain)

set_option maxRecDepth 6000
set_option maxHeartbeats 2000000

private def AffineSupplierEquation (F p k : ℕ) : Prop :=
  ∃ A D : ℕ, 0 < D ∧ A ≤ k * D ∧ F + A = D * p

private theorem affine_supplier_step {F p q k : ℕ}
    (hEquation : AffineSupplierEquation F p k) (hDvd : q ∣ p + 1) :
    AffineSupplierEquation F q (k + 1) := by
  obtain ⟨A, D, hD, hA, hEq⟩ := hEquation
  obtain ⟨c, hc⟩ := hDvd
  have hcPos : 0 < c := Nat.pos_of_ne_zero fun hZero =>
    Nat.succ_ne_zero p (by simpa only [hZero, Nat.mul_zero] using hc)
  refine ⟨A + D, D * c, Nat.mul_pos hD hcPos, ?_, ?_⟩
  · calc
      A + D ≤ k * D + D := Nat.add_le_add_right hA D
      _ = (k + 1) * D := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ (k + 1) * (D * c) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right D hcPos)
  · calc
      F + (A + D) = D * p + D := by rw [← Nat.add_assoc, hEq]
      _ = D * (p + 1) := by rw [Nat.mul_add, Nat.mul_one]
      _ = D * (q * c) := by rw [hc]
      _ = (D * c) * q := by ac_rfl

/-- Each step adds at most one copy of the resulting positive multiplier. -/
theorem short_successor_chain_affine {F p r : ℕ}
    (hF : 0 < F) (hpF : p ∣ F) (hChain : ShortSuccessorChain r p) :
    ∃ A D : ℕ, 0 < D ∧ A ≤ 3 * D ∧ F + A = D * r := by
  obtain ⟨d, hd⟩ := hpF
  have hdPos : 0 < d := Nat.pos_of_ne_zero fun hZero =>
    hF.ne' (by simpa only [hZero, Nat.mul_zero] using hd)
  have hStart : AffineSupplierEquation F p 0 :=
    ⟨0, d, hdPos, Nat.zero_le _, by simpa only [Nat.add_zero, Nat.mul_comm] using hd⟩
  have widen {k : ℕ} (hk : k ≤ 3) (hs : AffineSupplierEquation F r k) :
      AffineSupplierEquation F r 3 := by
    obtain ⟨A, D, hD, hA, hEq⟩ := hs
    exact ⟨A, D, hD, hA.trans (Nat.mul_le_mul_right _ hk), hEq⟩
  change AffineSupplierEquation F r 3
  rcases hChain with ⟨_, hrp⟩ | ⟨q, _, _, hrq, hqp⟩ | ⟨q, s, _, _, _, hrq, hqs, hsp⟩
  · exact widen (k := 1) (by decide) (affine_supplier_step hStart hrp)
  · exact widen (k := 2) (by decide) (affine_supplier_step (affine_supplier_step hStart hqp) hrq)
  · exact affine_supplier_step (affine_supplier_step (affine_supplier_step hStart hsp) hqs) hrq

/-- A short correction to an affine supplier equation cannot meet the terminal binary weight. -/
theorem no_affine_sophie_supplier {m L F r A D : ℕ}
    (hLLo : m / 4 + 8 ≤ L) (hLHi : L ≤ m / 2)
    (hF : F ≤ 2 ^ (m / 2 + 1)) (hMod : F % 2 ^ (m / 4) = 1)
    (hWeight : 2 ^ L ∣ r + 1) (hD : 0 < D) (hA : A ≤ 3 * D)
    (hEquation : F + A = D * r) : False := by
  have hPred : (2 : ℕ) ^ (L - 1) * 2 = 2 ^ L := by
    rw [← Nat.pow_succ, show (L - 1).succ = L by omega]
  have hSize := Nat.le_of_dvd (Nat.succ_pos r) hWeight
  rw [← hPred] at hSize
  have hFour : 4 ≤ (2 : ℕ) ^ (L - 1) :=
    (by decide : (4 : ℕ) ≤ 2 ^ 2).trans (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))
  have hr : (2 : ℕ) ^ (L - 1) + 3 ≤ r := by omega
  have hTimes := Nat.mul_le_mul_right D hr
  rw [Nat.add_mul, Nat.mul_comm r D, ← hEquation] at hTimes
  have hFloor : (2 : ℕ) ^ (L - 1) * D ≤ F := by omega
  let k := m / 2 - L + 2
  have hExponent : L - 1 + k = m / 2 + 1 := by dsimp only [k]; omega
  have hCeiling : (2 : ℕ) ^ (L - 1) * D ≤ 2 ^ (L - 1) * 2 ^ k := calc
    _ ≤ F := hFloor
    _ ≤ 2 ^ (m / 2 + 1) := hF
    _ = _ := by rw [← Nat.pow_add, hExponent]
  have hDLimit : D ≤ 2 ^ k := Nat.le_of_mul_le_mul_left hCeiling (Nat.pow_pos Nat.zero_lt_two)
  have hExpandF : F = 2 ^ (m / 4) * (F / 2 ^ (m / 4)) + 1 := calc
    _ = F % 2 ^ (m / 4) + 2 ^ (m / 4) * (F / 2 ^ (m / 4)) := (Nat.mod_add_div _ _).symm
    _ = _ := by rw [hMod, Nat.add_comm 1]
  have hExpand : D * (r + 1) = 2 ^ (m / 4) * (F / 2 ^ (m / 4)) + (1 + A + D) := calc
    _ = F + A + D := by rw [Nat.mul_add, Nat.mul_one, ← hEquation]
    _ = (2 ^ (m / 4) * (F / 2 ^ (m / 4)) + 1) + A + D :=
      congrArg (fun x : ℕ => x + A + D) hExpandF
    _ = _ := by ac_rfl
  have hShortWeight : 2 ^ (m / 4) ∣ r + 1 :=
    (Nat.pow_dvd_pow 2 (show m / 4 ≤ L by omega)).trans hWeight
  have hResidue : 2 ^ (m / 4) ∣ 1 + A + D := by
    apply (Nat.dvd_add_iff_right (Nat.dvd_mul_right _ _)).mpr
    rw [← hExpand]
    exact Nat.dvd_mul_left_of_dvd hShortWeight D
  have hGap : 3 + k < m / 4 := by dsimp only [k]; omega
  have hResidueSmall : 1 + A + D < 2 ^ (m / 4) := calc
    _ ≤ 5 * D := by omega
    _ ≤ 8 * D := Nat.mul_le_mul_right _ (by decide)
    _ ≤ 8 * 2 ^ k := Nat.mul_le_mul_left _ hDLimit
    _ = 2 ^ (3 + k) := by rw [show (8 : ℕ) = 2 ^ 3 by decide, ← Nat.pow_add]
    _ < _ := Nat.pow_lt_pow_right (by decide) hGap
  exact hResidueSmall.not_ge (Nat.le_of_dvd (by omega) hResidue)

/-- A Sophie factor with the given residue cannot supply a heavy terminal in one to three steps. -/
theorem no_short_sophie_supplier_chain_of_weight {m L F p r : ℕ}
    (hLLo : m / 4 + 8 ≤ L) (hLHi : L ≤ m / 2)
    (hF : F ≤ 2 ^ (m / 2 + 1)) (hMod : F % 2 ^ (m / 4) = 1)
    (hpF : p ∣ F) (hWeight : 2 ^ L ∣ r + 1) :
    ¬ ShortSuccessorChain r p := by
  intro hChain
  have hFPos : 0 < F := by
    by_contra! hZero
    have hEq : F = 0 := by omega
    simp [hEq] at hMod
  obtain ⟨A, D, hD, hA, hEquation⟩ := short_successor_chain_affine hFPos hpF hChain
  exact no_affine_sophie_supplier hLLo hLHi hF hMod hWeight hD hA hEquation

theorem no_short_sophie_supplier_chain_at_quarter_plus_eight {m F p r : ℕ}
    (hm : 32 ≤ m) (hF : F ≤ 2 ^ (m / 2 + 1)) (hMod : F % 2 ^ (m / 4) = 1)
    (hpF : p ∣ F) (hWeight : 2 ^ (m / 4 + 8) ∣ r + 1) :
    ¬ ShortSuccessorChain r p :=
  no_short_sophie_supplier_chain_of_weight (Nat.le_refl _) (by omega) hF hMod hpF hWeight

theorem no_short_sophie_supplier_chain_of_three_eighths {m F p r : ℕ}
    (hm : 26530 ≤ m) (hF : F ≤ 2 ^ (m / 2 + 1)) (hMod : F % 2 ^ (m / 4) = 1)
    (hpF : p ∣ F) (hWeight : 2 ^ (3 * m / 8 - 655) ∣ r + 1) :
    ¬ ShortSuccessorChain r p :=
  no_short_sophie_supplier_chain_of_weight (by omega) (by omega) hF hMod hpF hWeight

#print axioms short_successor_chain_affine
#print axioms no_affine_sophie_supplier
#print axioms no_short_sophie_supplier_chain_of_weight
#print axioms no_short_sophie_supplier_chain_at_quarter_plus_eight
#print axioms no_short_sophie_supplier_chain_of_three_eighths

end OMA.Erdos1052Z11FarShortSophieSupplierChain
