import Mathlib.Data.Nat.ModEq

/-! A residue criterion for either factor in a divided terminal product. -/

namespace OMA.Erdos1052Z11TerminalProductGap

private theorem add_residue_le {H x M : ℕ} (hM : 0 < M) (hDiv : M ∣ H + x) :
    (M - H % M) % M ≤ x := by
  let g := (M - H % M) % M
  have hg : g < M := Nat.mod_lt _ hM
  have hSum : H % M + (M - H % M) = M := by
    have hRem := Nat.mod_lt H hM
    omega
  have hCanonical : H + g ≡ 0 [MOD M] := by
    change (H + (M - H % M) % M) % M = 0 % M
    rw [Nat.add_mod_mod, ← Nat.mod_add_mod H M (M - H % M), hSum, Nat.mod_self, Nat.zero_mod]
  have hEqual := Nat.ModEq.add_left_cancel' H
    (hCanonical.trans hDiv.modEq_zero_nat.symm)
  change g % M = x % M at hEqual
  rw [Nat.mod_eq_of_lt hg] at hEqual
  exact hEqual.le.trans (Nat.mod_le _ _)

/-- If one of the two indicated factors supplies a large divisor, the
divided product satisfies both a size bound and a residue-gap bound. -/
theorem terminal_product_gap_excludes {H0 v u z s k C M : ℕ}
    (hM : 2 ≤ M) (hPositive : 0 < H0 + v)
    (hProduct : H0 + v = u * z * s * k) (hv : v ≤ C)
    (hSource : M ∣ k ∨ M ∣ z + 1)
    (hCheck : H0 + C < M - 1 ∨
      C + (H0 + C) / (M - 1) < (M - H0 % M) % M) : False := by
  have hCap : H0 + v ≤ H0 + C := Nat.add_le_add_left hv _
  have hFinish {x : ℕ} (hSize : M - 1 ≤ H0 + v)
      (hx : x ≤ C + (H0 + C) / (M - 1)) (hDiv : M ∣ H0 + x) : False := by
    rcases hCheck with hSmall | hGap
    · exact hSmall.not_ge (hSize.trans hCap)
    · exact hGap.not_ge ((add_residue_le (by omega) hDiv).trans hx)
  rcases hSource with hk | hz
  · have hDiv : M ∣ H0 + v := hProduct.symm ▸ dvd_mul_of_dvd_right hk _
    have hSize : M - 1 ≤ H0 + v := (Nat.sub_le _ _).trans (Nat.le_of_dvd hPositive hDiv)
    exact hFinish hSize (hv.trans (Nat.le_add_right _ _)) hDiv
  · let L := u * s * k
    have hProdZ : H0 + v = z * L := by
      rw [hProduct]
      dsimp only [L]
      ac_rfl
    have hL : 0 < L := by
      by_contra! h
      have hZero : L = 0 := by omega
      rw [hProdZ, hZero, Nat.mul_zero] at hPositive
      omega
    have hZ : M - 1 ≤ z :=
      Nat.sub_le_of_le_add (Nat.le_of_dvd (Nat.succ_pos _) hz)
    have hMul : (M - 1) * L ≤ H0 + v := hProdZ.symm ▸ Nat.mul_le_mul_right L hZ
    have hLSize : M - 1 ≤ (M - 1) * L := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left (M - 1) (show 1 ≤ L by omega)
    have hLBound : L ≤ (H0 + C) / (M - 1) :=
      (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_comm]; exact hMul.trans hCap)
    have hSumEq : H0 + (v + L) = (z + 1) * L := by
      rw [← Nat.add_assoc, hProdZ, Nat.add_mul, Nat.one_mul]
    have hDvd : M ∣ H0 + (v + L) := hSumEq.symm ▸ dvd_mul_of_dvd_left hz L
    exact hFinish (hLSize.trans hMul) (Nat.add_le_add hv hLBound) hDvd

#print axioms terminal_product_gap_excludes

end OMA.Erdos1052Z11TerminalProductGap
