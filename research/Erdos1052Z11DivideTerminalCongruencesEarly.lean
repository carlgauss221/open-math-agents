import Erdos1052Z11DividedLatticeDataEarly
import Mathlib.Tactic.Ring

namespace OMA.Erdos1052Z11DivideTerminalCongruencesEarly

open OMA.Erdos1052Z11DividedLatticeDataEarly
  (earlyTerminalSeedQuotient earlyTerminalSeedRemainder earlyTerminalOddPartCap
    earlyTerminalCorrectionProductCap earlyTerminalCorrectionResidue earlyTerminalDividedQuotient)

/-- A known power of eleven in the terminal odd part removes that power from both supplier
congruences and bounds the divided variables. -/
theorem divide_terminal_congruences_early {e w lo q t : ℕ}
    (hq : 0 < q) (hPow : 11 ^ lo ∣ q) (hDvd : q ∣ earlyTerminalSeedQuotient e w + t)
    (hProduct : t * q ≤ earlyTerminalCorrectionProductCap e w)
    (hqBound : q ≤ earlyTerminalOddPartCap e w) :
    ∃ u v : ℕ, q = 11 ^ lo * u ∧ t = earlyTerminalCorrectionResidue e w lo + 11 ^ lo * v ∧
      0 < u ∧ u ≤ earlyTerminalOddPartCap e w / 11 ^ lo ∧
      t * u ≤ earlyTerminalCorrectionProductCap e w / 11 ^ lo ∧
      v * u ≤ earlyTerminalCorrectionProductCap e w / (11 ^ lo) ^ 2 ∧
      earlyTerminalCorrectionResidue e w lo ≤ earlyTerminalCorrectionProductCap e w / 11 ^ lo ∧
      (∀ {a : ℕ}, lo ≤ a → 11 ^ a ∣ earlyTerminalSeedQuotient e w + t →
        11 ^ (a - lo) ∣ earlyTerminalDividedQuotient e w lo + v) ∧
      (∀ {a s : ℕ}, lo ≤ a → Int.ModEq (11 ^ a)
        ((2 ^ w : ℤ) * ((t : ℤ) * (q : ℤ)) -
          (earlyTerminalSeedRemainder e w : ℤ) * (q : ℤ) + (s : ℤ) * (q : ℤ) - (t : ℤ))
        (earlyTerminalSeedQuotient e w : ℤ) → Int.ModEq (11 ^ (a - lo))
        ((2 ^ w : ℤ) * ((t : ℤ) * (u : ℤ)) -
          (earlyTerminalSeedRemainder e w : ℤ) * (u : ℤ) + (s : ℤ) * (u : ℤ) - (v : ℤ))
        (earlyTerminalDividedQuotient e w lo : ℤ)) := by
  let D : ℕ := 11 ^ lo
  let H := earlyTerminalSeedQuotient e w
  let R := earlyTerminalSeedRemainder e w
  let Q := earlyTerminalOddPartCap e w
  let V := earlyTerminalCorrectionProductCap e w
  let t0 := earlyTerminalCorrectionResidue e w lo
  let H0 := earlyTerminalDividedQuotient e w lo
  have hD : 0 < D := Nat.pow_pos (by decide)
  have hHDiv : D ∣ H + t := hPow.trans hDvd
  obtain ⟨u, hqEq⟩ := hPow
  change q = D * u at hqEq
  have hu : 0 < u := Nat.pos_of_ne_zero fun huZero => by simp [hqEq, huZero] at hq
  have hComplement : Nat.ModEq D (H % D + (D - H % D)) 0 := by
    rw [Nat.add_sub_of_le (Nat.mod_lt H hD).le]
    exact Nat.modEq_zero_iff_dvd.mpr (dvd_refl D)
  have hResidue : Nat.ModEq D (H + t0) 0 :=
    ((Nat.mod_modEq H D).symm.add (Nat.mod_modEq (D - H % D) D)).trans hComplement
  have hModT : Nat.ModEq D t t0 := Nat.ModEq.add_left_cancel' H
    ((Nat.modEq_zero_iff_dvd.mpr hHDiv).trans hResidue.symm)
  have ht0Lt : t0 < D := Nat.mod_lt _ hD
  have htRemainder : t % D = t0 := by
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt ht0Lt] using hModT
  let v := t / D
  have htEq : t = t0 + D * v := calc
    t = t % D + D * v := (Nat.mod_add_div t D).symm
    _ = _ := by rw [htRemainder]
  have hH0Eq : D * H0 = H + t0 := Nat.mul_div_cancel' (Nat.modEq_zero_iff_dvd.mp hResidue)
  have hHV : H + t = D * (H0 + v) := calc
    _ = (H + t0) + D * v := by rw [htEq, Nat.add_assoc]
    _ = _ := by rw [← hH0Eq, Nat.mul_add]
  have huQ : u ≤ Q / D := by
    apply (Nat.le_div_iff_mul_le hD).mpr
    rw [Nat.mul_comm, ← hqEq]
    exact hqBound
  have htu : t * u ≤ V / D := (Nat.le_div_iff_mul_le hD).mpr (calc
    (t * u) * D = t * q := by rw [hqEq]; ac_rfl
    _ ≤ V := hProduct)
  have hvt : D * v ≤ t := htEq.symm ▸ Nat.le_add_left _ _
  have hvu : v * u ≤ V / D ^ 2 := (Nat.le_div_iff_mul_le (Nat.pow_pos hD)).mpr (calc
    (v * u) * D ^ 2 = (D * v) * q := by rw [hqEq, pow_two]; ac_rfl
    _ ≤ t * q := Nat.mul_le_mul_right q hvt
    _ ≤ V := hProduct)
  have ht0Le : t0 ≤ t := htEq.symm ▸ Nat.le_add_right _ _
  have htLe : t ≤ t * u := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left t (Nat.succ_le_of_lt hu)
  have ht0Bound : t0 ≤ V / D := ht0Le.trans (htLe.trans htu)
  have hPower {a : ℕ} (hLo : lo ≤ a) : (11 : ℕ) ^ a = D * 11 ^ (a - lo) := by
    dsimp only [D]
    rw [← pow_add, Nat.add_sub_of_le hLo]
  refine ⟨u, v, hqEq, htEq, hu, huQ, htu, hvu, ht0Bound, ?_, ?_⟩
  · intro a hLo hRaw
    change 11 ^ a ∣ H + t at hRaw
    rw [hPower hLo, hHV] at hRaw
    exact Nat.dvd_of_mul_dvd_mul_left hD hRaw
  · intro a s hLo hRaw
    have hDInt : (D : ℤ) ≠ 0 := by exact_mod_cast hD.ne'
    have hPowerInt : (11 : ℤ) ^ a = (D : ℤ) * 11 ^ (a - lo) := by exact_mod_cast hPower hLo
    have hqInt : (q : ℤ) = (D : ℤ) * (u : ℤ) := by exact_mod_cast hqEq
    have htInt : (t : ℤ) = (t0 : ℤ) + (D : ℤ) * (v : ℤ) := by exact_mod_cast htEq
    have hHInt : (H : ℤ) + (t0 : ℤ) = (D : ℤ) * (H0 : ℤ) := by exact_mod_cast hH0Eq.symm
    change Int.ModEq (11 ^ a)
      ((2 ^ w : ℤ) * ((t : ℤ) * (q : ℤ)) - (R : ℤ) * (q : ℤ) +
        (s : ℤ) * (q : ℤ) - (t : ℤ)) (H : ℤ) at hRaw
    have hAdded := hRaw.add_right (t0 : ℤ)
    have hLeft : (2 ^ w : ℤ) * ((t : ℤ) * (q : ℤ)) - (R : ℤ) * (q : ℤ) +
        (s : ℤ) * (q : ℤ) - (t : ℤ) + (t0 : ℤ) =
        (D : ℤ) * ((2 ^ w : ℤ) * ((t : ℤ) * (u : ℤ)) - (R : ℤ) * (u : ℤ) +
          (s : ℤ) * (u : ℤ) - (v : ℤ)) := by
      rw [hqInt, htInt]
      ring
    rw [hPowerInt, hLeft, hHInt] at hAdded
    exact Int.ModEq.mul_left_cancel' hDInt hAdded

#print axioms divide_terminal_congruences_early

end OMA.Erdos1052Z11DivideTerminalCongruencesEarly
