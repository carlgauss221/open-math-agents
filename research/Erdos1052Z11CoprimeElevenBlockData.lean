import Erdos1052Z11CoprimeElevenSeedBlocks
import Erdos1052Z11NearElevenBlocks

namespace OMA.Erdos1052Z11CoprimeElevenBlockData

open Erdos1052Z11CoprimeElevenSeedBlocks Erdos1052Z11NearElevenBlocks

private theorem normalized_seed_mul {x : ℕ} (hx : Odd x) :
    122 * ((1 + 11 ^ (2 * x)) / 122) = 1 + 11 ^ (2 * x) := by
  apply Nat.mul_div_cancel'
  have hDiv := hx.nat_add_dvd_pow_add_pow 1 ((11 : ℕ) ^ 2)
  rw [one_pow, ← pow_mul] at hDiv
  exact hDiv

private theorem raw_seed_le_pow (x : ℕ) :
    1 + (11 : ℕ) ^ (2 * x) ≤ 11 ^ (2 * x + 1) := by
  have hPos := Nat.pow_pos (n := 2 * x) (by decide : 0 < (11 : ℕ))
  rw [pow_succ]
  omega

private theorem raw_seed_mod {x : ℕ} (hx : 382 ≤ x) :
    Nat.ModEq (11 ^ 382) (1 + 11 ^ x) 1 := by
  simpa only [Nat.add_zero] using
    (Nat.modEq_zero_iff_dvd.mpr (Nat.pow_dvd_pow 11 hx)).add_left 1

set_option exponentiation.threshold 394 in
/-- Normalize the two nontrivial coprime-index factors and bound all three blocks. -/
theorem coprime_eleven_block_data {a d : ℕ} (ha : Odd a) (hd : Odd d)
    (haLo : 191 ≤ a) (hdLo : 191 ≤ d) (had : a.Coprime d)
    (hNo2 : ¬2 ∣ (1 + 11 ^ (2 * (a * d))) / 122)
    (hNo61 : ¬61 ∣ (1 + 11 ^ (2 * (a * d))) / 122) :
    Nonempty (NearElevenBlocks (2 * (a * d))) := by
  obtain ⟨A, B, C, hFactor, hLoA, hLoB, hLoC, hANorm, hBNorm⟩ :=
    coprime_eleven_seed_blocks_with_quotients_large ha hd haLo hdLo had hNo2 hNo61
  let e := 2 * (a * d)
  let s := 2 * a + 2 * d
  let gap := e - s
  change (1 + 11 ^ e) / 122 = A * B * C at hFactor
  have hAMul : 122 * A = 1 + 11 ^ (2 * a) := by
    rw [hANorm]
    exact normalized_seed_mul ha
  have hBMul : 122 * B = 1 + 11 ^ (2 * d) := by
    rw [hBNorm]
    exact normalized_seed_mul hd
  have hEMul : 122 * ((1 + 11 ^ e) / 122) = 1 + 11 ^ e :=
    normalized_seed_mul (ha.mul hd)
  have hRawProd : (1 + 11 ^ (2 * a)) * (1 + 11 ^ (2 * d)) * C =
      122 * (1 + 11 ^ e) := calc
    _ = 122 * (122 * (A * B * C)) := by
      rw [← hAMul, ← hBMul]
      ac_rfl
    _ = _ := by rw [← hFactor, hEMul]

  have hMulA := Nat.mul_le_mul_left a (show 3 ≤ d by omega)
  have hMulD := Nat.mul_le_mul_right d (show 3 ≤ a by omega)
  have hE : 751 ≤ e := by dsimp only [e]; omega
  have hES : s ≤ e := by dsimp only [s, e]; omega
  have hAE : 2 * a + 1 ≤ e - 751 := by dsimp only [e]; omega
  have hBE : 2 * d + 1 ≤ e - 751 := by dsimp only [e]; omega
  have hGap : 3 + gap ≤ e - 751 := by dsimp only [gap, s, e]; omega
  have hExp : s + gap = e := Nat.add_sub_of_le hES
  have hABound : A ≤ 11 ^ (e - 751) := calc
    A = (1 + 11 ^ (2 * a)) / 122 := hANorm
    _ ≤ 1 + 11 ^ (2 * a) := Nat.div_le_self _ _
    _ ≤ 11 ^ (2 * a + 1) := raw_seed_le_pow a
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hAE
  have hBBound : B ≤ 11 ^ (e - 751) := calc
    B = (1 + 11 ^ (2 * d)) / 122 := hBNorm
    _ ≤ 1 + 11 ^ (2 * d) := Nat.div_le_self _ _
    _ ≤ 11 ^ (2 * d + 1) := raw_seed_le_pow d
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hBE
  have hRawLower : 1 + (11 : ℕ) ^ s ≤ (1 + 11 ^ (2 * a)) * (1 + 11 ^ (2 * d)) := by
    dsimp only [s]
    simp only [pow_add, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    omega
  have hSeedCap :
      1 + (11 : ℕ) ^ e ≤ ((1 + 11 ^ (2 * a)) * (1 + 11 ^ (2 * d))) * 11 ^ gap := calc
    _ = 1 + 11 ^ s * 11 ^ gap := by rw [← pow_add, hExp]
    _ ≤ 11 ^ gap + 11 ^ s * 11 ^ gap :=
      Nat.add_le_add_right (Nat.pow_pos (by decide : 0 < (11 : ℕ))) _
    _ = (1 + 11 ^ s) * 11 ^ gap := by rw [Nat.add_mul, Nat.one_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ hRawLower
  have hRawPos : 0 < (1 + (11 : ℕ) ^ (2 * a)) * (1 + 11 ^ (2 * d)) := by
    exact Nat.mul_pos (by omega) (by omega)
  have hC0 : C ≤ 122 * 11 ^ gap := Nat.le_of_mul_le_mul_left (calc
    _ = 122 * (1 + 11 ^ e) := hRawProd
    _ ≤ 122 * (((1 + 11 ^ (2 * a)) * (1 + 11 ^ (2 * d))) * 11 ^ gap) :=
      Nat.mul_le_mul_left _ hSeedCap
    _ = _ := by ac_rfl) hRawPos
  have hCBound : C ≤ 11 ^ (e - 751) := calc
    C ≤ 122 * 11 ^ gap := hC0
    _ ≤ (11 : ℕ) ^ 3 * 11 ^ gap := Nat.mul_le_mul_right _ (by decide)
    _ = 11 ^ (3 + gap) := (pow_add _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hGap

  have hAModRaw := raw_seed_mod (x := 2 * a) (by omega)
  have hBModRaw := raw_seed_mod (x := 2 * d) (by omega)
  have hAMod : Nat.ModEq (11 ^ 382) (122 * A) 1 := by
    rw [hAMul]
    exact hAModRaw
  have hBMod : Nat.ModEq (11 ^ 382) (122 * B) 1 := by
    rw [hBMul]
    exact hBModRaw
  have hCMod : Nat.ModEq (11 ^ 382) C 122 := by
    have hProdMod : Nat.ModEq (11 ^ 382) (122 * (1 + 11 ^ e)) C := by
      simpa only [hRawProd, Nat.one_mul] using (hAModRaw.mul hBModRaw).mul_right C
    have hEMod : Nat.ModEq (11 ^ 382) (122 * (1 + 11 ^ e)) 122 := by
      have hE0 : 382 ≤ e := (by decide : 382 ≤ 751).trans hE
      simpa only [Nat.mul_one] using (raw_seed_mod hE0).mul_left 122
    exact hProdMod.symm.trans hEMod

  refine ⟨{ a := A, b := B, c := C, prod_eq := ?_, large := ?_, bound := ?_, residue := ?_ }⟩
  · simpa only [List.prod_cons, List.prod_nil, Nat.mul_one, Nat.mul_assoc] using hFactor.symm
  · have hMin : (10 : ℕ) ^ 266 ≤ 10 ^ 394 :=
      Nat.pow_le_pow_right (by decide : 0 < (10 : ℕ)) (by decide : 266 ≤ 394)
    intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact hMin.trans_lt hLoA
    · exact hMin.trans_lt hLoB
    · exact hMin.trans_lt hLoC
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact hABound
    · exact hBBound
    · exact hCBound
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact ⟨122, 1, by decide, by decide, by decide, by decide, hAMod⟩
    · exact ⟨122, 1, by decide, by decide, by decide, by decide, hBMod⟩
    · exact ⟨1, 122, by decide, by decide, by decide, by decide,
        by simpa only [Nat.one_mul] using hCMod⟩

end OMA.Erdos1052Z11CoprimeElevenBlockData
