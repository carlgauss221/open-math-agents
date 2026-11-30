import Erdos1052Z11Core45SeedSmallOrders
import Mathlib.Algebra.Ring.GeomSum

namespace OMA.Erdos1052Z11ElevenSquareSeedBlocks

open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)

set_option exponentiation.threshold 1206

/-- The two normalized Sophie Germain blocks retain their corresponding
subtraction and addition factors. -/
theorem normalized_sophie_binary_blocks {s : ℕ} (hsOdd : Odd s) (hsLo : 2503 ≤ s) :
    ∃ a b : ℕ, (2 ^ (2 * s) + 1) / 5 = a * b ∧
      2 ^ (s - 1) ≤ 5 * a ∧ 2 ^ (s - 1) ≤ 5 * b ∧
      a ≤ 2 ^ (s + 1) ∧ b ≤ 2 ^ (s + 1) ∧
      (∃ c : ℕ, c ≤ 5 ∧ 0 < c ∧ 2 ^ s + 1 - 2 ^ ((s + 1) / 2) = c * a) ∧
      (∃ c : ℕ, c ≤ 5 ∧ 0 < c ∧ 2 ^ s + 1 + 2 ^ ((s + 1) / 2) = c * b) := by
  let T := (2 : ℕ) ^ s + 1
  let R := (2 : ℕ) ^ ((s + 1) / 2)
  let F := T - R
  let G := T + R
  have hsParity := Nat.odd_iff.mp hsOdd
  have hCenter : (2 : ℕ) ^ s = 2 ^ (s - 1) * 2 := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ s)]
  have hRadLo : R ≤ 2 ^ (s - 1) :=
    Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
  have hRT : R ≤ T := by dsimp only [T]; omega
  have hFLo : (2 : ℕ) ^ (s - 1) ≤ F := by dsimp only [F, T]; omega
  have hGLo : (2 : ℕ) ^ (s - 1) ≤ G :=
    hFLo.trans ((Nat.sub_le T R).trans (Nat.le_add_right T R))
  have hNext : (2 : ℕ) ^ (s + 1) = 2 ^ s * 2 := pow_succ _ _
  have hCenterPos : 0 < (2 : ℕ) ^ (s - 1) := Nat.pow_pos Nat.zero_lt_two
  have hGHi : G ≤ (2 : ℕ) ^ (s + 1) := by dsimp only [G, T]; omega
  have hFHi : F ≤ (2 : ℕ) ^ (s + 1) :=
    (Nat.sub_le T R).trans ((Nat.le_add_right T R).trans hGHi)
  have hRadSq : R ^ 2 = 2 ^ s * 2 := by
    dsimp only [R]
    rw [← pow_mul, show (s + 1) / 2 * 2 = s + 1 by omega, pow_succ]
  have hExpand : F * G + R ^ 2 = T ^ 2 := by
    change F * (T + R) + R ^ 2 = T ^ 2
    rw [← show F + R = T from Nat.sub_add_cancel hRT]
    ring
  have hSeed : ((2 : ℕ) ^ (2 * s) + 1) + R ^ 2 = T ^ 2 := by
    rw [hRadSq, Nat.mul_comm 2 s, pow_mul]
    dsimp only [T]
    ring
  have hFactor : (2 : ℕ) ^ (2 * s) + 1 = F * G :=
    Nat.add_right_cancel (hSeed.trans hExpand.symm)
  have hFive := five_dvd_binary_seed (show (2 * s) % 4 = 2 by omega)
  obtain ⟨a, b, c, d, hc, hd, hcd, hFA, hGB⟩ :
      ∃ a b c d : ℕ, 0 < c ∧ 0 < d ∧ c * d = 5 ∧ F = c * a ∧ G = d * b := by
    rcases (show Nat.Prime 5 by decide).dvd_mul.mp (hFactor ▸ hFive) with hF | hG
    · exact ⟨F / 5, G, 5, 1, by decide, by decide, by decide,
        (Nat.mul_div_cancel' hF).symm, (Nat.one_mul G).symm⟩
    · exact ⟨F, G / 5, 1, 5, by decide, by decide, by decide,
        (Nat.one_mul F).symm, (Nat.mul_div_cancel' hG).symm⟩
  have hcLe : c ≤ 5 := hcd ▸ Nat.le_mul_of_pos_right c hd
  have hdLe : d ≤ 5 := hcd ▸ Nat.le_mul_of_pos_left d hc
  have hRaw : (2 : ℕ) ^ (2 * s) + 1 = 5 * (a * b) := calc
    _ = F * G := hFactor
    _ = (c * d) * (a * b) := by rw [hFA, hGB]; ac_rfl
    _ = _ := by rw [hcd]
  have hProd : (2 ^ (2 * s) + 1) / 5 = a * b := by
    rw [hRaw, Nat.mul_div_cancel_left _ (by decide : 0 < 5)]
  refine ⟨a, b, hProd, ?_, ?_, ?_, ?_, ⟨c, hcLe, hc, hFA⟩, ⟨d, hdLe, hd, hGB⟩⟩
  · exact hFLo.trans (hFA.symm ▸ Nat.mul_le_mul_right a hcLe)
  · exact hGLo.trans (hGB.symm ▸ Nat.mul_le_mul_right b hdLe)
  · exact (hFA.symm ▸ Nat.le_mul_of_pos_left a hc).trans hFHi
  · exact (hGB.symm ▸ Nat.le_mul_of_pos_left b hd).trans hGHi

/-- At half-exponent `q ^ 2`, the normalized eleven seed splits into the
normalized seed at `q` and the corresponding quotient. -/
theorem eleven_square_seed_blocks {q : ℕ} (hq : q = 191 ∨ q = 193) :
    ∃ a b : ℕ, (1 + 11 ^ (2 * q ^ 2)) / 122 = a * b ∧
      1 + 11 ^ (2 * q) = 122 * a ∧
      1 + 11 ^ (2 * q ^ 2) = (1 + 11 ^ (2 * q)) * b ∧
      5 * 10 ^ 395 < a ∧ a ≤ 10 ^ 400 ∧
      10 ^ 1206 < b ∧ b ≤ 11 ^ (2 * q ^ 2 - 2 * q) := by
  let S := (1 : ℕ) + 11 ^ (2 * q)
  let T := (1 : ℕ) + 11 ^ (2 * q ^ 2)
  have hqLo : 191 ≤ q := by omega
  have hqHi : q ≤ 193 := by omega
  have hqOdd : Odd q := Nat.odd_iff.mpr (by omega)
  have hSDiv : 122 ∣ S := by
    change 1 + (11 : ℕ) ^ 2 ∣ 1 + (11 : ℕ) ^ (2 * q)
    rw [pow_mul 11 2 q]
    simpa only [one_pow] using
      hqOdd.nat_add_dvd_pow_add_pow 1 ((11 : ℕ) ^ 2)
  have hExponent : 2 * q ^ 2 = (2 * q) * q := by rw [pow_two, Nat.mul_assoc]
  have hTDiv : S ∣ T := by
    change 1 + (11 : ℕ) ^ (2 * q) ∣ 1 + 11 ^ (2 * q ^ 2)
    rw [hExponent, pow_mul 11 (2 * q) q]
    simpa only [one_pow] using hqOdd.nat_add_dvd_pow_add_pow 1 ((11 : ℕ) ^ (2 * q))
  let a := S / 122
  let b := T / S
  have hSMul : S = 122 * a := (Nat.mul_div_cancel' hSDiv).symm
  have hTMul : T = S * b := (Nat.mul_div_cancel' hTDiv).symm
  have hProd : T / 122 = a * b := by
    rw [hTMul, hSMul, Nat.mul_assoc, Nat.mul_div_cancel_left _ (by decide : 0 < 122)]
  have hSLo : (11 : ℕ) ^ 382 ≤ S :=
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 2 hqLo)).trans (Nat.le_add_left _ _)
  have hALo : 5 * 10 ^ 395 < a := by
    have hLarge := (by decide +kernel : 122 * (5 * 10 ^ 395) < (11 : ℕ) ^ 382).trans_le hSLo
    rw [hSMul] at hLarge
    exact Nat.lt_of_mul_lt_mul_left hLarge
  have hSHi : S ≤ 122 * 10 ^ 400 :=
    (Nat.add_le_add_left
      (Nat.pow_le_pow_right (by decide : 0 < (11 : ℕ)) (Nat.mul_le_mul_left 2 hqHi)) 1).trans
      (by decide +kernel : 1 + (11 : ℕ) ^ 386 ≤ 122 * 10 ^ 400)
  have hAHi : a ≤ 10 ^ 400 :=
    Nat.le_of_mul_le_mul_left (hSMul ▸ hSHi) (by decide)
  have hSUpper : S ≤ (11 : ℕ) ^ (2 * q + 1) := by
    have hPos := Nat.pow_pos (n := 2 * q) (by decide : 0 < (11 : ℕ))
    dsimp only [S]
    rw [pow_succ]
    omega
  have hQSquare : q * 191 ≤ q ^ 2 := by
    rw [pow_two]
    exact Nat.mul_le_mul_left q hqLo
  have hBLoMul : S * 10 ^ 1206 < T := calc
    _ ≤ (11 : ℕ) ^ (2 * q + 1) * 11 ^ 1206 :=
      Nat.mul_le_mul hSUpper (Nat.pow_le_pow_left (by decide : (10 : ℕ) ≤ 11) 1206)
    _ = (11 : ℕ) ^ (2 * q + 1 + 1206) := (pow_add _ _ _).symm
    _ ≤ (11 : ℕ) ^ (2 * q ^ 2) := Nat.pow_le_pow_right (by decide) (by omega)
    _ < T := Nat.lt_add_of_pos_left (by decide)
  have hBLo : 10 ^ 1206 < b :=
    Nat.lt_of_mul_lt_mul_left (hTMul ▸ hBLoMul)
  have hBHiMul : T ≤ S * 11 ^ (2 * q ^ 2 - 2 * q) := calc
    _ ≤ (11 : ℕ) ^ (2 * q ^ 2 - 2 * q) + 11 ^ (2 * q ^ 2) :=
      Nat.add_le_add_right (Nat.pow_pos (by decide : 0 < (11 : ℕ))) _
    _ = _ := by
      dsimp only [S]
      rw [Nat.add_mul, Nat.one_mul, ← pow_add,
        show 2 * q + (2 * q ^ 2 - 2 * q) = 2 * q ^ 2 by omega]
  have hBHi : b ≤ 11 ^ (2 * q ^ 2 - 2 * q) :=
    Nat.le_of_mul_le_mul_left (hTMul ▸ hBHiMul) (Nat.add_pos_left (by decide) _)
  exact ⟨a, b, hProd, hSMul, hTMul, hALo, hAHi, hBLo, hBHi⟩

end OMA.Erdos1052Z11ElevenSquareSeedBlocks
