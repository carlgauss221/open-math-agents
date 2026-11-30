import Erdos1052Z11CoprimeElevenSeedBlocks

namespace OMA.Erdos1052Z11CoprimeElevenPrimeSeedBlocks

open OMA.Erdos1052Z11CoprimeElevenSeedBlocks (coprime_eleven_seed_blocks_with_quotients_large)

set_option exponentiation.threshold 800

private theorem normalized_seed_above_746 {x : ℕ} (hx : 389 ≤ x) :
    10 ^ 746 < (1 + 11 ^ (2 * x)) / 122 :=
  (by decide +kernel : (10 : ℕ) ^ 746 < (1 + 11 ^ (2 * 389)) / 122).trans_le
    (Nat.div_le_div_right (Nat.add_le_add_left
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 2 hx)) 1))

private theorem eleven_seed_upper (x : ℕ) : 1 + 11 ^ (2 * x) ≤ (11 : ℕ) ^ (2 * x + 1) := by
  have hPos := Nat.pow_pos (n := 2 * x) (by decide : 0 < (11 : ℕ))
  rw [pow_succ]
  omega

/-- Two large coprime odd indices give three large blocks of the normalized eleven seed. -/
theorem coprime_eleven_prime_seed_blocks_746 {a d : ℕ}
    (ha : Odd a) (hd : Odd d) (haLo : 389 ≤ a) (hdLo : 389 ≤ d) (had : a.Coprime d)
    (hNo2 : ¬ 2 ∣ (1 + 11 ^ (2 * (a * d))) / 122)
    (hNo61 : ¬ 61 ∣ (1 + 11 ^ (2 * (a * d))) / 122) :
    ∃ D : List ℕ, D.length = 3 ∧ (∀ x ∈ D, 10 ^ 746 < x) ∧
      D.prod = (1 + 11 ^ (2 * (a * d))) / 122 := by
  obtain ⟨A, B, C, hFactor, _, _, _, hANorm, hBNorm⟩ :=
    coprime_eleven_seed_blocks_with_quotients_large ha hd
      ((by decide : 191 ≤ 389).trans haLo) ((by decide : 191 ≤ 389).trans hdLo) had hNo2 hNo61
  have hA : 10 ^ 746 < A := by
    rw [hANorm]
    exact normalized_seed_above_746 haLo
  have hB : 10 ^ 746 < B := by
    rw [hBNorm]
    exact normalized_seed_above_746 hdLo
  have hARaw : A * 122 ≤ 1 + 11 ^ (2 * a) := by
    rw [hANorm]
    exact Nat.div_mul_le_self _ _
  have hBRaw : B ≤ 1 + 11 ^ (2 * d) := by
    rw [hBNorm]
    exact Nat.div_le_self _ _
  have hABUpper : 122 * (A * B) ≤ (11 : ℕ) ^ (2 * a + 1 + (2 * d + 1)) := calc
    _ = (A * 122) * B := by ac_rfl
    _ ≤ (11 : ℕ) ^ (2 * a + 1) * 11 ^ (2 * d + 1) :=
      Nat.mul_le_mul (hARaw.trans (eleven_seed_upper a)) (hBRaw.trans (eleven_seed_upper d))
    _ = _ := (pow_add _ _ _).symm
  have hExpGap : 718 + (2 * a + 1 + (2 * d + 1)) ≤ 2 * (a * d) := by
    have hLeft := Nat.mul_le_mul_left a (show 3 ≤ d by omega)
    have hRight := Nat.mul_le_mul_right d (show 3 ≤ a by omega)
    omega
  have hCross : (10 ^ 746 + 1) * (A * B) ≤ (1 + 11 ^ (2 * (a * d))) / 122 := by
    apply (Nat.le_div_iff_mul_le (by decide)).mpr
    calc
      _ = (10 ^ 746 + 1) * (122 * (A * B)) := by ac_rfl
      _ ≤ (11 : ℕ) ^ 718 * 11 ^ (2 * a + 1 + (2 * d + 1)) :=
        Nat.mul_le_mul (by decide +kernel) hABUpper
      _ = (11 : ℕ) ^ (718 + (2 * a + 1 + (2 * d + 1))) := (pow_add _ _ _).symm
      _ ≤ (11 : ℕ) ^ (2 * (a * d)) := Nat.pow_le_pow_right (by decide) hExpGap
      _ ≤ _ := Nat.le_add_left _ _
  have hABPos : 0 < A * B := Nat.mul_pos (Nat.zero_le _ |>.trans_lt hA) (Nat.zero_le _ |>.trans_lt hB)
  have hC : 10 ^ 746 < C := by
    apply Nat.lt_of_mul_lt_mul_right (a := A * B)
    calc
      _ < (10 ^ 746 + 1) * (A * B) := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) hABPos
      _ ≤ (1 + 11 ^ (2 * (a * d))) / 122 := hCross
      _ = _ := hFactor.trans (Nat.mul_comm _ _)
  refine ⟨[A, B, C], rfl, ?_, ?_⟩
  · intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact hA
    · exact hB
    · exact hC
  · simpa only [List.prod_cons, List.prod_nil, Nat.mul_one, Nat.mul_assoc] using hFactor.symm

end OMA.Erdos1052Z11CoprimeElevenPrimeSeedBlocks
