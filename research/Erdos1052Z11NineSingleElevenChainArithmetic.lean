import Erdos1052OddIndexPowerDivisibility
import Erdos1052Z11ElevenSeedPositiveCorrection
import Erdos1052Z11NineSingleElevenChainResidues
import Mathlib.NumberTheory.Padics.PadicVal.Basic

namespace OMA.Erdos1052Z11NineSingleElevenChainArithmetic

open OMA.Erdos1052OddIndexPowerDivisibility (pow_add_one_dvd_of_odd_index)
open OMA.Erdos1052Z11ElevenSeedPositiveCorrection (positive_correction_not_dvd)
open OMA.Erdos1052Z11NineSingleElevenChainResidues
  (chainMixedModulus nine_single_eleven_chain_mixed_residue nine_single_eleven_chain_terminal_residue)

set_option Elab.async false
set_option exponentiation.threshold 10000

private theorem first_correction {e A r : ℕ} (he : e % 4 = 2)
    (hYShape : (1 + 11 ^ e) / 122 + 1 = 2 * A * r) :
    244 * A * (r + 1) = 11 ^ e + (244 * A + 123) := by
  have h122 : (122 : ℕ) ∣ 1 + 11 ^ e := by
    rw [Nat.add_comm 1]
    exact (by decide : 122 ∣ (11 : ℕ) ^ (2 * 1) + 1).trans
      (pow_add_one_dvd_of_odd_index he (by decide : Odd 1) (one_dvd _))
  have hRaw := Nat.mul_div_cancel' h122
  have hScaled : 244 * A * r = 11 ^ e + 123 := calc
    _ = 122 * (2 * A * r) := by ring
    _ = 122 * ((1 + 11 ^ e) / 122 + 1) := congrArg (122 * ·) hYShape.symm
    _ = _ := by rw [Nat.mul_add, Nat.mul_one, hRaw]; omega
  rw [Nat.mul_add, Nat.mul_one, hScaled]
  ac_rfl

private theorem first_correction_le {A cap : ℕ} (hA : A ≤ cap) :
    244 * A + 123 ≤ 244 * cap + 123 :=
  Nat.add_le_add_right (Nat.mul_le_mul_left 244 hA) 123

private theorem exponent_lt_of_positive_correction {base bound e A r c j : ℕ}
    (he : bound ≤ e) (hc : 0 < c) (hSmall : c < base ^ bound)
    (hCorrection : A * (r + 1) = base ^ e + c)
    (hFactor : base ^ j ∣ r + 1) : j < bound := by
  by_contra! hj
  have hDiv : base ^ bound ∣ A * (r + 1) :=
    ((pow_dvd_pow base hj).trans hFactor).mul_left A
  rw [hCorrection] at hDiv
  have hDivE : base ^ bound ∣ base ^ e := pow_dvd_pow base he
  exact hSmall.not_ge (Nat.le_of_dvd hc ((Nat.dvd_add_iff_right hDivE).mpr hDiv))

private theorem eleven_weight_le_490 {e A r a j : ℕ}
    (he : 492 ≤ e) (hA : A ≤ 10 ^ 508)
    (hFirst : 244 * A * (r + 1) = 11 ^ e + (244 * A + 123))
    (hFactor : (2 : ℕ) ^ a * 11 ^ j ∣ r + 1) : j ≤ 490 := by
  have hCut : 244 * (10 : ℕ) ^ 508 + 123 < 11 ^ 491 := by decide +kernel
  have he' : 491 ≤ e := (by decide : 491 ≤ 492).trans he
  have hPos : 0 < 244 * A + 123 := Nat.add_pos_right _ (by decide)
  have hDvd : (11 : ℕ) ^ j ∣ r + 1 :=
    (dvd_mul_left (11 ^ j) ((2 : ℕ) ^ a)).trans hFactor
  exact Nat.le_of_lt_succ (exponent_lt_of_positive_correction he' hPos
    ((first_correction_le hA).trans_lt hCut) hFirst hDvd)

private theorem chain_product_le {a b j k : ℕ} (ha : a ≤ b) (hj : j ≤ k) :
    (2 : ℕ) ^ a * 11 ^ j ≤ 2 ^ b * 11 ^ k :=
  Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) ha) (Nat.pow_le_pow_right (by decide) hj)

private theorem mixed_case_impossible {e A r a j low high threshold modulus : ℕ}
    (hA : A ≤ 10 ^ 508)
    (hFirst : 244 * A * (r + 1) = 11 ^ e + (244 * A + 123))
    (hFactor : (2 : ℕ) ^ a * 11 ^ j ∣ r + 1)
    (hjLo : low ≤ j) (hjHi : j ≤ high)
    (hCut : (2 : ℕ) ^ (threshold - 1) * 11 ^ high ≤ 2 ^ 2000)
    (hModulus : (2 : ℕ) ^ (threshold + 2) * 11 ^ low = modulus)
    (hClear : (11 : ℕ) ^ e % modulus + (244 * 10 ^ 508 + 123) < modulus)
    (hLarge : (2 : ℕ) ^ 2000 < 2 ^ a * 11 ^ j) : False := by
  have ha : threshold ≤ a := by
    by_contra! ha
    exact hLarge.not_ge ((chain_product_le (Nat.le_sub_of_add_le ha) hjHi).trans hCut)
  have hDvd : (2 : ℕ) ^ threshold * 11 ^ low ∣ r + 1 :=
    (mul_dvd_mul (pow_dvd_pow 2 ha) (pow_dvd_pow 11 hjLo)).trans hFactor
  have hFour : (2 : ℕ) ^ 2 ∣ 244 * A := (by decide : (2 : ℕ) ^ 2 ∣ 244).mul_right A
  have hScale := mul_dvd_mul hFour hDvd
  rw [← Nat.mul_assoc, ← pow_add, Nat.add_comm 2 threshold, hModulus, hFirst] at hScale
  exact positive_correction_not_dvd (Nat.add_pos_right _ (by decide : 0 < 123))
    (first_correction_le hA) hClear hScale

private theorem chain_product_le_2000 {e A r a j : ℕ}
    (hA : A ≤ 10 ^ 508)
    (hFirst : 244 * A * (r + 1) = 11 ^ e + (244 * A + 123))
    (hFactor : (2 : ℕ) ^ a * 11 ^ j ∣ r + 1) (ha : a ≤ 1712) (hj : j ≤ 490)
    (hMixed : ∀ i : Fin 6, (11 : ℕ) ^ e % chainMixedModulus i + (244 * 10 ^ 508 + 123) <
      chainMixedModulus i) : (2 : ℕ) ^ a * 11 ^ j ≤ 2 ^ 2000 := by
  by_contra! hLarge
  by_cases h79 : j ≤ 79
  · exact hLarge.not_ge ((chain_product_le ha h79).trans (by decide +kernel))
  by_cases h159 : j ≤ 159
  · exact mixed_case_impossible (low := 80) (threshold := 1450) (modulus := chainMixedModulus 0)
      hA hFirst hFactor (lt_of_not_ge h79) h159 (by decide +kernel) rfl (hMixed 0) hLarge
  by_cases h239 : j ≤ 239
  · exact mixed_case_impossible (low := 160) (threshold := 1174) (modulus := chainMixedModulus 1)
      hA hFirst hFactor (lt_of_not_ge h159) h239 (by decide +kernel) rfl (hMixed 1) hLarge
  by_cases h319 : j ≤ 319
  · exact mixed_case_impossible (low := 240) (threshold := 897) (modulus := chainMixedModulus 2)
      hA hFirst hFactor (lt_of_not_ge h239) h319 (by decide +kernel) rfl (hMixed 2) hLarge
  by_cases h399 : j ≤ 399
  · exact mixed_case_impossible (low := 320) (threshold := 620) (modulus := chainMixedModulus 3)
      hA hFirst hFactor (lt_of_not_ge h319) h399 (by decide +kernel) rfl (hMixed 3) hLarge
  by_cases h479 : j ≤ 479
  · exact mixed_case_impossible (low := 400) (threshold := 343) (modulus := chainMixedModulus 4)
      hA hFirst hFactor (lt_of_not_ge h399) h479 (by decide +kernel) rfl (hMixed 4) hLarge
  exact mixed_case_impossible (low := 480) (threshold := 305) (modulus := chainMixedModulus 5)
    hA hFirst hFactor (lt_of_not_ge h479) hj (by decide +kernel) rfl (hMixed 5) hLarge

private theorem padic_exponent_shift {a b bound : ℕ} (hSum : bound < a + b) :
    bound + 3 ≤ 2 + a + b := by omega

private theorem terminal_weight_sum_of_clear_residue {e r s A D a j cap k bound : ℕ}
    (hFirst : 244 * A * (r + 1) = 11 ^ e + (244 * A + 123))
    (hChain : r + 1 = 2 ^ a * 11 ^ j * D * s)
    (hACap : A ≤ cap) (hJoint : A * D ≤ cap) (hProduct : (2 : ℕ) ^ a * 11 ^ j ≤ 2 ^ k)
    (hTerminal : (11 : ℕ) ^ e % 2 ^ (bound + 3) + (244 * cap * (1 + 2 ^ k) + 123) < 2 ^ (bound + 3)) :
    a + padicValNat 2 (s + 1) ≤ bound := by
  let b := padicValNat 2 (s + 1)
  let F := (2 : ℕ) ^ a * 11 ^ j
  change r + 1 = F * D * s at hChain
  change F ≤ 2 ^ k at hProduct
  change a + b ≤ bound
  let c := 244 * A + 123 + 244 * (A * D) * F
  have hc : 0 < c := (Nat.add_pos_right (244 * A) (by decide : 0 < 123)).trans_le (Nat.le_add_right _ _)
  have hC : c ≤ 244 * cap * (1 + 2 ^ k) + 123 := calc
    c ≤ (244 * cap + 123) + 244 * cap * 2 ^ k :=
      Nat.add_le_add (first_correction_le hACap) (Nat.mul_le_mul (Nat.mul_le_mul_left 244 hJoint) hProduct)
    _ = _ := by rw [Nat.mul_add, Nat.mul_one]; ac_rfl
  have hSecond : 244 * A * (F * D) * (s + 1) = 11 ^ e + c := calc
    _ = 244 * A * (r + 1) + 244 * (A * D) * F := by rw [hChain]; ring
    _ = _ := by rw [hFirst]; dsimp only [c]; ac_rfl
  by_contra! hSum
  have hFour : (2 : ℕ) ^ 2 ∣ 244 * A := (by decide : (2 : ℕ) ^ 2 ∣ 244).mul_right A
  have hBinary : (2 : ℕ) ^ a ∣ F * D :=
    (((dvd_refl ((2 : ℕ) ^ a)).mul_right ((11 : ℕ) ^ j)).mul_right D)
  have hPadic : (2 : ℕ) ^ b ∣ s + 1 := pow_padicValNat_dvd
  have hScaled := mul_dvd_mul (mul_dvd_mul hFour hBinary) hPadic
  rw [← pow_add, ← pow_add, hSecond] at hScaled
  have hDiv := (pow_dvd_pow 2 (padic_exponent_shift hSum)).trans hScaled
  exact positive_correction_not_dvd hc hC hTerminal hDiv

private theorem chain_weight_sum_of_clear_residues {e r s A D j : ℕ}
    (he : e % 4 = 2) (heLo : 492 ≤ e) (hACap : A ≤ 10 ^ 508) (hJoint : A * D ≤ 10 ^ 508)
    (hYShape : (1 + 11 ^ e) / 122 + 1 = 2 * A * r)
    (hChain : r + 1 = 2 ^ (padicValNat 2 (r + 1)) * 11 ^ j * D * s)
    (hWeight : padicValNat 2 (r + 1) ≤ 1712)
    (hMixed : ∀ i : Fin 6, (11 : ℕ) ^ e % chainMixedModulus i + (244 * 10 ^ 508 + 123) <
      chainMixedModulus i)
    (hTerminal : (11 : ℕ) ^ e % 2 ^ 3715 + (244 * 10 ^ 508 * (1 + 2 ^ 2000) + 123) < 2 ^ 3715) :
    padicValNat 2 (r + 1) + padicValNat 2 (s + 1) ≤ 3712 := by
  let a := padicValNat 2 (r + 1)
  have hFirst := first_correction he hYShape
  have hFactor : (2 : ℕ) ^ a * 11 ^ j ∣ r + 1 := by
    rw [hChain]
    exact ((dvd_refl ((2 : ℕ) ^ a * 11 ^ j)).mul_right D).mul_right s
  have hj : j ≤ 490 := eleven_weight_le_490 heLo hACap hFirst hFactor
  have hProduct := chain_product_le_2000 hACap hFirst hFactor hWeight hj hMixed
  exact terminal_weight_sum_of_clear_residue (cap := 10 ^ 508) (k := 2000) (bound := 3712)
    hFirst hChain hACap hJoint hProduct hTerminal


/-- The two binary valuations in the single-eleven successor chain have bounded sum. -/
theorem single_eleven_chain_weight_sum_le_3712 {e r s A D j : ℕ}
    (he : e % 4 = 2) (heLo : 492 ≤ e) (heHi : e / 2 ≤ 124933)
    (hACap : A ≤ 10 ^ 508) (hJoint : A * D ≤ 10 ^ 508)
    (hYShape : (1 + 11 ^ e) / 122 + 1 = 2 * A * r)
    (hChain : r + 1 = 2 ^ (padicValNat 2 (r + 1)) * 11 ^ j * D * s)
    (hWeight : padicValNat 2 (r + 1) ≤ 1712) :
    padicValNat 2 (r + 1) + padicValNat 2 (s + 1) ≤ 3712 := by
  have heDouble : 2 * (e / 2) = e := by
    clear heLo heHi hACap hJoint hYShape hChain hWeight
    omega
  have hMixed (i : Fin 6) :
      (11 : ℕ) ^ e % chainMixedModulus i + (244 * 10 ^ 508 + 123) < chainMixedModulus i := by
    have h := nine_single_eleven_chain_mixed_residue heHi i
    rwa [heDouble] at h
  have hTerminal :
      (11 : ℕ) ^ e % 2 ^ 3715 + (244 * 10 ^ 508 * (1 + 2 ^ 2000) + 123) < 2 ^ 3715 := by
    have h := nine_single_eleven_chain_terminal_residue heHi
    rwa [heDouble] at h
  exact chain_weight_sum_of_clear_residues he heLo hACap hJoint hYShape hChain hWeight hMixed hTerminal

#print axioms single_eleven_chain_weight_sum_le_3712

end OMA.Erdos1052Z11NineSingleElevenChainArithmetic
