import Erdos1052Z11SixLargeBinaryHalfIndexSieve
import Erdos1052Z11EarlyBinarySophieComposites
import Erdos1052Z11FourSophieBinaryBlocks
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11BinarySuccessorResidues14203

open OMA.Erdos1052Z11SixLargeBinaryHalfIndexSieve (binarySurvivors14203)
open OMA.Erdos1052Z11NestedSophieDivisibility (sophieMinus sophiePlus)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open private plusBlock minusBlock from Erdos1052Z11EarlyBinarySophieComposites
open private sophie_product from Erdos1052Z11FourSophieBinaryBlocks

set_option maxRecDepth 24000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 15000

private theorem binary_residues_checked :
    ∀ s ∈ binarySurvivors14203,
      let k := if s < 2800 then 100 else 140
      let cap := (10 : ℕ) ^ (if s < 2800 then 90 else 135)
      (5 * cap * (2 * 11 ^ k * 10 ^ 555) < sophieMinus s ∧
        sophieMinus s % 11 ^ k + 5 * cap < 11 ^ k) ∧
      (5 * cap * (2 * 11 ^ k * 10 ^ 555) < sophiePlus s ∧
        sophiePlus s % 11 ^ k + 5 * cap < 11 ^ k) := by
  decide +kernel

/-- Either normalized Sophie block is obtained from its raw factor
by multiplication by one or five. -/
theorem normalized_sophie_block_scale {s A : ℕ} (hs : Odd s)
    (hA : A = plusBlock s ∨ A = minusBlock s) :
    ∃ d F : ℕ, 0 < d ∧ d ≤ 5 ∧ d * A = F ∧ (F = sophieMinus s ∨ F = sophiePlus s) := by
  by_cases hFive : 5 ∣ sophiePlus s
  · rcases hA with rfl | rfl
    · exact ⟨5, sophiePlus s, by decide, by decide,
        by simpa only [plusBlock, if_pos hFive] using Nat.mul_div_cancel' hFive, Or.inr rfl⟩
    · exact ⟨1, sophieMinus s, by decide, by decide,
        by simp only [minusBlock, if_pos hFive, one_mul], Or.inl rfl⟩
  · have hMod : (2 * s) % 4 = 2 := by have := Nat.odd_iff.mp hs; omega
    have hProd : (2 : ℕ) ^ (2 * s) + 1 = sophieMinus s * sophiePlus s := sophie_product hs
    have hMinus := ((by decide : Nat.Prime 5).dvd_mul.mp (hProd ▸ five_dvd_binary_seed hMod)).resolve_right hFive
    rcases hA with rfl | rfl
    · exact ⟨1, sophiePlus s, by decide, by decide,
        by simp only [plusBlock, if_neg hFive, one_mul], Or.inr rfl⟩
    · exact ⟨5, sophieMinus s, by decide, by decide,
        by simpa only [minusBlock, if_neg hFive] using Nat.mul_div_cancel' hMinus, Or.inl rfl⟩

private theorem shift_not_dvd_of_residue_margin {F shift cap modulus : ℕ}
    (hPos : 0 < shift) (hCap : shift ≤ cap) (hMargin : F % modulus + cap < modulus) :
    ¬ modulus ∣ F + shift := by
  intro hDvd
  have hZero := Nat.dvd_iff_mod_eq_zero.mp hDvd
  have hShiftHi : shift < modulus := (hCap.trans (Nat.le_add_left _ _)).trans_lt hMargin
  have hSumHi := (Nat.add_le_add_left hCap (F % modulus)).trans_lt hMargin
  rw [Nat.add_mod, Nat.mod_eq_of_lt hShiftHi, Nat.mod_eq_of_lt hSumHi] at hZero
  omega

/-- A raw block divisible by the scaled small factor and its complement
cannot have the indicated size and residue when the complement's successor
is bounded by the core and the small exterior product. -/
theorem raw_block_successor_obstruction_of_residue {F d x u j k cap : ℕ}
    (hFactor : F = d * x * u) (hd : 0 < d) (hdHi : d ≤ 5)
    (hx : 0 < x) (hxHi : x ≤ cap)
    (hLo : 5 * cap * (2 * 11 ^ k * 10 ^ 555) < F)
    (hRes : F % 11 ^ k + 5 * cap < 11 ^ k)
    (hjDvd : 11 ^ j ∣ u + 1) (hjBound : u + 1 ≤ 2 * 11 ^ j * 10 ^ 555) :
    False := by
  have hDX : d * x ≤ 5 * cap := Nat.mul_le_mul hdHi hxHi
  have hAdd : F + d * x = d * x * (u + 1) := by
    rw [hFactor, Nat.mul_add, Nat.mul_one]
  have hj : k ≤ j := by
    by_contra! hjSmall
    have hPow := Nat.pow_le_pow_right (by decide : 0 < (11 : ℕ)) hjSmall.le
    have hSmall : F ≤ 5 * cap * (2 * 11 ^ k * 10 ^ 555) := calc
      _ ≤ F + d * x := Nat.le_add_right _ _
      _ = _ := hAdd
      _ ≤ _ := Nat.mul_le_mul hDX (hjBound.trans
        (Nat.mul_le_mul_right (10 ^ 555) (Nat.mul_le_mul_left 2 hPow)))
    exact hLo.not_ge hSmall
  have hDvd : (11 : ℕ) ^ k ∣ F + d * x := by
    rw [hAdd]
    exact ((pow_dvd_pow 11 hj).trans hjDvd).trans (dvd_mul_left _ _)
  exact shift_not_dvd_of_residue_margin (Nat.mul_pos hd hx) hDX hRes hDvd

/-- For every half-index in the six-large catalog, both raw Sophie signs
satisfy the residue obstruction with the corresponding small-factor cap. -/
theorem raw_sophie_block_successor_obstruction_14203 {s F d x u j : ℕ}
    (hs : s ∈ binarySurvivors14203) (hF : F = sophieMinus s ∨ F = sophiePlus s)
    (hFactor : F = d * x * u) (hd : 0 < d) (hdHi : d ≤ 5)
    (hx : 0 < x) (hxHi : x ≤ 10 ^ (if s < 2800 then 90 else 135))
    (hjDvd : 11 ^ j ∣ u + 1) (hjBound : u + 1 ≤ 2 * 11 ^ j * 10 ^ 555) :
    False := by
  rcases hF with rfl | rfl
  · exact raw_block_successor_obstruction_of_residue hFactor hd hdHi hx hxHi
      (binary_residues_checked s hs).1.1 (binary_residues_checked s hs).1.2 hjDvd hjBound
  · exact raw_block_successor_obstruction_of_residue hFactor hd hdHi hx hxHi
      (binary_residues_checked s hs).2.1 (binary_residues_checked s hs).2.2 hjDvd hjBound

/-- Below 2800 the small-factor cap is 10^90 and the modulus is 11^100. -/
theorem raw_sophie_block_successor_obstruction_low_14203 {s F d x u j : ℕ}
    (hs : s ∈ binarySurvivors14203) (hsLo : s < 2800)
    (hF : F = sophieMinus s ∨ F = sophiePlus s)
    (hFactor : F = d * x * u) (hd : 0 < d) (hdHi : d ≤ 5)
    (hx : 0 < x) (hxHi : x ≤ 10 ^ 90)
    (hjDvd : 11 ^ j ∣ u + 1) (hjBound : u + 1 ≤ 2 * 11 ^ j * 10 ^ 555) :
    False :=
  raw_sophie_block_successor_obstruction_14203 hs hF hFactor hd hdHi hx
    (by simpa only [if_pos hsLo] using hxHi) hjDvd hjBound

/-- From 2800 onward the small-factor cap is 10^135 and the modulus is 11^140. -/
theorem raw_sophie_block_successor_obstruction_high_14203 {s F d x u j : ℕ}
    (hs : s ∈ binarySurvivors14203) (hsHi : 2800 ≤ s)
    (hF : F = sophieMinus s ∨ F = sophiePlus s)
    (hFactor : F = d * x * u) (hd : 0 < d) (hdHi : d ≤ 5)
    (hx : 0 < x) (hxHi : x ≤ 10 ^ 135)
    (hjDvd : 11 ^ j ∣ u + 1) (hjBound : u + 1 ≤ 2 * 11 ^ j * 10 ^ 555) :
    False :=
  raw_sophie_block_successor_obstruction_14203 hs hF hFactor hd hdHi hx
    (by simpa only [if_neg (not_lt_of_ge hsHi)] using hxHi) hjDvd hjBound

private theorem scaled_binary_residues_checked :
    ∀ s ∈ binarySurvivors14203,
      (10 * 11 ^ 140 * 10 ^ 555 < sophieMinus s ∧
        sophieMinus s % 11 ^ 140 + 5 * 10 ^ 135 < 11 ^ 140) ∧
      (10 * 11 ^ 140 * 10 ^ 555 < sophiePlus s ∧
        sophiePlus s % 11 ^ 140 + 5 * 10 ^ 135 < 11 ^ 140) := by
  decide +kernel

/-- A bound on the successor times the small factor permits the same
modulus and the same small-factor cap throughout the six-large catalog. -/
theorem raw_sophie_block_successor_obstruction_scaled_14203 {s F d x u j : ℕ}
    (hs : s ∈ binarySurvivors14203) (hF : F = sophieMinus s ∨ F = sophiePlus s)
    (hFactor : F = d * x * u) (hd : 0 < d) (hdHi : d ≤ 5)
    (hx : 0 < x) (hxHi : x ≤ 10 ^ 135)
    (hjDvd : 11 ^ j ∣ u + 1) (hjBound : x * (u + 1) ≤ 2 * 11 ^ j * 10 ^ 555) :
    False := by
  obtain ⟨hLo, hRes⟩ : 10 * 11 ^ 140 * 10 ^ 555 < F ∧
      F % 11 ^ 140 + 5 * 10 ^ 135 < 11 ^ 140 := by
    rcases hF with rfl | rfl
    · exact (scaled_binary_residues_checked s hs).1
    · exact (scaled_binary_residues_checked s hs).2
  have hAdd : F + d * x = d * x * (u + 1) := by
    rw [hFactor, Nat.mul_add, Nat.mul_one]
  have hj : 140 ≤ j := by
    by_contra! hjSmall
    have hPow := Nat.pow_le_pow_right (by decide : 0 < (11 : ℕ)) hjSmall.le
    have hSmall : F ≤ 10 * 11 ^ 140 * 10 ^ 555 := calc
      _ ≤ F + d * x := Nat.le_add_right _ _
      _ = d * (x * (u + 1)) := hAdd.trans (Nat.mul_assoc _ _ _)
      _ ≤ 5 * (2 * 11 ^ 140 * 10 ^ 555) := Nat.mul_le_mul hdHi (hjBound.trans
        (Nat.mul_le_mul_right (10 ^ 555) (Nat.mul_le_mul_left 2 hPow)))
      _ = _ := by decide +kernel
    exact hLo.not_ge hSmall
  have hDiv : (11 : ℕ) ^ 140 ∣ F + d * x := by
    rw [hAdd]
    exact ((pow_dvd_pow 11 hj).trans hjDvd).trans (dvd_mul_left _ _)
  exact shift_not_dvd_of_residue_margin (Nat.mul_pos hd hx) (Nat.mul_le_mul hdHi hxHi) hRes hDiv

#print axioms normalized_sophie_block_scale
#print axioms raw_block_successor_obstruction_of_residue
#print axioms raw_sophie_block_successor_obstruction_14203
#print axioms raw_sophie_block_successor_obstruction_low_14203
#print axioms raw_sophie_block_successor_obstruction_high_14203
#print axioms raw_sophie_block_successor_obstruction_scaled_14203

end OMA.Erdos1052Z11BinarySuccessorResidues14203
