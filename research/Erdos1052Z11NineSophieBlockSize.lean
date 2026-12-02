import Erdos1052Z11NearNormalizedSophieBlocks
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineSophieBlockSize

open OMA.Erdos1052Z11NestedSophieDivisibility (sophiePlus sophieMinus)
open private plusBlock minusBlock from Erdos1052Z11EarlyBinarySophieComposites

set_option Elab.async false
set_option exponentiation.threshold 14000

/-- Both normalized blocks are larger than a binary factor with the low successor weight. -/
theorem normalized_sophie_block_gt_10_pow_512 {u : ℕ} (hLo : 9823 ≤ u) (sign : Bool) :
    (10 : ℕ) ^ 512 < (if sign then plusBlock u else minusBlock u) := by
  have hScale : (10 ^ 512 + 1) * 5 ≤ (2 : ℕ) ^ (u - 1) :=
    (by decide +kernel : (10 ^ 512 + 1) * 5 ≤ (2 : ℕ) ^ 9822).trans
      (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))
  have hMiddle : (2 : ℕ) ^ ((u + 1) / 2) ≤ 2 ^ (u - 1) :=
    Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
  have hTop : (2 : ℕ) ^ u = 2 ^ (u - 1) * 2 := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ u)]
  have hMinus : (2 : ℕ) ^ (u - 1) ≤ sophieMinus u := by
    unfold sophieMinus
    omega
  have hPlus : (2 : ℕ) ^ (u - 1) ≤ sophiePlus u := by
    unfold sophiePlus
    exact (Nat.pow_le_pow_right Nat.zero_lt_two (Nat.sub_le u 1)).trans
      ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  have hDiv {x : ℕ} (hx : (2 : ℕ) ^ (u - 1) ≤ x) : 10 ^ 512 < x / 5 :=
    (Nat.le_div_iff_mul_le (by decide : 0 < (5 : ℕ))).mpr (hScale.trans hx)
  cases sign
  · simp only [Bool.false_eq_true, ↓reduceIte]
    unfold minusBlock
    split
    · exact (hDiv hMinus).trans_le (Nat.div_le_self _ _)
    · exact hDiv hMinus
  · simp only [↓reduceIte]
    unfold plusBlock
    split
    · exact hDiv hPlus
    · exact (hDiv hPlus).trans_le (Nat.div_le_self _ _)

#print axioms normalized_sophie_block_gt_10_pow_512

end OMA.Erdos1052Z11NineSophieBlockSize
