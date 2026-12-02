import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Data.List.Range
import Mathlib.Data.Nat.Basic

namespace OMA.Erdos1052Z11SophieSourceBudget

set_option maxRecDepth 12000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 5500

/-- The common lower bound for primes exterior to either core. -/
def exteriorFloor : ℕ := 25364273089539473407

private def rawPlus (m : ℕ) : ℕ :=
  2 ^ (m / 2) + 1 + 2 ^ ((m / 2 + 1) / 2)

private def rawMinus (m : ℕ) : ℕ :=
  2 ^ (m / 2) + 1 - 2 ^ ((m / 2 + 1) / 2)

/-- The positive and negative normalized Sophie Germain blocks. -/
def block (m : ℕ) (negative : Bool) : ℕ :=
  if negative then
    if 5 ∣ rawPlus m then rawMinus m else rawMinus m / 5
  else
    if 5 ∣ rawPlus m then rawPlus m / 5 else rawPlus m

def seedCountPairs : List (ℕ × ℕ) :=
  [(1, 3), (1, 4), (2, 1), (2, 2), (2, 3), (3, 0), (3, 1), (3, 2), (4, 0), (4, 1), (5, 0)]

def sourceCountTriples (cap : ℕ) : List (ℕ × ℕ × ℕ) :=
  if cap = 445 then [(5, 0, 5)]
  else [(4, 0, 3), (4, 0, 4), (4, 1, 4), (5, 0, 4), (5, 0, 5)]

private def alpha : ℕ → ℕ
  | 1 => 43
  | 2 => 87
  | 3 => 129
  | 4 => 173
  | 5 => 216
  | _ => 0

private def beta : ℕ → ℕ
  | 0 => 725
  | 1 => 750
  | 2 => 731
  | 3 => 713
  | 4 => 694
  | _ => 0

private def smallBlockCheck (m : ℕ) (negative : Bool) (i : ℕ) : Bool :=
  let power := 11 ^ (alpha i + 1)
  let residue := block m negative % power
  decide (0 < residue ∧ residue + 10 ^ (45 * i) < power)

private def bigBlockCheck (m : ℕ) (negative : Bool) (k : ℕ) : Bool :=
  let B := block m negative
  if k = 0 then decide (B % 11 ≠ 1 ∧ B + (10 ^ 45 + 1) < (10 ^ 45 + 1) * 11 ^ (beta k + 1))
  else decide (4 * B < exteriorFloor ^ k * 11 ^ (beta k + 1))

private def blockChecks (m : ℕ) (negative : Bool) : Bool :=
  decide (10 ^ 799 < block m negative ∧
    10 ^ 1598 < block m negative * block m (!negative)) &&
  (List.range' 1 5).all (smallBlockCheck m negative) &&
  (List.range 5).all (bigBlockCheck m (!negative))

private theorem block_checks {m : ℕ} (hm : m = 5314 ∨ m = 5318) (negative : Bool) :
    blockChecks m negative = true := by
  rcases hm with rfl | rfl <;> cases negative <;> decide +kernel

private theorem small_block_weight {A p s a k : ℕ} (hA : A = p * s)
    (ha : 11 ^ a ∣ p + 1) (hRes : 0 < A % 11 ^ k)
    (hSize : A % 11 ^ k + s < 11 ^ k) : a < k := by
  by_contra! h
  have hDvd : 11 ^ k ∣ A + s := by
    have hMul := Nat.dvd_trans (Nat.pow_dvd_pow 11 h) ha
    simpa only [hA, Nat.add_mul, Nat.one_mul] using Nat.dvd_mul_right_of_dvd hMul s
  have hs : s < 11 ^ k := by omega
  have hZero := Nat.mod_eq_zero_of_dvd hDvd
  rw [Nat.add_mod, Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt hSize] at hZero
  omega

/-- A block with two factors and residue different from one modulo eleven
cannot have both successors divisible by eleven. -/
theorem some_weight_eq_zero {q u b c : ℕ} (hRes : (q * u) % 11 ≠ 1)
    (hb : 11 ^ b ∣ q + 1) (hc : 11 ^ c ∣ u + 1) : b = 0 ∨ c = 0 := by
  by_contra! h
  have hq : 11 ∣ q + 1 := by
    simpa only [Nat.pow_one] using Nat.dvd_trans (Nat.pow_dvd_pow 11 (by omega : 1 ≤ b)) hb
  have hu : 11 ∣ u + 1 := by
    simpa only [Nat.pow_one] using Nat.dvd_trans (Nat.pow_dvd_pow 11 (by omega : 1 ≤ c)) hc
  have hqZero := Nat.mod_eq_zero_of_dvd hq
  have huZero := Nat.mod_eq_zero_of_dvd hu
  have hqMod : q % 11 = 10 := by omega
  have huMod : u % 11 = 10 := by omega
  exact hRes (by rw [Nat.mul_mod, hqMod, huMod])

private theorem big_block_weight {m q u t b c k : ℕ} (negative : Bool)
    (hQ : 10 ^ 45 < q) (hU : 10 ^ 45 < u)
    (hB : block m negative = q * u * t)
    (hFloor : exteriorFloor ^ k ≤ t) (hEmpty : k = 0 → t = 1)
    (hb : 11 ^ b ∣ q + 1) (hc : 11 ^ c ∣ u + 1)
    (hCheck : bigBlockCheck m negative k = true) : b + c ≤ beta k := by
  by_contra! h
  have hPow := Nat.pow_le_pow_right (by decide : 0 < (11 : ℕ)) (show beta k + 1 ≤ b + c by omega)
  have hQPos := Nat.zero_lt_of_lt hQ
  have hUPos := Nat.zero_lt_of_lt hU
  have hBPow : 11 ^ b ≤ q + 1 := Nat.le_of_dvd (Nat.succ_pos _) hb
  have hCPow : 11 ^ c ≤ u + 1 := Nat.le_of_dvd (Nat.succ_pos _) hc
  by_cases hk : k = 0
  · have hBQu : block m negative = q * u := by simpa [hEmpty hk] using hB
    have hRow : block m negative % 11 ≠ 1 ∧
        block m negative + (10 ^ 45 + 1) < (10 ^ 45 + 1) * 11 ^ (beta k + 1) := by
      simpa [bigBlockCheck, hk] using hCheck
    have hSize : (10 ^ 45 + 1) * 11 ^ (b + c) ≤ block m negative + (10 ^ 45 + 1) := by
      rcases some_weight_eq_zero (hBQu ▸ hRow.1) hb hc with hz | hz
      · rw [hz, Nat.zero_add, hBQu]
        refine (Nat.mul_le_mul_left _ hCPow).trans ?_
        rw [Nat.mul_add, Nat.mul_one]
        exact Nat.add_le_add_right (Nat.mul_le_mul_right u (Nat.succ_le_of_lt hQ)) _
      · rw [hz, Nat.add_zero, hBQu, Nat.mul_comm q u]
        refine (Nat.mul_le_mul_left _ hBPow).trans ?_
        rw [Nat.mul_add, Nat.mul_one]
        exact Nat.add_le_add_right (Nat.mul_le_mul_right q (Nat.succ_le_of_lt hU)) _
    exact (Nat.not_lt_of_ge ((Nat.mul_le_mul_left _ hPow).trans hSize)) hRow.2
  · have hRow : 4 * block m negative < exteriorFloor ^ k * 11 ^ (beta k + 1) := by
      simpa [bigBlockCheck, hk] using hCheck
    have hQTwo : q + 1 ≤ 2 * q := by omega
    have hUTwo : u + 1 ≤ 2 * u := by omega
    have hSize : exteriorFloor ^ k * 11 ^ (b + c) ≤ 4 * block m negative := calc
      _ ≤ t * ((2 * q) * (2 * u)) := by
        rw [Nat.pow_add]
        exact Nat.mul_le_mul hFloor (Nat.mul_le_mul (hBPow.trans hQTwo) (hCPow.trans hUTwo))
      _ = 4 * block m negative := by
        rw [hB, show (4 : ℕ) = 2 * 2 by decide]
        ac_rfl
    exact (Nat.not_lt_of_ge ((Nat.mul_le_mul_left _ hPow).trans hSize)) hRow

private def countCheck (cap : ℕ) : Bool :=
  seedCountPairs.all fun (l, j) =>
    (List.range' 1 l).all fun i =>
      decide (2 * 10 ^ (192 + cap) * 11 ^ alpha i ≤ 10 ^ 799 * exteriorFloor ^ (l - i + j) ∨
        8 * 10 ^ (192 + cap) * 11 ^ (alpha i + beta (l - i)) ≤ 10 ^ 1598 * exteriorFloor ^ j ∨
        (l, j, i) ∈ sourceCountTriples cap)

private theorem count_check {cap : ℕ} (hCap : cap = 445 ∨ cap = 503) : countCheck cap = true := by
  rcases hCap with rfl | rfl <;> decide +kernel

/-- The ordinary part budget for the three large binary successors forces the
small seed counts. The blocks contain respectively one and two large binary factors.
The integer i counts the small binary factors in the first block. -/
theorem source_count_triple_mem {m cap D l j i p q u s t a b c : ℕ} (negative : Bool)
    (hm : m = 5314 ∨ m = 5318) (hCap : cap = 445 ∨ cap = 503)
    (hD : D ≤ 10 ^ 192) (hCounts : (l, j) ∈ seedCountPairs) (hi : 1 ≤ i ∧ i ≤ l)
    (hA : block m negative = p * s) (hB : block m (!negative) = q * u * t)
    (hQ : 10 ^ 45 < q) (hU : 10 ^ 45 < u) (hs : s ≤ 10 ^ (45 * i))
    (ht : exteriorFloor ^ (l - i) ≤ t) (htEmpty : l - i = 0 → t = 1)
    (ha : 11 ^ a ∣ p + 1) (hb : 11 ^ b ∣ q + 1) (hc : 11 ^ c ∣ u + 1)
    (hSingle : block m negative * exteriorFloor ^ (l - i + j) < 2 * D * 10 ^ cap * 11 ^ a)
    (hTriple : block m negative * block m (!negative) * exteriorFloor ^ j <
      8 * D * 10 ^ cap * 11 ^ (a + (b + c))) :
    (l, j, i) ∈ sourceCountTriples cap := by
  have hl : l ≤ 5 := by
    simp [seedCountPairs] at hCounts
    omega
  have hSmallMem : i ∈ List.range' 1 5 := List.mem_range'_1.mpr ⟨hi.1, by omega⟩
  have hBigMem : l - i ∈ List.range 5 := List.mem_range.mpr (by omega)
  have hCountIMem : i ∈ List.range' 1 l := List.mem_range'_1.mpr ⟨hi.1, by omega⟩
  have hRows := block_checks hm negative
  simp only [blockChecks, Bool.and_eq_true] at hRows
  obtain ⟨⟨hSizes, hSmallRows⟩, hBigRows⟩ := hRows
  have hSize := of_decide_eq_true hSizes
  have hSmall := of_decide_eq_true (List.all_eq_true.mp hSmallRows i hSmallMem)
  have haHi : a ≤ alpha i := by
    have h := small_block_weight hA ha hSmall.1
      (lt_of_le_of_lt (Nat.add_le_add_left hs _) hSmall.2)
    omega
  have hbcHi := big_block_weight (!negative) hQ hU hB ht htEmpty hb hc
    (List.all_eq_true.mp hBigRows (l - i) hBigMem)
  have hDcap : D * 10 ^ cap ≤ 10 ^ (192 + cap) := by
    rw [Nat.pow_add]
    exact Nat.mul_le_mul_right _ hD
  have hLift (r w w' : ℕ) (hw : w ≤ w') :
      r * D * 10 ^ cap * 11 ^ w ≤ r * 10 ^ (192 + cap) * 11 ^ w' := by
    rw [Nat.mul_assoc r D]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left r hDcap)
      (Nat.pow_le_pow_right (by decide : 0 < (11 : ℕ)) hw)
  have hSingle' := (Nat.mul_le_mul_right (exteriorFloor ^ (l - i + j)) hSize.1.le).trans_lt
    (hSingle.trans_le (hLift 2 a (alpha i) haHi))
  have hTriple' := (Nat.mul_le_mul_right (exteriorFloor ^ j) hSize.2.le).trans_lt
    (hTriple.trans_le (hLift 8 _ _ (Nat.add_le_add haHi hbcHi)))
  have hRow := of_decide_eq_true
    (List.all_eq_true.mp (List.all_eq_true.mp (count_check hCap) (l, j) hCounts) i hCountIMem)
  exact hRow.resolve_left (Nat.not_le_of_lt hSingle') |>.resolve_left (Nat.not_le_of_lt hTriple')

#print axioms some_weight_eq_zero
#print axioms source_count_triple_mem

end OMA.Erdos1052Z11SophieSourceBudget
