import Erdos1052Z11OddPartBoundsAt2362
import Erdos1052Z11PrimeElevenSeedOrder
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11TerminalOddPartMod1181

open OMA.Erdos1052Z11OddPartBoundsAt2362 (elevenSeed2362)
open OMA.Erdos1052Z11PrimeElevenSeedOrder
  (four_mul_index_dvd_prime_sub_one_of_eleven_seed)
open private complement_le_of_dvd_add from Erdos1052Z11ElevenTerminalOddPart

set_option exponentiation.threshold 5000

private theorem prime1181 : Nat.Prime 1181 := by decide +kernel

local instance : Fact (Nat.Prime 1181) := ⟨prime1181⟩

/-- Every divisor of the normalized eleven seed at exponent 2362 is
one modulo its prime half-index. -/
theorem eleven_seed2362_divisor_mod1181 {d : ℕ} (hd : d ∣ elevenSeed2362) :
    d % 1181 = 1 := by
  induction d using Nat.recOnMul with
  | zero =>
    exact ((by decide +kernel : 0 < elevenSeed2362).ne' (Nat.zero_dvd.mp hd)).elim
  | one => decide
  | prime p hp =>
    have hPLarge : 61 < p := by
      by_contra! hpSmall
      have hGcd := Nat.dvd_gcd hd (Nat.dvd_factorial hp.pos hpSmall)
      rw [(by decide +kernel : Nat.gcd elevenSeed2362 (Nat.factorial 61) = 1)] at hGcd
      exact hp.ne_one (Nat.dvd_one.mp hGcd)
    have hNormalized : elevenSeed2362 ∣ 1 + 11 ^ (2 * 1181) :=
      Nat.div_dvd_of_dvd (by decide +kernel : (122 : ℕ) ∣ 1 + 11 ^ 2362)
    have hOrder := four_mul_index_dvd_prime_sub_one_of_eleven_seed hp hPLarge
      prime1181 (by decide) (hd.trans hNormalized)
    have hIndex : 1181 ∣ p - 1 := (dvd_mul_left 1181 4).trans hOrder
    have hpLo := hp.two_le
    omega
  | mul a b ha hb =>
    have ha' := ha ((dvd_mul_right a b).trans hd)
    have hb' := hb ((dvd_mul_left b a).trans hd)
    rw [Nat.mul_mod, ha', hb']

/-- The residue of the correction index, computed from the odd part q.
The input c0 is the least positive correction to the seed modulo M. -/
def terminalCorrectionIndex1181 (M c0 q : ℕ) : ℕ :=
  let r : ZMod 1181 := (M : ZMod 1181) * (q : ZMod 1181) - 1
  ((r + 2 - r * (c0 : ZMod 1181)) / (r * (M : ZMod 1181))).val

theorem terminal_correction_index_reduce_q (M c0 q : ℕ) :
    terminalCorrectionIndex1181 M c0 (q % 1181) = terminalCorrectionIndex1181 M c0 q := by
  have hq : ((q % 1181 : ℕ) : ZMod 1181) = (q : ZMod 1181) :=
    (ZMod.natCast_eq_natCast_iff' _ _ _).2 (Nat.mod_mod _ _)
  unfold terminalCorrectionIndex1181
  rw [hq]

/-- The two congruences force the correction to be at least its least
representative modulo M times 1181. -/
theorem terminal_correction_ge_of_mod1181 {M r q Y c : ℕ}
    (hM : 0 < M) (hMNondiv : ¬ 1181 ∣ M) (hrq : r + 1 = M * q)
    (hResidue : 0 < Y % M) (hDvd : M ∣ Y + c) (hCongr : r * c ≡ r + 2 [MOD 1181]) :
    let c0 := M - Y % M
    r % 1181 ≠ 0 ∧ c0 + M * terminalCorrectionIndex1181 M c0 q ≤ c := by
  intro c0
  have hc0 : c0 ≤ c := complement_le_of_dvd_add hResidue hDvd
  have hC0Dvd : M ∣ Y + c0 := by
    refine ⟨Y / M + 1, ?_⟩
    have hDiv := Nat.mod_add_div Y M
    have hRem := Nat.mod_lt Y hM
    dsimp only [c0]
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hDiff : Y + c - (Y + c0) = c - c0 := by omega
  obtain ⟨t, ht⟩ : M ∣ c - c0 := by
    rw [← hDiff]
    exact Nat.dvd_sub hDvd hC0Dvd
  have hc : c = c0 + M * t := by omega
  have hZCongr : (r : ZMod 1181) * (c : ZMod 1181) = (r : ZMod 1181) + 2 := by
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] using
      (ZMod.natCast_eq_natCast_iff _ _ _).2 hCongr
  have hrNonzero : (r : ZMod 1181) ≠ 0 := by
    intro hrZero
    rw [hrZero, zero_mul, zero_add] at hZCongr
    exact (by decide +kernel : (0 : ZMod 1181) ≠ 2) hZCongr
  have hMNonzero : (M : ZMod 1181) ≠ 0 :=
    fun h => hMNondiv ((ZMod.natCast_eq_zero_iff _ _).1 h)
  have hZr : (r : ZMod 1181) = (M : ZMod 1181) * (q : ZMod 1181) - 1 := by
    apply eq_sub_iff_add_eq.mpr
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_mul] using
      congrArg (fun a : ℕ => (a : ZMod 1181)) hrq
  have htZ : (t : ZMod 1181) =
      ((r : ZMod 1181) + 2 - (r : ZMod 1181) * (c0 : ZMod 1181)) /
      ((r : ZMod 1181) * (M : ZMod 1181)) := by
    apply (eq_div_iff (mul_ne_zero hrNonzero hMNonzero)).mpr
    have hcZ : (c : ZMod 1181) = (c0 : ZMod 1181) + (M : ZMod 1181) * (t : ZMod 1181) := by
      simpa only [Nat.cast_add, Nat.cast_mul] using congrArg (fun a : ℕ => (a : ZMod 1181)) hc
    rw [hcZ] at hZCongr
    linear_combination hZCongr
  have htIndex : t % 1181 = terminalCorrectionIndex1181 M c0 q := by
    rw [← ZMod.val_natCast]
    unfold terminalCorrectionIndex1181
    simpa only [← hZr] using congrArg ZMod.val htZ
  have htLe : terminalCorrectionIndex1181 M c0 q ≤ t := htIndex ▸ Nat.mod_le _ _
  refine ⟨fun h => hrNonzero ((ZMod.natCast_eq_zero_iff _ _).2 (Nat.dvd_iff_mod_eq_zero.mpr h)), ?_⟩
  rw [hc]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left M htLe) _

/-- The residue-dependent upper bound for the odd part. -/
def terminalOddPartLimit1181 (M Y q : ℕ) : ℕ :=
  let c0 := M - Y % M
  (151 * Y / (100 * (c0 + M * terminalCorrectionIndex1181 M c0 q)) + 1) / M

/-- The bound depends only on the odd part modulo 1181. -/
theorem terminal_odd_part_limit_reduce_q (M Y q : ℕ) :
    terminalOddPartLimit1181 M Y (q % 1181) = terminalOddPartLimit1181 M Y q := by
  simp only [terminalOddPartLimit1181, terminal_correction_index_reduce_q]

/-- At exponent 2362, the correction bound uses the residue of the odd part
modulo the half-index. A zero residue for r is impossible. -/
theorem terminal_odd_part_le_at_2362_mod1181 {w r y d k q : ℕ}
    (hr : 76 ≤ r) (hk : 2 ≤ k) (hy : y + 1 = k * r)
    (hY : elevenSeed2362 = y * d) (hq : r + 1 = 2 ^ w * q)
    (hResidue : 0 < elevenSeed2362 % 2 ^ w) :
    r % 1181 ≠ 0 ∧ q ≤ terminalOddPartLimit1181 (2 ^ w) elevenSeed2362 q := by
  let Y := elevenSeed2362
  let M := (2 : ℕ) ^ w
  let c := d * (k + 1)
  let c0 := M - Y % M
  have hM : 0 < M := Nat.pow_pos (by decide)
  have hMNondiv : ¬ 1181 ∣ M := by
    intro h
    exact (by decide : ¬ (1181 : ℕ) ∣ 2) (prime1181.dvd_of_dvd_pow h)
  have hDvd : M ∣ Y + c := by
    refine ⟨d * k * q, ?_⟩
    calc
      Y + c = d * (y + 1) + d * k := by change Y = y * d at hY; dsimp only [c]; rw [hY]; ring
      _ = d * (k * r) + d * k := by rw [hy]
      _ = d * k * (r + 1) := by ring
      _ = M * (d * k * q) := by change r + 1 = M * q at hq; rw [hq]; ring
  have hProduct : r * c = Y + d * (r + 1) := by
    calc
      r * c = d * (k * r) + d * r := by dsimp only [c]; ring
      _ = Y + d * (r + 1) := by change Y = y * d at hY; rw [← hy, hY]; ring
  have hYMod : Y % 1181 = 1 := eleven_seed2362_divisor_mod1181 (dvd_refl Y)
  have hdDvd : d ∣ Y := by change Y = y * d at hY; rw [hY]; exact dvd_mul_left d y
  have hdMod : d % 1181 = 1 := eleven_seed2362_divisor_mod1181 hdDvd
  have hCongr : r * c ≡ r + 2 [MOD 1181] := by
    unfold Nat.ModEq
    rw [hProduct, Nat.add_mod Y, Nat.mul_mod d, hYMod, hdMod, Nat.one_mul, Nat.mod_mod]
    rw [Nat.add_mod r 2, Nat.add_mod r 1]
    omega
  obtain ⟨hrMod, hCorrection⟩ :=
    terminal_correction_ge_of_mod1181 hM hMNondiv hq hResidue hDvd hCongr
  change c0 + M * terminalCorrectionIndex1181 M c0 q ≤ c at hCorrection
  have hScale : 100 * (r + 1) ≤ 51 * y := by
    have hOrder := Nat.mul_le_mul_right r hk
    omega
  have hCap : 100 * (r * c) ≤ 151 * Y := by
    change Y = y * d at hY
    calc
      100 * (r * c) = 100 * Y + d * (100 * (r + 1)) := by rw [hProduct]; ring
      _ ≤ 100 * Y + d * (51 * y) := Nat.add_le_add_left (Nat.mul_le_mul_left d hScale) _
      _ = 151 * Y := by rw [hY]; ring
  let B := 100 * (c0 + M * terminalCorrectionIndex1181 M c0 q)
  have hc0Pos : 0 < c0 := Nat.sub_pos_of_lt (Nat.mod_lt Y hM)
  have hB : 0 < B := Nat.mul_pos (by decide) (by omega)
  have hrBound : r ≤ 151 * Y / B := by
    apply (Nat.le_div_iff_mul_le hB).2
    calc
      r * B = 100 * (r * (c0 + M * terminalCorrectionIndex1181 M c0 q)) := by dsimp only [B]; ring
      _ ≤ 100 * (r * c) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hCorrection)
      _ ≤ 151 * Y := hCap
  refine ⟨hrMod, ?_⟩
  change q ≤ (151 * Y / B + 1) / M
  apply (Nat.le_div_iff_mul_le hM).2
  change r + 1 = M * q at hq
  rw [Nat.mul_comm q M, ← hq]
  exact Nat.succ_le_succ hrBound

#print axioms eleven_seed2362_divisor_mod1181
#print axioms terminal_correction_ge_of_mod1181
#print axioms terminal_odd_part_limit_reduce_q
#print axioms terminal_odd_part_le_at_2362_mod1181

end OMA.Erdos1052Z11TerminalOddPartMod1181
