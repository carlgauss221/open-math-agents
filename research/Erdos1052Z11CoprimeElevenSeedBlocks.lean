import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement

namespace OMA.Erdos1052Z11CoprimeElevenSeedBlocks

private def seedAt (a : ℕ) : ℕ := 1 + 11 ^ (2 * a)

private theorem seed_dvd_mul_index {a d : ℕ} (hd : Odd d) : seedAt a ∣ seedAt (a * d) := by
  unfold seedAt
  rw [← Nat.mul_assoc, pow_mul 11 (2 * a) d]
  simpa only [one_pow] using hd.nat_add_dvd_pow_add_pow 1 ((11 : ℕ) ^ (2 * a))

private theorem common_seed_divisor_dvd_122 {a d p : ℕ}
    (ha : Odd a) (had : a.Coprime d) (hpa : p ∣ seedAt a) (hpd : p ∣ seedAt d) : p ∣ 122 := by
  have seed_neg {x : ℕ} (hx : p ∣ seedAt x) : (121 : ZMod p) ^ x = -1 := by
    have hz := (ZMod.natCast_eq_zero_iff _ p).mpr hx
    change ((1 + 11 ^ (2 * x) : ℕ) : ZMod p) = 0 at hz
    have hSquare : ((11 : ℕ) : ZMod p) ^ 2 = (121 : ZMod p) := by
      rw [← Nat.cast_pow]
      rfl
    rw [Nat.cast_add, Nat.cast_one, Nat.cast_pow, pow_mul, hSquare] at hz
    exact eq_neg_of_add_eq_zero_right hz
  have order_dvd {x : ℕ} (hx : p ∣ seedAt x) : orderOf (121 : ZMod p) ∣ 2 * x := by
    apply orderOf_dvd_of_pow_eq_one
    rw [Nat.mul_comm, pow_mul, seed_neg hx]
    simp
  have hOrder := Nat.dvd_gcd (order_dvd hpa) (order_dvd hpd)
  rw [Nat.gcd_mul_left, had.gcd_eq_one, Nat.mul_one] at hOrder
  have hSquare := orderOf_dvd_iff_pow_eq_one.mp hOrder
  obtain ⟨k, hk⟩ := ha
  have hNeg := seed_neg hpa
  rw [hk, pow_succ, pow_mul, hSquare, one_pow, one_mul] at hNeg
  have hZero : ((122 : ℕ) : ZMod p) = 0 := by
    rw [show 122 = (121 : ℕ) + 1 by decide, Nat.cast_add, Nat.cast_one]
    change (121 : ZMod p) + 1 = 0
    rw [hNeg, neg_add_cancel]
  exact (ZMod.natCast_eq_zero_iff 122 p).mp hZero

set_option exponentiation.threshold 394 in
/-- The two normalized eleven seeds and the cross quotient all exceed `10 ^ 394`. -/
theorem coprime_eleven_seed_blocks_with_quotients_large {a d : ℕ}
    (ha : Odd a) (hd : Odd d) (haLo : 191 ≤ a) (hdLo : 191 ≤ d) (had : a.Coprime d)
    (hNo2 : ¬ 2 ∣ (1 + 11 ^ (2 * (a * d))) / 122)
    (hNo61 : ¬ 61 ∣ (1 + 11 ^ (2 * (a * d))) / 122) :
    ∃ A B C : ℕ, (1 + 11 ^ (2 * (a * d))) / 122 = A * B * C ∧
      10 ^ 394 < A ∧ 10 ^ 394 < B ∧ 10 ^ 394 < C ∧
      A = (1 + 11 ^ (2 * a)) / 122 ∧ B = (1 + 11 ^ (2 * d)) / 122 := by
  let A := seedAt a / 122
  let B := seedAt d / 122
  let Y := seedAt (a * d) / 122
  have hBase : ∀ x : ℕ, Odd x → 122 ∣ seedAt x := by
    intro x hx
    simpa only [Nat.one_mul, show seedAt 1 = 122 by decide] using seed_dvd_mul_index (a := 1) hx
  have ha122 := hBase a ha
  have hd122 := hBase d hd
  have haSeed : seedAt a ∣ seedAt (a * d) := seed_dvd_mul_index hd
  have hdSeed : seedAt d ∣ seedAt (a * d) := by
    rw [Nat.mul_comm a d]
    exact seed_dvd_mul_index ha
  have hAMul : 122 * A = seedAt a := Nat.mul_div_cancel' ha122
  have hBMul : 122 * B = seedAt d := Nat.mul_div_cancel' hd122
  have hYMul : 122 * Y = seedAt (a * d) := Nat.mul_div_cancel' (ha122.trans haSeed)
  have hADvd : A ∣ Y := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 122) (by rwa [hAMul, hYMul])
  have hBDvd : B ∣ Y := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 122) (by rwa [hBMul, hYMul])
  have hCo : A.Coprime B := by
    by_contra hNot
    obtain ⟨p, hp, hpGcd⟩ := Nat.exists_prime_and_dvd hNot
    have hpA := hpGcd.trans (Nat.gcd_dvd_left A B)
    have hpB := hpGcd.trans (Nat.gcd_dvd_right A B)
    have hp122 : p ∣ 2 * 61 := common_seed_divisor_dvd_122 ha had
      (hpA.trans (Nat.div_dvd_of_dvd ha122)) (hpB.trans (Nat.div_dvd_of_dvd hd122))
    have hpY := hpA.trans hADvd
    rcases hp.dvd_mul.mp hp122 with hp2 | hp61
    · rw [(Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp2] at hpY
      exact hNo2 hpY
    · rw [(Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 61)).mp hp61] at hpY
      exact hNo61 hpY
  have hAB : A * B ∣ Y := hCo.mul_dvd_of_dvd_of_dvd hADvd hBDvd
  let C := Y / (A * B)
  have hFactor : A * B * C = Y := Nat.mul_div_cancel' hAB
  have factor_lower {x : ℕ} (hx : 191 ≤ x) (hDiv : 122 ∣ seedAt x) :
      (10 : ℕ) ^ 394 < seedAt x / 122 := by
    apply (Nat.lt_div_iff_mul_lt_of_dvd (by decide) hDiv).mpr
    calc
      _ < (11 : ℕ) ^ 382 := by decide +kernel
      _ ≤ (11 : ℕ) ^ (2 * x) := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 2 hx)
      _ < seedAt x := Nat.lt_add_of_pos_left (by decide)
  have hSeedUpper (x : ℕ) : seedAt x ≤ (11 : ℕ) ^ (2 * x + 1) := by
    have hPositive := Nat.pow_pos (n := 2 * x) (by decide : 0 < (11 : ℕ))
    unfold seedAt
    rw [pow_succ]
    omega
  have hDivisorUpper : 122 * (A * B) ≤ (11 : ℕ) ^ (2 * a + 1 + (2 * d + 1)) := by
    have hBLe : B ≤ seedAt d := Nat.le_of_dvd (Nat.add_pos_left (by decide) _)
      (Nat.div_dvd_of_dvd hd122)
    rw [← Nat.mul_assoc, hAMul, pow_add]
    exact Nat.mul_le_mul (hSeedUpper a) (hBLe.trans (hSeedUpper d))
  have hExpGap : 379 + (2 * a + 1 + (2 * d + 1)) ≤ 2 * (a * d) := by
    have h₁ := Nat.mul_le_mul_left a (show 3 ≤ d by omega)
    have h₂ := Nat.mul_le_mul_right d (show 3 ≤ a by omega)
    omega
  have hLarge : (10 : ℕ) ^ 394 * (122 * (A * B)) < seedAt (a * d) := calc
    _ ≤ (11 : ℕ) ^ 379 * 11 ^ (2 * a + 1 + (2 * d + 1)) :=
      Nat.mul_le_mul (by decide +kernel) hDivisorUpper
    _ = (11 : ℕ) ^ (379 + (2 * a + 1 + (2 * d + 1))) := (pow_add _ _ _).symm
    _ ≤ (11 : ℕ) ^ (2 * (a * d)) := Nat.pow_le_pow_right (by decide) hExpGap
    _ < seedAt (a * d) := Nat.lt_add_of_pos_left (by decide)
  have hSeedFactor : seedAt (a * d) = (122 * (A * B)) * C := by
    rw [Nat.mul_assoc, hFactor, hYMul]
  rw [Nat.mul_comm ((10 : ℕ) ^ 394), hSeedFactor] at hLarge
  exact ⟨A, B, C, hFactor.symm, factor_lower haLo ha122, factor_lower hdLo hd122,
    Nat.lt_of_mul_lt_mul_left hLarge, rfl, rfl⟩

set_option exponentiation.threshold 394 in
/-- The two blocks from the split indices are their normalized eleven seeds. -/
theorem coprime_eleven_seed_blocks_with_quotients {a d : ℕ}
    (ha : Odd a) (hd : Odd d) (haLo : 191 ≤ a) (hdLo : 191 ≤ d) (had : a.Coprime d)
    (hNo2 : ¬ 2 ∣ (1 + 11 ^ (2 * (a * d))) / 122)
    (hNo61 : ¬ 61 ∣ (1 + 11 ^ (2 * (a * d))) / 122) :
    ∃ A B C : ℕ, (1 + 11 ^ (2 * (a * d))) / 122 = A * B * C ∧
      10 ^ 265 < A ∧ 10 ^ 265 < B ∧ 10 ^ 265 < C ∧
      A = (1 + 11 ^ (2 * a)) / 122 ∧ B = (1 + 11 ^ (2 * d)) / 122 := by
  obtain ⟨A, B, C, hFactor, hA, hB, hC, hANorm, hBNorm⟩ :=
    coprime_eleven_seed_blocks_with_quotients_large ha hd haLo hdLo had hNo2 hNo61
  have hFloor : (10 : ℕ) ^ 265 ≤ 10 ^ 394 :=
    Nat.pow_le_pow_right (by decide : 0 < (10 : ℕ)) (by decide : 265 ≤ 394)
  exact ⟨A, B, C, hFactor, hFloor.trans_lt hA, hFloor.trans_lt hB, hFloor.trans_lt hC,
    hANorm, hBNorm⟩

/-- A nontrivial coprime split of the eleven half-index gives three large quotient factors. -/
theorem coprime_eleven_seed_blocks {a d : ℕ}
    (ha : Odd a) (hd : Odd d) (haLo : 191 ≤ a) (hdLo : 191 ≤ d) (had : a.Coprime d)
    (hNo2 : ¬ 2 ∣ (1 + 11 ^ (2 * (a * d))) / 122)
    (hNo61 : ¬ 61 ∣ (1 + 11 ^ (2 * (a * d))) / 122) :
    ∃ A B C : ℕ, (1 + 11 ^ (2 * (a * d))) / 122 = A * B * C ∧
      10 ^ 265 < A ∧ 10 ^ 265 < B ∧ 10 ^ 265 < C := by
  obtain ⟨A, B, C, hFactor, hA, hB, hC, _, _⟩ :=
    coprime_eleven_seed_blocks_with_quotients ha hd haLo hdLo had hNo2 hNo61
  exact ⟨A, B, C, hFactor, hA, hB, hC⟩

end OMA.Erdos1052Z11CoprimeElevenSeedBlocks
