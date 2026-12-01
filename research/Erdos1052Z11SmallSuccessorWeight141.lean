import Erdos1052PrimeIndexCertificates
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SmallSuccessorWeight141

open private squarePower squarePower_ne_one from Erdos1052PrimeIndexCertificates

set_option maxRecDepth 18000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 512

private def candidate (i : ℕ) : ℕ := 2 ^ 142 * (3 * i + 2) - 1

private def smallDivisor (i : ℕ) : ℕ :=
  [23, 251, 31, 7, 5, 13, 409, 19, 0, 5, 7, 6841,
   17, 37, 5, 11, 47, 7, 13, 5, 167, 83, 1549, 23,
   5, 73, 11, 317, 199, 5, 2591, 7, 0, 31, 5, 0,
   59, 11, 7, 5, 38113, 0, 0, 0, 5, 7, 17, 197,
   11, 5, 37, 0, 7, 13313, 5, 29, 503, 13, 1559, 5][i]?.getD 0

private def candidateCheck (i : ℕ) : Bool :=
  let p := candidate i
  let d := smallDivisor i
  if d = 0 then decide (squarePower p 3 150 (p - 1) % p ≠ 1 % p)
  else decide (1 < d ∧ d < p ∧ d ∣ p)

private theorem candidates_checked : (List.range 60).all candidateCheck = true := by
  have h₀ : (List.range' 0 15).all candidateCheck = true := by decide +kernel
  have h₁ : (List.range' 15 15).all candidateCheck = true := by decide +kernel
  have h₂ : (List.range' 30 15).all candidateCheck = true := by decide +kernel
  have h₃ : (List.range' 45 15).all candidateCheck = true := by decide +kernel
  rw [show List.range 60 = List.range' 0 15 ++ List.range' 15 15 ++
    List.range' 30 15 ++ List.range' 45 15 by decide +kernel]
  simp only [List.all_append, h₀, h₁, h₂, h₃, Bool.and_self]

/-- The high binary successor valuations below the small-exterior cutoff
would force one of sixty composite integers. -/
theorem small_successor_weight_le_141 {p : ℕ} (hpPrime : p.Prime)
    (hpMod : p % 3 = 1) (hpHi : p ≤ 10 ^ 45) : padicValNat 2 (p + 1) ≤ 141 := by
  by_contra! hHigh
  have hdvd : (2 : ℕ) ^ 142 ∣ p + 1 :=
    (pow_dvd_pow 2 (Nat.succ_le_of_lt hHigh)).trans pow_padicValNat_dvd
  have hPow := Nat.le_of_dvd (Nat.succ_pos p) hdvd
  obtain ⟨d, hd⟩ := hdvd
  have hdLe : d ≤ 179 := by
    have hProd : d * (2 : ℕ) ^ 142 ≤ 10 ^ 45 + 1 := by
      rw [Nat.mul_comm, ← hd]
      exact Nat.add_le_add_right hpHi 1
    have hBound := (Nat.le_div_iff_mul_le (show (0 : ℕ) < 2 ^ 142 by decide +kernel)).mpr hProd
    rwa [show ((10 : ℕ) ^ 45 + 1) / 2 ^ 142 = 179 by decide +kernel] at hBound
  have hdMod : d % 3 = 2 := by
    have hSucc : (p + 1) % 3 = 2 := by
      rw [Nat.add_mod, hpMod]
    rw [hd, Nat.mul_mod, show (2 : ℕ) ^ 142 % 3 = 1 by decide +kernel, one_mul, Nat.mod_mod] at hSucc
    exact hSucc
  let i := d / 3
  have hi : i < 60 := (Nat.div_lt_iff_lt_mul (by decide : (0 : ℕ) < 3)).mpr
    (hdLe.trans_lt (by decide))
  have hdEq : d = 3 * i + 2 := by
    have hdSplit := (Nat.mod_add_div d 3).symm
    rw [hdMod, Nat.add_comm] at hdSplit
    exact hdSplit
  have hpEq : p = candidate i := by rw [candidate, ← hdEq, ← hd, Nat.add_sub_cancel]
  have hCheck := List.all_eq_true.mp candidates_checked i (List.mem_range.mpr hi)
  simp only [candidateCheck, ← hpEq] at hCheck
  split at hCheck
  · have hExp : p - 1 < (2 : ℕ) ^ 150 :=
      ((Nat.sub_le p 1).trans hpHi).trans_lt (by decide +kernel)
    have hBig : 3 < p := Nat.lt_of_succ_lt_succ
      ((by decide +kernel : (3 : ℕ) + 1 < 2 ^ 142).trans_le hPow)
    let hPrimeFact : Fact p.Prime := ⟨hpPrime⟩
    have hThree : (3 : ZMod p) ≠ 0 := fun hZero =>
      hBig.not_ge (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 3 p).mp hZero))
    exact (squarePower_ne_one hExp (of_decide_eq_true hCheck)) (ZMod.pow_card_sub_one_eq_one hThree)
  · obtain ⟨hLo,hHi,hDvd⟩ := of_decide_eq_true hCheck
    exact ((Nat.dvd_prime hpPrime).mp hDvd).elim hLo.ne' hHi.ne

#print axioms small_successor_weight_le_141

end OMA.Erdos1052Z11SmallSuccessorWeight141
