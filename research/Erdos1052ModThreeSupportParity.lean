import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace OMA.Erdos1052ModThreeSupportParity

open scoped BigOperators

/-- After extracting and cancelling the common factor `3`, the balance modulo `3`
forces an odd number of simple primes. -/
theorem odd_card_of_balance_mod_three {m e : ℕ} {P : Finset ℕ}
    (hm : m % 2 = 0) (he : e % 2 = 0) (h3 : 3 ∈ P) (h5 : 5 ∈ P)
    (hMod : ∀ q ∈ P, q ≠ 3 → q ≠ 5 → q % 3 = 1)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q) : P.card % 2 = 1 := by
  let T := (P.erase 3).erase 5
  have h5' : 5 ∈ P.erase 3 := Finset.mem_erase.mpr ⟨by decide, h5⟩
  have hSucc : (∏ q ∈ P, (q + 1)) = 4 * (6 * ∏ q ∈ T, (q + 1)) := by
    rw [← Finset.mul_prod_erase P (fun q => q + 1) h3,
      ← Finset.mul_prod_erase (P.erase 3) (fun q => q + 1) h5']
  have hProd : (∏ q ∈ P, q) = 3 * (5 * ∏ q ∈ T, q) := by
    rw [← Finset.mul_prod_erase P (fun q => q) h3,
      ← Finset.mul_prod_erase (P.erase 3) (fun q => q) h5']
  have hMul : 3 * ((2 ^ m + 1) * (1 + 11 ^ e) * 8 * ∏ q ∈ T, (q + 1)) =
      3 * (2 ^ (m + 1) * 11 ^ e * 5 * ∏ q ∈ T, q) := by
    rw [hSucc, hProd] at E
    calc
      _ = (2 ^ m + 1) * (1 + 11 ^ e) * (4 * (6 * ∏ q ∈ T, (q + 1))) := by ring
      _ = 2 ^ (m + 1) * 11 ^ e * (3 * (5 * ∏ q ∈ T, q)) := E
      _ = _ := by ring
  have hReduced := Nat.eq_of_mul_eq_mul_left (by decide : 0 < (3 : ℕ)) hMul
  have hZ := congrArg (Nat.cast : ℕ → ZMod 3) hReduced
  push_cast at hZ
  have hOne (q : ℕ) (hq : q ∈ T) : (q : ZMod 3) = 1 := by
    obtain ⟨hq5, hq'⟩ := Finset.mem_erase.mp hq
    obtain ⟨hq3, hqP⟩ := Finset.mem_erase.mp hq'
    change (q : ZMod 3) = ((1 : ℕ) : ZMod 3)
    exact (ZMod.natCast_eq_natCast_iff' q 1 3).mpr (hMod q hqP hq3 hq5)
  have hSuccZ : (∏ q ∈ T, ((q : ZMod 3) + 1)) = (2 : ZMod 3) ^ T.card := by
    calc
      _ = ∏ _q ∈ T, (2 : ZMod 3) := Finset.prod_congr rfl fun q hq => by
        rw [hOne q hq]
        decide
      _ = _ := Finset.prod_const _
  have hProdZ : (∏ q ∈ T, (q : ZMod 3)) = 1 := Finset.prod_eq_one hOne
  have hTwoSq : (2 : ZMod 3) ^ 2 = 1 := by decide
  have hElevenSq : (11 : ZMod 3) ^ 2 = 1 := by decide
  have hTwoEven : (2 : ZMod 3) ^ m = 1 := by
    obtain ⟨u, hu⟩ : ∃ u, m = 2 * u := ⟨m / 2, by omega⟩
    rw [hu, pow_mul, hTwoSq, one_pow]
  have hTwoNext : (2 : ZMod 3) ^ (m + 1) = 2 := by rw [pow_succ, hTwoEven, one_mul]
  have hElevenEven : (11 : ZMod 3) ^ e = 1 := by
    obtain ⟨u, hu⟩ : ∃ u, e = 2 * u := ⟨e / 2, by omega⟩
    rw [hu, pow_mul, hElevenSq, one_pow]
  have hLeft : ((1 + 1) * (1 + 1) * 8 : ZMod 3) = 2 := by decide
  have hRight : (2 * 1 * 5 * 1 : ZMod 3) = 1 := by decide
  have hResidue : (2 : ZMod 3) * (2 : ZMod 3) ^ T.card = 1 := by
    simpa only [hTwoNext, hTwoEven, hElevenEven, hSuccZ, hProdZ, hLeft, hRight] using hZ
  have hOdd : T.card % 2 = 1 := by
    by_contra h
    obtain ⟨u, hu⟩ : ∃ u, T.card = 2 * u := ⟨T.card / 2, by omega⟩
    rw [hu, pow_mul, hTwoSq, one_pow, mul_one] at hResidue
    exact (by decide : (2 : ZMod 3) ≠ 1) hResidue
  have hCard3 := Finset.card_erase_add_one h3
  have hCard5 : T.card + 1 = (P.erase 3).card := Finset.card_erase_add_one h5'
  omega

end OMA.Erdos1052ModThreeSupportParity
