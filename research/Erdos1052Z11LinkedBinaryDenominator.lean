import Erdos1052Z11ReducedCoreBinaryCancellation
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11LinkedBinaryDenominator

open scoped BigOperators
open private W from Erdos1052Z11Without240283
open private den_nat_ratio_dvd from Erdos1052Z11Core45ReducedDenominator
open private known_seed_ratio from Erdos1052Z11ReducedCoreBinaryCancellation

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

/-- A large prime supplied by a binary successor can be absorbed with the
binary factors. Its even successor gives one more cancellation of two. -/
theorem linked_binary_core_den_le {F : ℚ} {B : Finset ℕ} {m a q p : ℕ}
    (hF : 0 ≤ F) (hCore : (2 : ℕ) ^ a ∣ F.num.toNat)
    (hB : ∀ x ∈ B, 0 < x) (hEven : ∀ x ∈ B, 2 ∣ x + 1)
    (hDiv : (∏ x ∈ B, x) ∣ 2 ^ m + 1)
    (hq : q.Prime) (hq2 : q ≠ 2) (hp : p ∈ B) (hLink : q ∣ p + 1)
    (hWeight : a + (B.card + 1) ≤ m) :
    (F * ((W (2 ^ m) * ∏ x ∈ B, W x) * W q)).den ≤
      F.den * 2 ^ (m - (a + (B.card + 1))) := by
  let U := ∏ x ∈ B, (x + 1)
  have hEvenU : (2 : ℕ) ^ B.card ∣ U := by
    dsimp only [U]
    rw [← Finset.prod_const (s := B) (2 : ℕ)]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun x hx => hEven x hx
  have hqU : q ∣ U := hLink.trans (Finset.dvd_prod_of_mem (fun x => x + 1) hp)
  have hCoprime : Nat.Coprime 2 q := (Nat.coprime_primes (by decide) hq).mpr hq2.symm
  obtain ⟨d, hd⟩ := (hCoprime.pow_left B.card).mul_dvd_of_dvd_of_dvd hEvenU hqU
  obtain ⟨c, hc⟩ := hCore
  obtain ⟨k, hk⟩ := hDiv
  obtain ⟨j, hj⟩ := hq.odd_of_ne_two hq2
  have hqEven : q + 1 = 2 * (j + 1) := by omega
  have hNumCast : (F.num.toNat : ℚ) = (F.num : ℚ) := by
    simpa only [Int.cast_natCast] using
      congrArg (fun z : ℤ => (z : ℚ)) (Int.toNat_of_nonneg (Rat.num_nonneg.mpr hF))
  have hCoreRatio : F = (↑(2 ^ a * c : ℕ) : ℚ) / (F.den : ℚ) := by
    rw [← hc, hNumCast, Rat.num_div_den]
  let s := m - (a + (B.card + 1))
  have hPowEq : (2 : ℕ) ^ m = (2 ^ a * (2 ^ B.card * 2)) * 2 ^ s := by
    rw [← pow_succ, ← pow_add, ← pow_add, Nat.add_sub_of_le hWeight]
  have hqQ : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne_zero
  have hWq : W q = (↑(q + 1 : ℕ) : ℚ) / (q : ℚ) := by
    rw [W, Nat.cast_add, Nat.cast_one, add_div, div_self hqQ]
  have hKnown : (W (2 ^ m) * ∏ x ∈ B, W x) = (↑(k * U : ℕ) : ℚ) / (↑(2 ^ m : ℕ) : ℚ) :=
    known_seed_ratio (Nat.pow_pos (by decide)) hB hk
  have hD : (F.den : ℚ) ≠ 0 := by exact_mod_cast F.den_pos.ne'
  have hRep : F * ((W (2 ^ m) * ∏ x ∈ B, W x) * W q) =
      (↑(c * k * d * (j + 1) : ℕ) : ℚ) / (↑(F.den * 2 ^ s : ℕ) : ℚ) := by
    calc
      _ = ((↑(2 ^ a * c : ℕ) : ℚ) / (F.den : ℚ)) *
          (((↑(k * ((2 ^ B.card * q) * d) : ℕ) : ℚ) /
            (↑((2 ^ a * (2 ^ B.card * 2)) * 2 ^ s : ℕ) : ℚ)) *
            ((↑(2 * (j + 1) : ℕ) : ℚ) / (q : ℚ))) := by
        rw [hKnown, hWq, hd, hqEven, hPowEq]
        exact congrArg (fun R : ℚ => R * _) hCoreRatio
      _ = _ := by
        simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
        field_simp [hD, hqQ]
  rw [hRep]
  exact Nat.le_of_dvd (Nat.mul_pos F.den_pos (Nat.pow_pos (by decide)))
    (den_nat_ratio_dvd _ _)

#print axioms linked_binary_core_den_le

end OMA.Erdos1052Z11LinkedBinaryDenominator
