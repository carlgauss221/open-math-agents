import Erdos1052Z11Core45ReducedDenominator
import Batteries.Tactic.OpenPrivate

/-! Two-adic cancellation in the known part of the four-denominator model. -/

namespace OMA.Erdos1052Z11ReducedCoreBinaryCancellation

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open private W from Erdos1052Z11Without240283
open private den_nat_ratio_dvd from Erdos1052Z11Core45ReducedDenominator

set_option maxRecDepth 22000
set_option exponentiation.threshold 12000

/-- The reduced numerator of each 45-prime core retains the core's
two-adic weight. -/
theorem core45_reduced_num_dvd_379 :
    ∀ b ∈ partners,
      (2 : ℕ) ^ 379 ∣ (∏ p ∈ coreWith2179742219647188991 b, W p).num.toNat := by
  decide +kernel

private theorem known_seed_ratio {A k : ℕ} {B : Finset ℕ}
    (hA : 0 < A) (hB : ∀ p ∈ B, 0 < p) (hk : A + 1 = (∏ p ∈ B, p) * k) :
    W A * (∏ p ∈ B, W p) = (↑(k * ∏ p ∈ B, (p + 1) : ℕ) : ℚ) / (A : ℚ) := by
  let P := ∏ p ∈ B, p
  let N := ∏ p ∈ B, (p + 1)
  have hP : 0 < P := Finset.prod_pos hB
  have hWeight (p : ℕ) (hp : 0 < p) : W p = ((↑(p + 1 : ℕ) : ℚ) / (p : ℚ)) := by
    have hn : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
    rw [W, Nat.cast_add, Nat.cast_one, add_div, div_self hn]
  have hProduct : (∏ p ∈ B, W p) = (N : ℚ) / (P : ℚ) := by
    dsimp only [N, P]
    rw [Finset.prod_congr rfl (fun p hp => hWeight p (hB p hp)), Finset.prod_div_distrib,
      ← Nat.cast_prod (fun p => p + 1) B, ← Nat.cast_prod (fun p => p) B]
  change W A * (∏ p ∈ B, W p) = (↑(k * N : ℕ) : ℚ) / (A : ℚ)
  rw [hWeight A hA, hProduct]
  have hkRat : (↑(A + 1 : ℕ) : ℚ) = (P : ℚ) * (k : ℚ) := by exact_mod_cast hk
  rw [hkRat, Nat.cast_mul]
  have hANonzero : (A : ℚ) ≠ 0 := by exact_mod_cast hA.ne'
  have hPNonzero : (P : ℚ) ≠ 0 := by exact_mod_cast hP.ne'
  field_simp [hANonzero, hPNonzero]

/-- The reduced core numerator and the even successors in the known binary
part cancel a power of two without increasing the core's reduced denominator. -/
theorem known_seed_core_den_le {F : ℚ} {B : Finset ℕ} {m a : ℕ}
    (hF : 0 ≤ F) (hCore : (2 : ℕ) ^ a ∣ F.num.toNat)
    (hB : ∀ p ∈ B, 0 < p) (hEven : ∀ p ∈ B, 2 ∣ p + 1)
    (hDiv : (∏ p ∈ B, p) ∣ 2 ^ m + 1) (hWeight : a + B.card ≤ m) :
    (F * (W (2 ^ m) * ∏ p ∈ B, W p)).den ≤ F.den * 2 ^ (m - (a + B.card)) := by
  have hEvenProd : (2 : ℕ) ^ B.card ∣ ∏ p ∈ B, (p + 1) := by
    rw [← Finset.prod_const (s := B) (2 : ℕ)]
    exact Finset.prod_dvd_prod_of_dvd _ _ (fun p hp => hEven p hp)
  obtain ⟨c, hc⟩ := hCore
  obtain ⟨d, hd⟩ := hEvenProd
  obtain ⟨k, hk⟩ := hDiv
  have hNumCast : (F.num.toNat : ℚ) = (F.num : ℚ) := by
    simpa only [Int.cast_natCast] using
      congrArg (fun z : ℤ => (z : ℚ)) (Int.toNat_of_nonneg (Rat.num_nonneg.mpr hF))
  have hCoreRatio : F = (↑(2 ^ a * c : ℕ) : ℚ) / (F.den : ℚ) := by
    rw [← hc, hNumCast, Rat.num_div_den]
  have hPowEq : (2 : ℕ) ^ m = (2 ^ a * 2 ^ B.card) * 2 ^ (m - (a + B.card)) := by
    rw [← pow_add, ← pow_add, Nat.add_sub_of_le hWeight]
  have hDNonzero : (F.den : ℚ) ≠ 0 := by exact_mod_cast (Rat.den_pos F).ne'
  have hRep : F * (W (2 ^ m) * ∏ p ∈ B, W p) =
      (↑(c * k * d : ℕ) : ℚ) / (↑(F.den * 2 ^ (m - (a + B.card)) : ℕ) : ℚ) := by
    calc
      _ = ((↑(2 ^ a * c : ℕ) : ℚ) / (F.den : ℚ)) *
          ((↑(k * (2 ^ B.card * d) : ℕ) : ℚ) /
            (↑((2 ^ a * 2 ^ B.card) * 2 ^ (m - (a + B.card)) : ℕ) : ℚ)) := by
        rw [known_seed_ratio (Nat.pow_pos (by decide)) hB hk, hd, hPowEq]
        exact congrArg (fun x : ℚ => x *
          ((↑(k * (2 ^ B.card * d) : ℕ) : ℚ) /
            (↑((2 ^ a * 2 ^ B.card) * 2 ^ (m - (a + B.card)) : ℕ) : ℚ))) hCoreRatio
      _ = _ := by
        simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
        field_simp [hDNonzero]
  rw [hRep]
  exact Nat.le_of_dvd (Nat.mul_pos (Rat.den_pos F) (Nat.pow_pos (by decide)))
    (den_nat_ratio_dvd _ _)

#print axioms core45_reduced_num_dvd_379
#print axioms known_seed_core_den_le

end OMA.Erdos1052Z11ReducedCoreBinaryCancellation
