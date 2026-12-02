import Erdos1052Z11ReducedCoreBinaryCancellation
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11AbsorbedBinaryLinkRatio

open scoped BigOperators
open private W weight_one from Erdos1052Z11Without240283
open private known_seed_ratio from Erdos1052Z11ReducedCoreBinaryCancellation

set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

private theorem weight_product_ratio {U : Finset ℕ} (hPos : ∀ x ∈ U, 0 < x) :
    (∏ x ∈ U, W x) = (↑(∏ x ∈ U, (x + 1) : ℕ) : ℚ) / (↑(∏ x ∈ U, x : ℕ) : ℚ) := by
  have hWeight (x : ℕ) (hx : x ∈ U) : W x = (↑(x + 1 : ℕ) : ℚ) / (x : ℚ) := by
    have hxRat : (x : ℚ) ≠ 0 := by exact_mod_cast (hPos x hx).ne'
    rw [W, Nat.cast_add, Nat.cast_one, add_div, div_self hxRat]
  rw [Finset.prod_congr rfl hWeight, Finset.prod_div_distrib,
    ← Nat.cast_prod (fun x => x + 1) U, ← Nat.cast_prod (fun x => x) U]

private theorem weight_power_dvd (U : Finset ℕ) :
    (2 : ℕ) ^ (∑ x ∈ U, padicValNat 2 (x + 1)) ∣ ∏ x ∈ U, (x + 1) := by
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_dvd_prod_of_dvd _ _ fun _ _ => pow_padicValNat_dvd

/-- The large binary denominators divide the binary seed numerator. The
large nonseeds they supply divide the binary successor product. After
both cancellations, known successor valuations remove a power of two. -/
theorem absorbed_binary_link_ratio {F : ℚ} {S B R : Finset ℕ} {m a : ℕ}
    (hF : 0 < F) (hCore : (2 : ℕ) ^ a ∣ F.num.toNat)
    (hSmall : ∀ x ∈ S, 0 < x) (hBinary : ∀ x ∈ B, 0 < x)
    (hNonseed : ∀ x ∈ R, 0 < x) (hEven : ∀ x ∈ B, 2 ∣ x + 1)
    (hSeed : (∏ x ∈ B, x) ∣ 2 ^ m + 1) (hLink : (∏ x ∈ R, x) ∣ ∏ x ∈ B, (x + 1))
    (hCoprime : Nat.Coprime 2 (∏ x ∈ R, x))
    (hWeight : a + B.card + (∑ x ∈ S, padicValNat 2 (x + 1)) +
      (∑ x ∈ R, padicValNat 2 (x + 1)) ≤ m) :
    let k := a + B.card + (∑ x ∈ S, padicValNat 2 (x + 1)) +
      (∑ x ∈ R, padicValNat 2 (x + 1))
    let D := F.den * (∏ x ∈ S, x) * 2 ^ (m - k)
    ∃ A : ℕ, 0 < A ∧
      F * (∏ x ∈ S, W x) * (W (2 ^ m) * ∏ x ∈ B, W x) * (∏ x ∈ R, W x) =
        (A : ℚ) / (D : ℚ) := by
  intro k D
  let s := ∑ x ∈ S, padicValNat 2 (x + 1)
  let r := ∑ x ∈ R, padicValNat 2 (x + 1)
  let P := ∏ x ∈ S, x
  let Q := ∏ x ∈ R, x
  have hEvenProd : (2 : ℕ) ^ B.card ∣ ∏ x ∈ B, (x + 1) := by
    rw [← Finset.prod_const (s := B) (2 : ℕ)]
    exact Finset.prod_dvd_prod_of_dvd _ _ hEven
  obtain ⟨u, hu⟩ := hCore
  obtain ⟨v, hv⟩ := weight_power_dvd S
  obtain ⟨w, hw⟩ := weight_power_dvd R
  obtain ⟨c, hc⟩ := hSeed
  obtain ⟨d, hd⟩ := (hCoprime.pow_left B.card).mul_dvd_of_dvd_of_dvd hEvenProd hLink
  change (∏ x ∈ S, (x + 1)) = 2 ^ s * v at hv
  change (∏ x ∈ R, (x + 1)) = 2 ^ r * w at hw
  change (∏ x ∈ B, (x + 1)) = (2 ^ B.card * Q) * d at hd
  have hFNum : (F.num.toNat : ℚ) = (F.num : ℚ) := by
    simpa only [Int.cast_natCast] using
      congrArg (fun z : ℤ => (z : ℚ)) (Int.toNat_of_nonneg (Rat.num_nonneg.mpr hF.le))
  have hFRatio : F = (↑(2 ^ a * u : ℕ) : ℚ) / (F.den : ℚ) := by
    rw [← hu, hFNum, Rat.num_div_den]
  have hMSplit : (2 : ℕ) ^ m =
      2 ^ a * 2 ^ B.card * 2 ^ s * 2 ^ r * 2 ^ (m - k) := by
    rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]
    change (2 : ℕ) ^ m = 2 ^ (k + (m - k))
    rw [Nat.add_sub_of_le hWeight]
  let A := u * v * c * d * w
  have hP : (P : ℚ) ≠ 0 := by exact_mod_cast (Finset.prod_pos hSmall).ne'
  have hQ : (Q : ℚ) ≠ 0 := by exact_mod_cast (Finset.prod_pos hNonseed).ne'
  have hD : (F.den : ℚ) ≠ 0 := by exact_mod_cast (Rat.den_pos F).ne'
  have hTwo (j : ℕ) : (2 : ℚ) ^ j ≠ 0 := pow_ne_zero _ (by decide)
  have hEq :
      F * (∏ x ∈ S, W x) * (W (2 ^ m) * ∏ x ∈ B, W x) * (∏ x ∈ R, W x) =
        (A : ℚ) / (D : ℚ) := calc
    _ = ((↑(2 ^ a * u : ℕ) : ℚ) / (F.den : ℚ)) *
        ((↑(2 ^ s * v : ℕ) : ℚ) / (P : ℚ)) *
        ((↑(c * ((2 ^ B.card * Q) * d) : ℕ) : ℚ) / (↑(2 ^ m : ℕ) : ℚ)) *
        ((↑(2 ^ r * w : ℕ) : ℚ) / (Q : ℚ)) := by
      nth_rw 1 [hFRatio]
      rw [weight_product_ratio hSmall, hv,
        known_seed_ratio (Nat.pow_pos Nat.zero_lt_two) hBinary hc,
        hd, weight_product_ratio hNonseed, hw]
    _ = _ := by
      rw [hMSplit]
      change _ = (↑(u * v * c * d * w : ℕ) : ℚ) /
        (↑(F.den * P * 2 ^ (m - k) : ℕ) : ℚ)
      simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      field_simp [hP, hQ, hD, hTwo]
  have hWPos (x : ℕ) : 0 < W x := zero_lt_one.trans_le (weight_one x)
  have hPos : 0 < F * (∏ x ∈ S, W x) * (W (2 ^ m) * ∏ x ∈ B, W x) *
      (∏ x ∈ R, W x) :=
    mul_pos (mul_pos (mul_pos hF (Finset.prod_pos fun x _ => hWPos x))
      (mul_pos (hWPos _) (Finset.prod_pos fun x _ => hWPos x)))
      (Finset.prod_pos fun x _ => hWPos x)
  refine ⟨A, ?_, hEq⟩
  by_contra! hZero
  rw [hEq, show A = 0 by omega, Nat.cast_zero, zero_div] at hPos
  exact (lt_irrefl (0 : ℚ)) hPos

#print axioms absorbed_binary_link_ratio

end OMA.Erdos1052Z11AbsorbedBinaryLinkRatio
