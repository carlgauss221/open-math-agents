import Erdos1052Z11MixedDenominatorGap
import Batteries.Tactic.OpenPrivate

/-! Cancellation of known seed factors and a bound on two factors of the tail. -/

namespace OMA.Erdos1052Z11KnownSeedDenominators

open scoped BigOperators
open OMA.Erdos1052Z11MixedDenominatorGap (exists_mixed_denominator_prefix_of_scale)
open private W from Erdos1052Z11Without240283
open private den_nat_ratio_dvd from Erdos1052Z11Core45ReducedDenominator

/-- If the known prime factors divide the seed numerator, absorbing their
weights with the seed introduces at most the seed-power denominator. -/
theorem known_seed_den_le {A : ℕ} {B : Finset ℕ}
    (hA : 0 < A) (hB : ∀ p ∈ B, 0 < p) (hDiv : (∏ p ∈ B, p) ∣ A + 1) :
    (W A * (∏ p ∈ B, W p)).den ≤ A := by
  let P := ∏ p ∈ B, p
  let N := ∏ p ∈ B, (p + 1)
  have hP : 0 < P := Finset.prod_pos hB
  obtain ⟨k, hk⟩ := hDiv
  change A + 1 = P * k at hk
  have hWeight (p : ℕ) (hp : 0 < p) : W p = ((↑(p + 1 : ℕ) : ℚ) / (p : ℚ)) := by
    have hn : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
    rw [W, Nat.cast_add, Nat.cast_one, add_div, div_self hn]
  have hProduct : (∏ p ∈ B, W p) = (N : ℚ) / (P : ℚ) := by
    dsimp only [N, P]
    rw [Finset.prod_congr rfl (fun p hp => hWeight p (hB p hp)), Finset.prod_div_distrib,
      ← Nat.cast_prod (fun p => p + 1) B, ← Nat.cast_prod (fun p => p) B]
  have hRatio : W A * (∏ p ∈ B, W p) = (↑(k * N : ℕ) : ℚ) / (A : ℚ) := by
    rw [hWeight A hA, hProduct]
    have hkRat : (↑(A + 1 : ℕ) : ℚ) = (P : ℚ) * (k : ℚ) := by exact_mod_cast hk
    rw [hkRat, Nat.cast_mul]
    have hANonzero : (A : ℚ) ≠ 0 := by exact_mod_cast hA.ne'
    have hPNonzero : (P : ℚ) ≠ 0 := by exact_mod_cast hP.ne'
    field_simp [hANonzero, hPNonzero]
  rw [hRatio]
  exact Nat.le_of_dvd hA (den_nat_ratio_dvd _ _)

/-- With four tail denominators, the designated denominator is already
bounded by the first three steps, or the two support primes have product
below the sixth power of the gap scale. -/
theorem two_support_product_bound {D E : Finset ℕ} {x L : ℕ} {R : ℚ}
    (hD : D.card = 4) (hxD : x ∈ D)
    (hED : E ⊆ D.erase x) (hE : E.card = 2)
    (hPos : ∀ p ∈ D, 0 < p) (hR : 0 ≤ R)
    (hScale : 1022 * R.den < L) (hBalance : R * (∏ p ∈ D, W p) = 2) :
    x < L ^ 4 ∨ (∏ p ∈ E, p) < L ^ 6 := by
  by_cases hx : x < L ^ 4
  · exact Or.inl hx
  refine Or.inr ?_
  have hLPos : 0 < L := (Nat.zero_le _).trans_lt hScale
  have hErase : (D.erase x).card = 3 := by
    rw [Finset.card_erase_of_mem hxD, hD]
  have hWithout {U : Finset ℕ} (hUD : U ⊆ D) (hBound : ∀ p ∈ U, p < L ^ 4) :
      U ⊆ D.erase x := by
    intro p hp
    have hNe : p ≠ x := fun eq => hx (eq ▸ hBound p hp)
    exact Finset.mem_erase.mpr ⟨hNe, hUD hp⟩
  obtain ⟨U3, hU3D, hU3Card, hU3Bound, _⟩ :=
    exists_mixed_denominator_prefix_of_scale (k := 3) (show D.card ≤ 9 by omega)
      (show 3 ≤ D.card by omega) hPos hR hScale hBalance
  change (∀ p ∈ U3, p < L ^ 4) at hU3Bound
  have hU3Eq : U3 = D.erase x :=
    Finset.eq_of_subset_of_card_le (hWithout hU3D hU3Bound) (by omega)
  obtain ⟨U2, hU2D, hU2Card, hU2Bound, _⟩ :=
    exists_mixed_denominator_prefix_of_scale (k := 2) (show D.card ≤ 9 by omega)
      (show 2 ≤ D.card by omega) hPos hR hScale hBalance
  change (∀ p ∈ U2, p < L ^ 2) at hU2Bound
  have hPow : L ^ 2 ≤ L ^ 4 := Nat.pow_le_pow_right hLPos (by decide)
  have hU2Erase := hWithout hU2D (fun p hp => (hU2Bound p hp).trans_le hPow)
  have hMeet : ¬ Disjoint U2 E := by
    intro hDis
    have hCard := Finset.card_le_card (Finset.union_subset hU2Erase hED)
    rw [Finset.card_union_of_disjoint hDis, hU2Card, hE, hErase] at hCard
    omega
  obtain ⟨y, hy⟩ := Finset.not_disjoint_iff_nonempty_inter.mp hMeet
  obtain ⟨hyU2, hyE⟩ := Finset.mem_inter.mp hy
  have hCardOne : (E.erase y).card = 1 := by
    rw [Finset.card_erase_of_mem hyE, hE]
  obtain ⟨z, hzSet⟩ := Finset.card_eq_one.mp hCardOne
  have hzE : z ∈ E := Finset.mem_of_mem_erase (hzSet.symm ▸ Finset.mem_singleton_self z)
  have hzErase := hED hzE
  have hzBound := hU3Bound z (hU3Eq.symm ▸ hzErase)
  have hzPos := hPos z (Finset.mem_of_mem_erase hzErase)
  calc
    (∏ p ∈ E, p) = y * (∏ p ∈ E.erase y, p) :=
      (Finset.mul_prod_erase E (fun p : ℕ => p) hyE).symm
    _ = y * z := by rw [hzSet, Finset.prod_singleton]
    _ < L ^ 2 * z := Nat.mul_lt_mul_of_pos_right (hU2Bound y hyU2) hzPos
    _ ≤ L ^ 2 * L ^ 4 := Nat.mul_le_mul_left _ hzBound.le
    _ = L ^ 6 := (pow_add L 2 4).symm

#print axioms known_seed_den_le
#print axioms two_support_product_bound

end OMA.Erdos1052Z11KnownSeedDenominators
