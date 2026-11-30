import Erdos1052Z11TwelveSeedResiduals
import Erdos1052Z11TwelveElevenBound
import Erdos1052Z11SeedGcdCancellation
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Squarefree
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11TwelveSeedCancellation

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11SeedGcdCancellation (div_gcd_dvd_of_dvd_mul)
open OMA.Erdos1052Z11TwelveSeedResiduals
  (earlySeedCandidates earlySeedProduct elevenSeed binary_seed_remainder_gt_product
    eleven_seed_remainder_gt eleven_seed_remainder_gt_product thirteen_squared_dvd_eleven_seed_78)
open private eleven_seed_pos from Erdos1052Z11TwelveSeedResiduals
open private half_seed_spec from Erdos1052Z11TwelveElevenBound
open private no_even_seed_of_mod_four from Erdos1052Z11UniqueSource46137211

private theorem simple_product_squarefree {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) :
    Squarefree (∏ p ∈ P, p) := by
  refine Finset.squarefree_prod_of_pairwise_isCoprime ?_ fun p hp => (hP p hp).prime.squarefree
  intro p hp q hq hpq
  apply Nat.coprime_iff_isRelPrime.mp
  exact (hP p hp).coprime_iff_not_dvd.mpr fun hDvd =>
    hpq ((Nat.prime_dvd_prime_iff_eq (hP p hp) (hP q hq)).mp hDvd)

private theorem coprime_seeds_of_not_one_mod_four {m e p : ℕ} (hp : p.Prime) (hpTwo : p ≠ 2)
    (hpOne : p % 4 ≠ 1) (hmEven : m % 2 = 0) (heEven : e % 2 = 0) :
    ((2 ^ m + 1) * elevenSeed e).Coprime p := by
  have hOdd := hp.eq_two_or_odd.resolve_left hpTwo
  have hpThree : p % 4 = 3 := by omega
  have hNoBinary : ¬ p ∣ 2 ^ m + 1 := no_even_seed_of_mod_four hp hpThree hmEven
  have hNoEleven : ¬ p ∣ 11 ^ e + 1 := no_even_seed_of_mod_four hp hpThree heEven
  have hDouble : 2 * elevenSeed e = 11 ^ e + 1 := by
    simpa only [elevenSeed, add_comm] using (half_seed_spec heEven).1
  have hHalfDvd : elevenSeed e ∣ 11 ^ e + 1 := by rw [← hDouble]; exact dvd_mul_left _ _
  refine (hp.coprime_iff_not_dvd.mpr fun hDvd => ?_).symm
  rcases hp.dvd_mul.mp hDvd with hBinary | hEleven
  · exact hNoBinary hBinary
  · exact hNoEleven (hEleven.trans hHalfDvd)

private theorem seed_product_dvd_catalog_tail {b m e T : ℕ} {D : Finset ℕ}
    (hD : ∀ p ∈ D, p.Prime ∧ p ≠ 2) (hmEven : m % 2 = 0) (heEven : e % 2 = 0)
    (hAllowed : ∀ p ∈ D, p % 4 = 1 → p ∈ earlySeedCandidates b)
    (hDvd : (2 ^ m + 1) * elevenSeed e ∣ (∏ p ∈ D, p) * T) :
    (2 ^ m + 1) * elevenSeed e ∣ earlySeedProduct b * T := by
  let D1 := D.filter fun p => p % 4 = 1
  let D3 := D.filter fun p => ¬ p % 4 = 1
  have hSplit : (∏ p ∈ D, p) * T = (∏ p ∈ D3, p) * ((∏ p ∈ D1, p) * T) := by
    rw [← Finset.prod_filter_mul_prod_filter_not D (fun p => p % 4 = 1) (fun p => p)]
    change (∏ p ∈ D1, p) * (∏ p ∈ D3, p) * T = _
    ac_rfl
  have hCoprime : ((2 ^ m + 1) * elevenSeed e).Coprime (∏ p ∈ D3, p) := by
    apply Nat.Coprime.prod_right
    intro p hp
    obtain ⟨hpD, hpOne⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpPrime, hpTwo⟩ := hD p hpD
    exact coprime_seeds_of_not_one_mod_four hpPrime hpTwo hpOne hmEven heEven
  have hReduced := hCoprime.dvd_of_dvd_mul_left (hSplit ▸ hDvd)
  have hCatalog : (∏ p ∈ D1, p) ∣ earlySeedProduct b :=
    Finset.prod_dvd_prod_of_subset _ _ id fun p hp =>
      hAllowed p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2
  exact hReduced.trans (mul_dvd_mul hCatalog (dvd_refl T))

private theorem last_dvd_seed_of_remainder {S Q A Z : ℕ} (hS : 0 < S) (hA : 0 < A)
    (hZ : Z.Prime) (hDvd : S ∣ Q * (A * Z)) (hLarge : A < S / Nat.gcd S Q) : Z ∣ S := by
  by_contra hNo
  have hCoprime : S.Coprime Z := (hZ.coprime_iff_not_dvd.mpr hNo).symm
  have hSplit : S ∣ (Q * A) * Z := by simpa only [mul_assoc] using hDvd
  have hReduced := div_gcd_dvd_of_dvd_mul hS (hCoprime.dvd_of_dvd_mul_right hSplit)
  exact (not_le_of_gt hLarge) (Nat.le_of_dvd hA hReduced)

/-- The two seed remainders cannot both require the last simple prime. -/
theorem no_twelve_tail_of_seed_residuals {b m e x z Z : ℕ} {P D : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hb : b ∈ partners)
    (hD : D ⊆ P) (hTail : P \ D = {x, z, Z}) (hxz : x < z) (hzZ : z < Z)
    (hxBound : x < 52 * 10 ^ 28) (hzBound : z < 5 * 10 ^ 59)
    (hmLo : 394 ≤ m) (hmHi : m ≤ 1380) (hm4 : m % 4 = 2)
    (heLo : 78 ≤ e) (heHi : e ≤ 1000) (he4 : e % 4 = 2)
    (hDvd : (2 ^ m + 1) * ((1 + 11 ^ e) / 2) ∣ ∏ p ∈ P, p)
    (hAllowed : ∀ p ∈ D, p % 4 = 1 → p ∈ earlySeedCandidates b)
    (hNoX : (e = 82 ∨ e = 86) → ¬ x ∣ elevenSeed e) : False := by
  let B := (2 : ℕ) ^ m + 1
  let F := elevenSeed e
  let Q := earlySeedProduct b
  have hJoint : B * F ∣ ∏ p ∈ P, p := by
    change (2 ^ m + 1) * ((11 ^ e + 1) / 2) ∣ ∏ p ∈ P, p
    rwa [Nat.add_comm (11 ^ e) 1]
  have hSquare := Nat.squarefree_iff_prime_squarefree.mp (simple_product_squarefree fun p hp => (hP p hp).1)
  have he78 : e ≠ 78 := by
    intro heq
    have hThirteen : (13 : ℕ) ^ 2 ∣ F := by simpa only [F, heq] using thirteen_squared_dvd_eleven_seed_78
    exact hSquare 13 (by decide) (by
      rw [← pow_two]
      exact hThirteen.trans ((dvd_mul_left F B).trans hJoint))
  have hMemTail {p : ℕ} (hp : p ∈ ({x, z, Z} : Finset ℕ)) : p ∈ P :=
    (Finset.mem_sdiff.mp (hTail.symm ▸ hp)).1
  have hxPrime := (hP x (hMemTail (by simp))).1
  have hzPrime := (hP z (hMemTail (by simp))).1
  have hZPrime := (hP Z (hMemTail (by simp))).1
  have hxOut : x ∉ ({z, Z} : Finset ℕ) := by simp [hxz.ne, (hxz.trans hzZ).ne]
  have hzOut : z ∉ ({Z} : Finset ℕ) := by simpa using hzZ.ne
  have hProd : (∏ p ∈ P, p) = (∏ p ∈ D, p) * (x * z * Z) := by
    rw [← Finset.prod_sdiff hD, hTail, Finset.prod_insert hxOut, Finset.prod_insert hzOut,
      Finset.prod_singleton]
    ac_rfl
  have hCatalog : B * F ∣ Q * (x * z * Z) :=
    seed_product_dvd_catalog_tail (fun p hp => hP p (hD hp)) (by omega) (by omega) hAllowed (hProd ▸ hJoint)
  have hXzPos := Nat.mul_pos hxPrime.pos hzPrime.pos
  have hXzLe := Nat.mul_le_mul hxBound.le hzBound.le
  have hZBinary : Z ∣ B := last_dvd_seed_of_remainder (Nat.succ_pos _) hXzPos hZPrime
    ((dvd_mul_right B F).trans hCatalog) (hXzLe.trans_lt (binary_seed_remainder_gt_product hb hmLo hmHi hm4))
  have hZEleven : Z ∣ F := by
    have hElevenDvd := (dvd_mul_left F B).trans hCatalog
    by_cases hSmall : e = 82 ∨ e = 86
    · have hCoprime : F.Coprime x := (hxPrime.coprime_iff_not_dvd.mpr (hNoX hSmall)).symm
      have hSplit : F ∣ x * (Q * (z * Z)) := by
        rw [show x * (Q * (z * Z)) = Q * (x * z * Z) by ac_rfl]
        exact hElevenDvd
      exact last_dvd_seed_of_remainder (eleven_seed_pos e) hzPrime.pos hZPrime
        (hCoprime.dvd_of_dvd_mul_left hSplit)
        (hzBound.le.trans_lt (eleven_seed_remainder_gt hb heLo heHi he4))
    · have he82 : e ≠ 82 := fun h => hSmall (Or.inl h)
      have he86 : e ≠ 86 := fun h => hSmall (Or.inr h)
      exact last_dvd_seed_of_remainder (eleven_seed_pos e) hXzPos hZPrime hElevenDvd
        (hXzLe.trans_lt (eleven_seed_remainder_gt_product hb heLo heHi he4 he78 he82 he86))
  exact hSquare Z hZPrime ((mul_dvd_mul hZBinary hZEleven).trans hJoint)

end OMA.Erdos1052Z11TwelveSeedCancellation
