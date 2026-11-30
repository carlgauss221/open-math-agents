import Erdos1052Z11NearExactTenSeedLarge
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearExactTwelveSeedLarge

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11TwelveSeedResiduals (elevenSeed)
open OMA.Erdos1052Z11TwoSeedResidues (prefix_gcd_dvd_of_cover)
open private seed_divisor_mod_four lt_div_gcd_of_cap from Erdos1052Z11NearExactTenSeedLarge

set_option maxRecDepth 20000
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 2048

private def nearCoreModOne (b c : ℕ) : Finset ℕ :=
  (insert c (coreWith2179742219647188991 b)).filter (fun p => p % 4 = 1)

private def gcdCap (b c : ℕ) : ℕ :=
  (∏ p ∈ nearCoreModOne b c, p) *
    ((481 * 10 ^ 26) ^ 6 * (851 * 10 ^ 27) * (201 * 10 ^ 29))

private theorem prod_insert_le {x : ℕ} {S : Finset ℕ} (hx : 0 < x) :
    (∏ p ∈ insert x S, p) ≤ x * ∏ p ∈ S, p := by
  by_cases h : x ∈ S
  · rw [Finset.insert_eq_of_mem h]
    exact Nat.le_mul_of_pos_left _ hx
  · rw [Finset.prod_insert h]

private theorem prod_union_le_of_pos {C U : Finset ℕ} (hC : ∀ p ∈ C, 1 ≤ p) :
    (∏ p ∈ C ∪ U, p) ≤ (∏ p ∈ C, p) * ∏ p ∈ U, p := by
  rw [← Finset.prod_sdiff (f := fun p : ℕ => p) (Finset.subset_union_right : U ⊆ C ∪ U)]
  have hSub : (C ∪ U) \ U ⊆ C := by
    intro p hp
    obtain ⟨hMem, hOut⟩ := Finset.mem_sdiff.mp hp
    exact (Finset.mem_union.mp hMem).resolve_right hOut
  exact Nat.mul_le_mul_right _ (Finset.prod_le_prod_of_subset_of_one_le' hSub (fun p hp _ => hC p hp))

private theorem prefix_gcd_le {seed b c v w : ℕ} {U : Finset ℕ}
    (hDPrime : ∀ p ∈ insert w (insert v (insert c (coreWith2179742219647188991 b) ∪ U)),
      p.Prime ∧ p ≠ 2)
    (hCard : U.card ≤ 6) (hU : ∀ p ∈ U, p < 481 * 10 ^ 26)
    (hv : v < 851 * 10 ^ 27) (hw : w < 201 * 10 ^ 29)
    (hOnly : ∀ p ∈ insert w (insert v (insert c (coreWith2179742219647188991 b) ∪ U)),
      p ∣ seed → p % 4 = 1) :
    Nat.gcd seed (∏ p ∈ insert w (insert v (insert c (coreWith2179742219647188991 b) ∪ U)), p) ≤ gcdCap b c := by
  let C := insert c (coreWith2179742219647188991 b)
  let D := insert w (insert v (C ∪ U))
  let S := nearCoreModOne b c
  let T := insert w (insert v (S ∪ U))
  have hSub : T ⊆ D := by
    intro p hp
    simp only [T, D, S, C, nearCoreModOne, Finset.mem_insert, Finset.mem_union, Finset.mem_filter] at hp ⊢
    tauto
  have hCover (p : ℕ) (hp : p ∈ D) (hDiv : p ∣ seed) : p ∈ T := by
    have hMod := hOnly p hp hDiv
    simp only [T, D, S, C, nearCoreModOne, Finset.mem_insert, Finset.mem_union, Finset.mem_filter] at hp ⊢
    tauto
  have hGcdDvd := prefix_gcd_dvd_of_cover (fun p hp => (hDPrime p hp).1) hCover
  have hTPos : 0 < ∏ p ∈ T, p := Finset.prod_pos fun p hp => (hDPrime p (hSub hp)).1.pos
  have hVPos := (hDPrime v (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))).1.pos
  have hWPos := (hDPrime w (Finset.mem_insert_self _ _)).1.pos
  have hSPos (p : ℕ) (hp : p ∈ S) : 1 ≤ p := by
    have hpT : p ∈ T := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left U hp))
    exact (hDPrime p (hSub hpT)).1.pos
  have hUProd : (∏ p ∈ U, p) ≤ (481 * 10 ^ 26) ^ 6 := by
    calc
      _ ≤ ∏ _p ∈ U, 481 * 10 ^ 26 := Finset.prod_le_prod' fun p hp => (hU p hp).le
      _ = (481 * 10 ^ 26) ^ U.card := by simp
      _ ≤ _ := Nat.pow_le_pow_right (by decide) hCard
  calc
    _ ≤ ∏ p ∈ T, p := Nat.le_of_dvd hTPos hGcdDvd
    _ ≤ w * ∏ p ∈ insert v (S ∪ U), p := prod_insert_le hWPos
    _ ≤ w * (v * ∏ p ∈ S ∪ U, p) := Nat.mul_le_mul_left w (prod_insert_le hVPos)
    _ ≤ w * (v * ((∏ p ∈ S, p) * ∏ p ∈ U, p)) :=
      Nat.mul_le_mul_left w (Nat.mul_le_mul_left v (prod_union_le_of_pos hSPos))
    _ ≤ (201 * 10 ^ 29) * ((851 * 10 ^ 27) * ((∏ p ∈ S, p) * (481 * 10 ^ 26) ^ 6)) :=
      Nat.mul_le_mul hw.le (Nat.mul_le_mul hv.le (Nat.mul_le_mul_left _ hUProd))
    _ = gcdCap b c := by unfold gcdCap; change _ = (∏ p ∈ S, p) * _; ac_rfl

private theorem gcd_cap_checks : ∀ b ∈ partners, ∀ c ∈ closePrimes,
    (10 ^ 123 + 1) * gcdCap b c ≤ 2 ^ 1318 + 1 ∧
      (10 ^ 78 + 1) * gcdCap b c ≤ elevenSeed 338 := by
  decide +kernel

/-- At a large binary exponent the residue after the eight-prime prefix exceeds the cube bound. -/
theorem binary_seed_residue_gt_of_large_m {m b c v w : ℕ} {U : Finset ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hDPrime : ∀ p ∈ insert w (insert v (insert c (coreWith2179742219647188991 b) ∪ U)),
      p.Prime ∧ p ≠ 2)
    (hCard : U.card ≤ 6) (hU : ∀ p ∈ U, p < 481 * 10 ^ 26)
    (hv : v < 851 * 10 ^ 27) (hw : w < 201 * 10 ^ 29)
    (hm4 : m % 4 = 2) (hmLarge : 1318 ≤ m) :
    10 ^ 123 < (2 ^ m + 1) / Nat.gcd (2 ^ m + 1)
      (∏ p ∈ insert w (insert v (insert c (coreWith2179742219647188991 b) ∪ U)), p) := by
  have hG := prefix_gcd_le (seed := 2 ^ m + 1) hDPrime hCard hU hv hw (fun p hp hd =>
    seed_divisor_mod_four (m := m) (e := 0) (hDPrime p hp).1 (hDPrime p hp).2
      (by omega) (by decide) (.inl hd))
  have hMono : (2 ^ 1318 + 1 : ℕ) ≤ 2 ^ m + 1 :=
    Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) hmLarge) 1
  exact lt_div_gcd_of_cap (by positivity) hG ((gcd_cap_checks b hb c hc).1.trans hMono)

/-- At a large eleven exponent the residue after the eight-prime prefix exceeds the square bound. -/
theorem eleven_seed_residue_gt_of_large_e {e b c v w : ℕ} {U : Finset ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hDPrime : ∀ p ∈ insert w (insert v (insert c (coreWith2179742219647188991 b) ∪ U)),
      p.Prime ∧ p ≠ 2)
    (hCard : U.card ≤ 6) (hU : ∀ p ∈ U, p < 481 * 10 ^ 26)
    (hv : v < 851 * 10 ^ 27) (hw : w < 201 * 10 ^ 29)
    (he4 : e % 4 = 2) (heLarge : 338 ≤ e) :
    10 ^ 78 < elevenSeed e / Nat.gcd (elevenSeed e)
      (∏ p ∈ insert w (insert v (insert c (coreWith2179742219647188991 b) ∪ U)), p) := by
  have hG := prefix_gcd_le (seed := elevenSeed e) hDPrime hCard hU hv hw (fun p hp hd =>
    seed_divisor_mod_four (m := 0) (e := e) (hDPrime p hp).1 (hDPrime p hp).2
      (by decide) (by omega) (.inr hd))
  have hMono : elevenSeed 338 ≤ elevenSeed e := by
    unfold elevenSeed
    exact Nat.div_le_div_right (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) heLarge) 1)
  have hPositive := (by decide +kernel : 0 < elevenSeed 338).trans_le hMono
  exact lt_div_gcd_of_cap hPositive hG ((gcd_cap_checks b hb c hc).2.trans hMono)

end OMA.Erdos1052Z11NearExactTwelveSeedLarge
