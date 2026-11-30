import Erdos1052Z11LargeNonseedAtSixteen
import Erdos1052Z11LargeQuotientFactors
import Erdos1052Z11NearExactTwelveBinarySplit
import Erdos1052Z11ExteriorSeedFactors
import Erdos1052Z11Core45ElevenExponentCases
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SeedRepresentativesAtEighteen

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11LargeNonseedAtSixteen (nonseed_after_prefix_of_budget)
open OMA.Erdos1052Z11LargeQuotientFactors (two_large_quotient_prime_factors)
open OMA.Erdos1052Z11NearExactTwelveBinarySplit (binary_quotient_two_factor_bounds)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052Z11Core45ElevenExponentCases (fourteen_exterior_and_eleven_cases)
open OMA.Erdos1052Z11HigherBinaryHalfIndices
  (core45_binary_5006_and_half_prime_or_ge_12530018)
open OMA.Erdos1052OddIndexPowerDivisibility (pow_add_one_dvd_of_odd_index)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private exists_large_factor_of_dvd_prime_product from Erdos1052Z11LargeQuotientFactors
open private lower_of_two_pow_dvd two_pow_dvd_of_binary_weight
  from Erdos1052Z11LargeNonseedAtFourteen

set_option maxRecDepth 14000
set_option maxHeartbeats 5500000
set_option exponentiation.threshold 3000

/-- The exterior has distinct representatives of the two binary factors, the
eleven seed, and a large prime dividing neither seed. -/
theorem core45_seed_representatives_at_eighteen {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let m := padicValNat 2 n
    let e := n.factorization 11
    T.card ≤ 18 →
      ∃ r ∈ T, ∃ u ∈ T, ∃ v ∈ T, ∃ y ∈ T,
        ([r, u, v, y] : List ℕ).Nodup ∧
        10 ^ 77 < r ∧ (¬ r ∣ 2 ^ m + 1) ∧ (¬ r ∣ 1 + 11 ^ e) ∧
        u ∣ 2 ^ m + 1 ∧ v ∣ 2 ^ m + 1 ∧ y ∣ 1 + 11 ^ e ∧
        10 ^ 47 < u ∧ 10 ^ 47 < v ∧ (838 ≤ e → 10 ^ 47 < y) := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ coreWith2179742219647188991 b
  let m := padicValNat 2 n
  let e := n.factorization 11
  let X := (2 ^ m + 1) / 5
  let Y := (1 + 11 ^ e) / 122
  change T.card ≤ 18 → _
  intro hCount
  obtain ⟨hP, E, hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  have hPrime (p : ℕ) (hp : p ∈ T) : p.Prime := (hP p (Finset.mem_sdiff.mp hp).1).1
  have hmLo : 5006 ≤ m :=
    (core45_binary_5006_and_half_prime_or_ge_12530018 h hS hm4 he4 hb hCore).1
  have heLo : 382 ≤ e := by
    have hCases := (fourteen_exterior_and_eleven_cases h hS hm4 he4 hb hCore).2.2
    change e = 382 ∨ e = 386 ∨ 838 ≤ e at hCases
    omega
  obtain ⟨r, hr, hrWeight, hrNoBinary, hrNoEleven, _⟩ :=
    nonseed_after_prefix_of_budget (U := ∅) (A := 0) (k := 18) (L := 257)
      hP E hm4 he4 hb hCoreP (Finset.empty_subset _)
      (by simpa only [Finset.sdiff_empty] using hCount) (by simp)
      ((by decide : 379 + 0 + 18 * 257 < 5006).trans_le hmLo) (by decide)
  have hrT : r ∈ T := (Finset.mem_sdiff.mp hr).1
  have hrBig : 10 ^ 77 < r := lower_of_two_pow_dvd (by decide +kernel)
    (two_pow_dvd_of_binary_weight hrWeight)
  let S := T.erase r
  have hSCount : S.card ≤ 17 := by
    have hErase : S.card + 1 = T.card := Finset.card_erase_add_one hrT
    omega
  have hSPrime (p : ℕ) (hp : p ∈ S) : p.Prime := hPrime p (Finset.mem_of_mem_erase hp)
  have hXRaw : X ∣ 2 ^ m + 1 := Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4)
  have h122 : 122 ∣ 1 + 11 ^ e := by
    rw [Nat.add_comm 1]
    exact (by decide : 122 ∣ (11 : ℕ) ^ (2 * 1) + 1).trans
      (pow_add_one_dvd_of_odd_index he4 (by decide : Odd 1) (one_dvd _))
  have hYRaw : Y ∣ 1 + 11 ^ e := Nat.div_dvd_of_dvd h122
  obtain ⟨hQuotients, hCoprimeXY⟩ := core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore
  have hrNoXY : ¬ r ∣ X * Y := fun hd =>
    ((hPrime r hrT).dvd_mul.mp hd).elim
      (fun hrX => hrNoBinary (hrX.trans hXRaw))
      (fun hrY => hrNoEleven (hrY.trans hYRaw))
  have hQuotientsS : X * Y ∣ ∏ p ∈ S, p := by
    apply ((hPrime r hrT).coprime_iff_not_dvd.mpr hrNoXY).symm.dvd_of_dvd_mul_left
    change X * Y ∣ r * ∏ p ∈ T.erase r, p
    rw [Finset.mul_prod_erase T (fun p : ℕ => p) hrT]
    exact hQuotients
  let limit : ℕ := if 838 ≤ e then 10 ^ 47 else 1
  have hLimitPos : 0 < limit := by
    dsimp only [limit]
    split <;> decide
  have hYLower (k : ℕ) (hk : (k + 1) * 122 ≤ 11 ^ e) : k < Y :=
    Nat.lt_of_succ_le ((Nat.le_div_iff_mul_le (by decide : 0 < (122 : ℕ))).mpr
      (hk.trans (by omega)))
  have hYBound : limit ^ 17 < Y := by
    by_cases heHigh : 838 ≤ e
    · simp only [limit, if_pos heHigh]
      apply hYLower
      exact (by decide +kernel : (((10 : ℕ) ^ 47) ^ 17 + 1) * 122 ≤ 11 ^ 838).trans
        (Nat.pow_le_pow_right (by decide) heHigh)
    · simp only [limit, if_neg heHigh, one_pow]
      apply hYLower
      exact (by decide : (1 + 1) * 122 ≤ (11 : ℕ) ^ 382).trans
        (Nat.pow_le_pow_right (by decide) heLo)
  obtain ⟨y, hyS, hyY, hyLimit⟩ :=
    exists_large_factor_of_dvd_prime_product hSPrime hSCount hLimitPos
      ((dvd_mul_left Y X).trans hQuotientsS) hYBound
  have hyT := Finset.mem_of_mem_erase hyS
  have hyBig (heHigh : 838 ≤ e) : 10 ^ 47 < y := by
    simpa only [limit, if_pos heHigh] using hyLimit
  let V := S.erase y
  have hVCount : V.card ≤ 16 := by
    have hErase : V.card + 1 = S.card := Finset.card_erase_add_one hyS
    omega
  have hVPrime (p : ℕ) (hp : p ∈ V) : p.Prime := hSPrime p (Finset.mem_of_mem_erase hp)
  have hXV : X ∣ ∏ p ∈ V, p := by
    apply (hCoprimeXY.coprime_dvd_right hyY).dvd_of_dvd_mul_left
    change X ∣ y * ∏ p ∈ S.erase y, p
    rw [Finset.mul_prod_erase S (fun p : ℕ => p) hyS]
    exact (dvd_mul_right X Y).trans hQuotientsS
  obtain ⟨A, B, hSplit, hALower, hBLower, _, _⟩ :=
    binary_quotient_two_factor_bounds hm4 (show 6 ≤ m by omega)
  change X = A * B at hSplit
  have hAB : A * B ∣ ∏ p ∈ V, p := hSplit ▸ hXV
  have hPow : (2 : ℕ) ^ 2502 ≤ 2 ^ (2 * (m / 4)) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hComparison : 5 * (((10 : ℕ) ^ 47) ^ 16) < 2 ^ (2 * (m / 4)) :=
    (by decide +kernel : 5 * (((10 : ℕ) ^ 47) ^ 16) < 2 ^ 2502).trans_le hPow
  have hALarge : ((10 : ℕ) ^ 47) ^ 16 < A :=
    Nat.lt_of_mul_lt_mul_left (hComparison.trans_le hALower)
  have hBLarge : ((10 : ℕ) ^ 47) ^ 15 < B := calc
    _ ≤ ((10 : ℕ) ^ 47) ^ 16 := Nat.pow_le_pow_right (by decide) (by decide)
    _ < B := Nat.lt_of_mul_lt_mul_left (hComparison.trans_le hBLower)
  obtain ⟨u, huV, v, hvV, huv, huA, hvB, huBig, hvBig⟩ :=
    two_large_quotient_prime_factors (K := 15) hVPrime hVCount (by decide) (by decide)
      hAB hALarge hBLarge
  have huS : u ∈ S := Finset.mem_of_mem_erase huV
  have hvS : v ∈ S := Finset.mem_of_mem_erase hvV
  have hNeRU : r ≠ u := (Finset.ne_of_mem_erase huS).symm
  have hNeRV : r ≠ v := (Finset.ne_of_mem_erase hvS).symm
  have hNeRY : r ≠ y := (Finset.ne_of_mem_erase hyS).symm
  have hNeUY : u ≠ y := Finset.ne_of_mem_erase huV
  have hNeVY : v ≠ y := Finset.ne_of_mem_erase hvV
  have hDistinct : ([r, u, v, y] : List ℕ).Nodup := by
    simp [hNeRU, hNeRV, hNeRY, huv, hNeUY, hNeVY]
  have huX : u ∣ X := hSplit.symm ▸ huA.trans (dvd_mul_right A B)
  have hvX : v ∣ X := hSplit.symm ▸ hvB.trans (dvd_mul_left B A)
  exact ⟨r, hrT, u, Finset.mem_of_mem_erase huS, v, Finset.mem_of_mem_erase hvS,
    y, hyT, hDistinct, hrBig, hrNoBinary, hrNoEleven, huX.trans hXRaw, hvX.trans hXRaw,
    hyY.trans hYRaw, huBig, hvBig, hyBig⟩

end OMA.Erdos1052Z11SeedRepresentativesAtEighteen
