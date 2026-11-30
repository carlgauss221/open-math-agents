import Erdos1052Z11FourLargeValuationBounds
import Erdos1052Z11FourLargeBinaryHalfIndex
import Erdos1052Z11LowSophieBinaryCofactorResidues
import Erdos1052Z11SophieBinaryCofactorResidues
import Erdos1052Z11FourLargeJointSeedCofactors
import Erdos1052Z11FourLargeJointValuationBound
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FourLargeHighElevenExclusion

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11FarBinaryHalfIndexExtraSieve (furtherBinarySurvivors)
open OMA.Erdos1052Z11LowSophieBinaryCofactorResidues (sophie_factors_add_not_dvd_eleven_grid_low)
open OMA.Erdos1052Z11SophieBinaryCofactorResidues (sophie_factors_add_not_dvd_eleven_grid)
open OMA.Erdos1052Z11FourLargeBinaryHalfIndex (core45_four_large_binary_half_index_cases)
open OMA.Erdos1052Z11FourLargeElevenSupplier (core45_eleven_supplier_of_four_large)
open OMA.Erdos1052Z11FourLargeJointSeedCofactors (core45_joint_seed_weights_of_four_large)
open OMA.Erdos1052Z11FourLargeJointValuationBound
  (core45_four_large_joint_valuation_bound large_exterior_filter_eq_sdiff)
open OMA.Erdos1052Z11HigherBinaryHalfIndices (core45_binary_5006_and_half_prime_or_ge_12530018)
open private four_large_count_min small_product_of_four_large from Erdos1052Z11FourLargeValuationBounds

set_option exponentiation.threshold 9000
set_option maxRecDepth 12000

private theorem sophie_cofactor_grid_for_four_large {s j c : ℕ} (hsOdd : Odd s)
    (hs : s ∈ furtherBinarySurvivors ∨ 4425 ≤ s ∧ s < 4850)
    (hjLo : 1 ≤ j) (hjHi : j ≤ 100) (hcPos : 0 < c) (hcTotal : c ≤ 5 * 10 ^ 630)
    (hcBound : c ≤ 5 * 11 ^ (8 * (j - 1))) :
    (¬ 11 ^ (8 * j) ∣ (2 ^ s + 1 - 2 ^ ((s + 1) / 2)) + c) ∧
    (¬ 11 ^ (8 * j) ∣ (2 ^ s + 1 + 2 ^ ((s + 1) / 2)) + c) := by
  rcases hs with hsLow | ⟨hs4425, hs4850⟩
  · by_cases hj77 : j ≤ 77
    · exact sophie_factors_add_not_dvd_eleven_grid_low hsLow hjLo hj77 hcPos hcBound
    have hc77 : c ≤ 5 * 11 ^ (8 * (77 - 1)) :=
      hcTotal.trans (by decide +kernel)
    obtain ⟨hMinus, hPlus⟩ := sophie_factors_add_not_dvd_eleven_grid_low hsLow
      (by decide : 1 ≤ 77) (by decide) hcPos hc77
    have hDiv : (11 : ℕ) ^ (8 * 77) ∣ 11 ^ (8 * j) :=
      Nat.pow_dvd_pow 11 (by omega)
    exact ⟨fun h => hMinus (hDiv.trans h), fun h => hPlus (hDiv.trans h)⟩
  · exact sophie_factors_add_not_dvd_eleven_grid hs4425 (by omega) hsOdd hjLo hjHi hcPos hcBound

private theorem contradiction_of_joint_size {m e r y : ℕ} (hm : 5006 ≤ m) (he : 838 ≤ e)
    (hry : r < y) (hy : y ∣ 1 + 11 ^ e)
    (hSize : (2 : ℕ) ^ (m - 382) * 11 ^ (e - 720) ≤ (r + 1) * 10 ^ 635) : False := by
  have hyBound := Nat.le_of_dvd (by positivity : 0 < 1 + (11 : ℕ) ^ e) hy
  have hUpper : r + 1 ≤ 2 * (11 : ℕ) ^ e := by
    have hPos : 0 < (11 : ℕ) ^ e := by positivity
    omega
  have hProduct : (2 : ℕ) ^ (m - 382) * 11 ^ (e - 720) ≤
      (2 * 11 ^ 720 * 10 ^ 635) * 11 ^ (e - 720) := calc
    _ ≤ (r + 1) * 10 ^ 635 := hSize
    _ ≤ (2 * 11 ^ e) * 10 ^ 635 := Nat.mul_le_mul_right _ hUpper
    _ = _ := by
      have hPow : (11 : ℕ) ^ e = 11 ^ 720 * 11 ^ (e - 720) := by
        rw [← pow_add, show 720 + (e - 720) = e by omega]
      rw [hPow]
      ac_rfl
  have hBound := (Nat.mul_le_mul_right_iff (by positivity : 0 < (11 : ℕ) ^ (e - 720))).mp hProduct
  have hLarge : (2 : ℕ) ^ 4624 ≤ 2 ^ (m - 382) :=
    Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
  exact (by decide +kernel : 2 * 11 ^ 720 * 10 ^ 635 < (2 : ℕ) ^ 4624).not_ge
    (hLarge.trans hBound)

/-- At a high exponent of eleven, either 45-prime core needs at least five
exterior primes above `10^45` in the eighteen-exterior window. -/
theorem core45_five_large_high_eleven {n b : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (heLarge : 838 ≤ n.factorization 11) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 18 → 5 ≤ (T.filter fun p => 10 ^ 45 < p).card := by
  dsimp only
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ coreWith2179742219647188991 b
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let G := T.filter (fun p => 10 ^ 45 < p)
  change T.card ≤ 18 → 5 ≤ G.card
  intro hCount
  by_contra! hFew
  have hGCount : G.card ≤ 4 := by omega
  have hLarge := four_large_count_min h hS hm4 he4 hb hCore hCount
  have hProduct : (∏ p ∈ S, p) ≤ 10 ^ 630 := small_product_of_four_large hCount hLarge
  obtain ⟨r, _, u, _, v, _, y, _, hG, _, _, hrNoBinary, hrNoEleven, _, _, hyEleven,
    _, _, _, hSCount, _, _, hry, _⟩ :=
    core45_eleven_supplier_of_four_large h hS hm4 he4 hb hCore heLarge hCount hGCount
  change G = {r, u, v, y} at hG
  have hrG : r ∈ G := by rw [hG]; simp
  have hSG : S = T \ G := by
    ext p
    simp only [S, G, Finset.mem_filter, Finset.mem_sdiff]
    constructor
    · rintro ⟨hp, hSmall⟩
      exact ⟨hp, fun hBig => hBig.2.not_ge hSmall⟩
    · rintro ⟨hp, hNot⟩
      exact ⟨hp, le_of_not_gt fun hBig => hNot ⟨hp, hBig⟩⟩
  have hSCard : S.card ≤ 14 := by
    rw [hSG]
    exact hSCount
  have hGDef : G = T \ S := large_exterior_filter_eq_sdiff T
  obtain ⟨hsOdd, hsCases⟩ := core45_four_large_binary_half_index_cases
    h hS hm4 he4 hb hCore heLarge hCount hGCount
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hG11, hG2⟩ :=
    core45_joint_seed_weights_of_four_large h hS hm4 he4 hb hCore heLarge
      (fun _ _ => sophie_cofactor_grid_for_four_large hsOdd hsCases)
      (hGDef ▸ hGCount) hProduct (hGDef ▸ hrG) hrNoBinary hrNoEleven
  have hSum2 : (∑ p ∈ G, padicValNat 2 (p + 1)) = padicValNat 2 (r + 1) + 3 := by
    rw [hGDef]
    exact hG2
  have hSum11 : (∑ p ∈ G, padicValNat 11 (p + 1)) ≤ padicValNat 11 (r + 1) + 638 := by
    rw [hGDef]
    exact hG11
  have hJoint := core45_four_large_joint_valuation_bound h hS hm4 he4 hb hCore
    heLarge hrG hSCard hProduct hSum2 hSum11
  have hm := (core45_binary_5006_and_half_prime_or_ge_12530018 h hS hm4 he4 hb hCore).1
  exact contradiction_of_joint_size hm heLarge hry hyEleven hJoint

#print axioms core45_five_large_high_eleven

end OMA.Erdos1052Z11FourLargeHighElevenExclusion
