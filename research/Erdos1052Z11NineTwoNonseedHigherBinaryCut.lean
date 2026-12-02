import Erdos1052Z11NineTwoNonseedValuationOrders
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineTwoNonseedHigherBinaryCut

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991 closePrimes)
open OMA.Erdos1052Z11Core45SixLargeTwoNonseedPrefixBounds (core45_exterior_binary_weight_split)
open OMA.Erdos1052Z11NineTwoNonseedDirectCofactors (core45_nine_two_nonseed_direct_cofactors)
open OMA.Erdos1052Z11NineTwoNonseedElevenPowerBound (two_direct_nonseeds_eleven_power_lt)
open OMA.Erdos1052Z11NineTwoNonseedElevenCapConstants
open private raw_eleven_product from Erdos1052Z11NineTwoNonseedElevenCaps

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 13000000
set_option exponentiation.threshold 50000

private theorem binary_cut_of_power_bound {m e C L lower : ℕ}
    (hm : m % 4 = 2) (hLower : lower % 4 = 2) (he : 13094 ≤ e)
    (hCut : (244 * C) ^ 2 * 2 ^ (2 * (lower - 4 - 386)) * 11 ^ (2 * L) ≤ (11 : ℕ) ^ 13094)
    (hPower : (11 : ℕ) ^ e < (244 * C) ^ 2 * 2 ^ (2 * (m - 386)) * 11 ^ (2 * L)) :
    lower ≤ m := by
  by_contra! hmLo
  have hmUpper : m ≤ lower - 4 := by omega
  have hTwo : (2 : ℕ) ^ (2 * (m - 386)) ≤ 2 ^ (2 * (lower - 4 - 386)) :=
    Nat.pow_le_pow_right Nat.zero_lt_two (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right hmUpper _))
  have hProd := Nat.mul_le_mul_right (11 ^ (2 * L)) (Nat.mul_le_mul_left ((244 * C) ^ 2) hTwo)
  have hEleven : (11 : ℕ) ^ 13094 ≤ 11 ^ e :=
    Nat.pow_le_pow_right (by decide : 0 < (11 : ℕ)) he
  exact hPower.not_ge (hProd.trans (hCut.trans hEleven))

private theorem common_constant :
    (244 * 10 ^ 508) ^ 2 * 2 ^ (2 * (19646 - 4 - 386)) * 11 ^ (2 * 490) ≤ (11 : ℕ) ^ 13094 := by
  decide +kernel

private theorem far_constant :
    (244 * 10 ^ 487) ^ 2 * 2 ^ (2 * (19790 - 4 - 386)) * 11 ^ (2 * 469) ≤ (11 : ℕ) ^ 13094 := by
  decide +kernel

/-- A lower bound on the eleven exponent gives the corresponding binary
cut when both nonseeds receive their source from the sole eleven factor. -/
theorem core45_nine_two_nonseeds_higher_binary_cut {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let Y := (1 + 11 ^ e) / 122
    let E := G.filter (fun p => p ∣ Y)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 20 → G.card = 9 → E.card = 1 → N.card = 2 → 13094 ≤ e →
      19646 ≤ m ∧ ((∀ c ∈ closePrimes, ¬ c ∣ n) → 19790 ≤ m) := by
  intro P T G m e Y E N hCount hNine hOne hTwo he
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let w (p : ℕ) := padicValNat 2 (p + 1)
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  obtain ⟨r, s, hrs, hPair⟩ := Finset.card_eq_two.mp hTwo
  have hNPos (p : ℕ) (hp : p ∈ N) : 0 < p := by
    have hpT : p ∈ T := Finset.mem_of_mem_filter _ (Finset.mem_of_mem_filter _ hp : p ∈ G)
    exact (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase
      (Finset.mem_of_mem_filter _ (Finset.mem_sdiff.mp hpT).1))).pos
  have hr := hNPos r (hPair.symm ▸ Finset.mem_insert_self _ _)
  have hs := hNPos s (hPair.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hBalance := core45_exterior_binary_weight_split h hS hm4 he4 hb hCore
  change m = (∑ p ∈ S, w p) + (G.card - N.card) + (∑ p ∈ N, w p) + 379 at hBalance
  have hrNotS : r ∉ ({s} : Finset ℕ) := fun hMem => hrs (Finset.mem_singleton.mp hMem)
  rw [hNine, hTwo, hPair, Finset.sum_insert hrNotS, Finset.sum_singleton] at hBalance
  have hWeight : w r + w s ≤ m - 386 := by omega
  obtain ⟨A, D, F, j, k, hA, hD, hF, hCap, hFarCap, hYShape, hR, hSShape⟩ :=
    core45_nine_two_nonseed_direct_cofactors h hS hm4 he4 hb hCore hCount hNine hOne hPair hrs
  have hRaw := raw_eleven_product he4 hYShape
  have hPower := two_direct_nonseeds_eleven_power_lt (C := 10 ^ 508) (L := 490) (q := m - 386)
    hr hs hA hD hF hCap near_correction_lt_eleven_pow_491 ((by decide : 491 ≤ 13094).trans he)
    hWeight hRaw hR hSShape
  refine ⟨binary_cut_of_power_bound hm4 (by decide) he common_constant hPower, ?_⟩
  intro hAbsent
  have hFarPower := two_direct_nonseeds_eleven_power_lt (C := 10 ^ 487) (L := 469) (q := m - 386)
    hr hs hA hD hF (hFarCap hAbsent) far_correction_lt_eleven_pow_470
    ((by decide : 470 ≤ 13094).trans he) hWeight hRaw hR hSShape
  exact binary_cut_of_power_bound hm4 (by decide) he far_constant hFarPower

#print axioms core45_nine_two_nonseeds_higher_binary_cut

end OMA.Erdos1052Z11NineTwoNonseedHigherBinaryCut
