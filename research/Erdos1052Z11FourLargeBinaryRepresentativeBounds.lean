import Erdos1052Z11ExteriorSeedFactors
import Erdos1052Z11NearExactTwelveBinarySplit
import Erdos1052Z11HigherBinaryHalfIndices
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FourLargeBinaryRepresentativeBounds

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11ExteriorSeedQuotients (coprime_of_mul_dvd_prime_product)
open OMA.Erdos1052Z11NearExactTwelveBinarySplit (binary_quotient_two_factor_bounds)
open OMA.Erdos1052Z11HigherBinaryHalfIndices
  (core45_binary_5006_and_half_prime_or_ge_12530018)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052OddIndexPowerDivisibility (pow_add_one_dvd_of_odd_index)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 14000
set_option maxHeartbeats 6000000

/-- With four large exteriors, each Sophie factor requires one of the two
exteriors available to the binary seed. -/
theorem core45_four_large_binary_representatives_gt {n b r u v y M L : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    G = {r, u, v, y} → ([r, u, v, y] : List ℕ).Nodup →
      (¬ r ∣ 2 ^ m + 1) → y ∣ 1 + 11 ^ e →
      (∏ p ∈ S, p) ≤ M → 5 * M * L < 2 ^ (2 * (m / 4)) → L < u ∧ L < v := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ coreWith2179742219647188991 b
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let G := T.filter (fun p => 10 ^ 45 < p)
  let m := padicValNat 2 n
  let e := n.factorization 11
  let X := (2 ^ m + 1) / 5
  let Y := (1 + 11 ^ e) / 122
  change G = {r, u, v, y} → _ → (¬ r ∣ 2 ^ m + 1) → y ∣ 1 + 11 ^ e →
    (∏ p ∈ S, p) ≤ M → 5 * M * L < 2 ^ (2 * (m / 4)) → _
  intro hG hDistinct hrNoBinary hyEleven hProduct hSize
  obtain ⟨hP, _, _⟩ := balance_of_n_with_core h hS hb hCore
  have hTPrime (p : ℕ) (hp : p ∈ T) : p.Prime :=
    (hP p (Finset.mem_sdiff.mp hp).1).1
  have hIn {p : ℕ} (hp : p ∈ ({r, u, v, y} : Finset ℕ)) : p ∈ G := hG.symm ▸ hp
  have hGPrime {p : ℕ} (hp : p ∈ G) : p.Prime := hTPrime p (Finset.mem_filter.mp hp).1
  have hrPrime := hGPrime (hIn (by simp : r ∈ ({r, u, v, y} : Finset ℕ)))
  have huPrime := hGPrime (hIn (by simp : u ∈ ({r, u, v, y} : Finset ℕ)))
  have hvPrime := hGPrime (hIn (by simp : v ∈ ({r, u, v, y} : Finset ℕ)))
  have hyG := hIn (by simp : y ∈ ({r, u, v, y} : Finset ℕ))
  have hyPrime := hGPrime hyG
  have hyBig : (10 : ℕ) ^ 45 < y := (Finset.mem_filter.mp hyG).2
  have h122 : 122 ∣ 1 + 11 ^ e := by
    rw [Nat.add_comm 1]
    exact (by decide : 122 ∣ (11 : ℕ) ^ (2 * 1) + 1).trans
      (pow_add_one_dvd_of_odd_index he4 (by decide : Odd 1) (one_dvd _))
  have hyY : y ∣ Y := by
    have hyProd : y ∣ 122 * Y := by
      change y ∣ 122 * ((1 + 11 ^ e) / 122)
      rwa [Nat.mul_div_cancel' h122]
    refine (hyPrime.dvd_mul.mp hyProd).resolve_left fun hyDiv => ?_
    exact ((by decide : (122 : ℕ) ≤ 10 ^ 45).trans_lt hyBig).not_ge
      (Nat.le_of_dvd (by decide) hyDiv)
  have hSplitProduct : (∏ p ∈ S, p) * (∏ p ∈ G, p) = ∏ p ∈ T, p := by
    simpa only [S, G, Nat.not_le] using
      (Finset.prod_filter_mul_prod_filter_not T (fun p => p ≤ 10 ^ 45) (fun p : ℕ => p))
  obtain ⟨hrOut, hTail⟩ := List.nodup_cons.mp hDistinct
  obtain ⟨huOut, hPair⟩ := List.nodup_cons.mp hTail
  have hvy : v ≠ y := by simpa using (List.nodup_cons.mp hPair).1
  have hrOutside : r ∉ ({u, v, y} : Finset ℕ) := by simpa using hrOut
  have huOutside : u ∉ ({v, y} : Finset ℕ) := by simpa using huOut
  have hGProduct : (∏ p ∈ G, p) = r * (u * (v * y)) := by
    rw [hG, Finset.prod_insert hrOutside, Finset.prod_insert huOutside, Finset.prod_pair hvy]
  have hAllProduct : (∏ p ∈ T, p) = (r * y) * ((∏ p ∈ S, p) * u * v) := by
    rw [← hSplitProduct, hGProduct]
    ac_rfl
  obtain ⟨hQuotients, hCoprimeXY⟩ := core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore
  have hXT : X ∣ ∏ p ∈ T, p := (dvd_mul_right X Y).trans hQuotients
  have hrNoX : ¬ r ∣ X := fun hd =>
    hrNoBinary (hd.trans (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4)))
  have hXR : X.Coprime r := (hrPrime.coprime_iff_not_dvd.mpr hrNoX).symm
  have hXY : X.Coprime y := hCoprimeXY.coprime_dvd_right hyY
  have hSmallProduct : X ∣ (∏ p ∈ S, p) * u * v :=
    (hXR.mul_right hXY).dvd_of_dvd_mul_left (hAllProduct ▸ hXT)
  have hmLo : 5006 ≤ m :=
    (core45_binary_5006_and_half_prime_or_ge_12530018 h hS hm4 he4 hb hCore).1
  obtain ⟨A, B, hSplit, hALower, hBLower, _, _⟩ :=
    binary_quotient_two_factor_bounds hm4 (show 6 ≤ m by omega)
  change X = A * B at hSplit
  have hABCoprime : A.Coprime B := coprime_of_mul_dvd_prime_product hTPrime (hSplit ▸ hXT)
  have hPos : 0 < ∏ p ∈ S, p :=
    Finset.prod_pos fun p hp => (hTPrime p (Finset.mem_filter.mp hp).1).pos
  have hBig {p q : ℕ} (hp : 0 < p) (hq : q.Prime)
      (hDvd : X ∣ q * ((∏ t ∈ S, t) * p)) : L < p := by
    by_contra! hL
    have hBound {D : ℕ} (hD : D ∣ X) (hNo : ¬ q ∣ D) (hLower : 2 ^ (2 * (m / 4)) ≤ 5 * D) :
        False := by
      have hDvdSmall : D ∣ (∏ t ∈ S, t) * p :=
        (hq.coprime_iff_not_dvd.mpr hNo).symm.dvd_of_dvd_mul_left (hD.trans hDvd)
      have hSmall : D ≤ M * L :=
        (Nat.le_of_dvd (Nat.mul_pos hPos hp) hDvdSmall).trans (Nat.mul_le_mul hProduct hL)
      apply hSize.not_ge
      rw [Nat.mul_assoc]
      exact hLower.trans (Nat.mul_le_mul_left 5 hSmall)
    by_cases hqA : q ∣ A
    · have hqNoB : ¬ q ∣ B :=
        hq.coprime_iff_not_dvd.mp (hABCoprime.coprime_dvd_left hqA)
      exact hBound (hSplit.symm ▸ dvd_mul_left B A) hqNoB hBLower
    · exact hBound (hSplit.symm ▸ dvd_mul_right A B) hqA hALower
  refine ⟨hBig huPrime.pos hvPrime ?_, hBig hvPrime.pos huPrime ?_⟩
  · simpa only [Nat.mul_comm v ((∏ p ∈ S, p) * u)] using hSmallProduct
  · convert hSmallProduct using 1
    ac_rfl

end OMA.Erdos1052Z11FourLargeBinaryRepresentativeBounds
