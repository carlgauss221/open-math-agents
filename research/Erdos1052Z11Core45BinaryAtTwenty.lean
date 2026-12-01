import Erdos1052Z11NearEighteenBinaryHalfCatalog
import Erdos1052Z11NearExactTwelveBinarySplit
import Erdos1052Z11SeparateListFactorsOutsidePrefix
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11Core45BinaryAtTwenty

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11NearEighteenBinaryHalfCatalog
  (nearEighteenBinaryHalfIndices core45_binary_half_mem_below_109631)
open OMA.Erdos1052Z11HigherBinaryHalfIndices (core45_binary_5006_and_half_prime_or_ge_12530018)
open OMA.Erdos1052Z11NearExactTwelveBinarySplit (binary_quotient_two_factor_bounds)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11SeparateListFactorsOutsidePrefix (separate_list_factors_outside_prefix)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 5100

/-- The lower part of the verified binary half-index catalog gives a
uniform lower bound for either 45-prime core. -/
theorem core45_binary_half_ge_2657 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    2657 ≤ padicValNat 2 n / 2 := by
  by_contra! hSmall
  have hUpper : padicValNat 2 n ≤ 109630 := by omega
  have hMem := (core45_binary_half_mem_below_109631 h hS hm4 he4 hb hCore hUpper).1
  have hCheck : nearEighteenBinaryHalfIndices.all (fun s => decide (2657 ≤ s)) = true := by
    decide +kernel
  exact hSmall.not_ge (of_decide_eq_true (List.all_eq_true.mp hCheck _ hMem))

/-- With at most twenty exteriors, the normalized binary seed has a large
prime factor. If at least three exteriors are large, each of the two Sophie
Germain blocks contributes a distinct large prime factor. -/
theorem core45_binary_support_at_twenty {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let X := (2 ^ m + 1) / 5
    let B := G.filter (fun p => p ∣ X)
    T.card ≤ 20 → 1 ≤ B.card ∧ (3 ≤ G.card → 2 ≤ B.card) := by
  intro P T G m X B hCount
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let Y := (1 + 11 ^ n.factorization 11) / 122
  change m % 4 = 2 at hm4
  obtain ⟨hP, _, _⟩ := balance_of_n_with_core h hS hb hCore
  have hPrime (p : ℕ) (hp : p ∈ T) : p.Prime := (hP p (Finset.mem_sdiff.mp hp).1).1
  have hST : S ⊆ T := Finset.filter_subset _ _
  have hDvd : X ∣ ∏ p ∈ T, p :=
    (dvd_mul_right X Y).trans (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).1
  have hBlocks {L : List ℕ} (hL : L.prod = X) (hBig : ∀ a ∈ L, (∏ p ∈ S, p) < a) :
      L.length ≤ B.card := by
    have hLDvd : L.prod ∣ ∏ p ∈ T, p := by rw [hL]; exact hDvd
    obtain ⟨V, hV, hVCard, hVDvd⟩ :=
      separate_list_factors_outside_prefix hST hPrime hLDvd hBig
    have hVB : V ⊆ B := by
      intro p hp
      obtain ⟨hpT, hpOut⟩ := Finset.mem_sdiff.mp (hV hp)
      have hpLarge : 10 ^ 45 < p := lt_of_not_ge fun hpSmall =>
        hpOut (Finset.mem_filter.mpr ⟨hpT, hpSmall⟩)
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hpT, hpLarge⟩, hL ▸ hVDvd p hp⟩
    exact hVCard ▸ Finset.card_le_card hVB
  have hSmall (k : ℕ) (hk : S.card ≤ k) : (∏ p ∈ S, p) ≤ (10 : ℕ) ^ (45 * k) := calc
    _ ≤ ∏ _p ∈ S, (10 : ℕ) ^ 45 := Finset.prod_le_prod' fun p hp => (Finset.mem_filter.mp hp).2
    _ = ((10 : ℕ) ^ 45) ^ S.card := by simp
    _ ≤ ((10 : ℕ) ^ 45) ^ k := Nat.pow_le_pow_right (by decide) hk
    _ = _ := (pow_mul 10 45 k).symm
  have hmLo : 5006 ≤ m :=
    (core45_binary_5006_and_half_prime_or_ge_12530018 h hS hm4 he4 hb hCore).1
  have hXBig : (10 : ℕ) ^ 900 < X := by
    apply Nat.lt_of_succ_le
    apply (Nat.le_div_iff_mul_le (by decide : 0 < (5 : ℕ))).mpr
    exact ((by decide +kernel : (10 ^ 900 + 1) * 5 ≤ (2 : ℕ) ^ 5006).trans
      (Nat.pow_le_pow_right Nat.zero_lt_two hmLo)).trans (Nat.le_add_right _ 1)
  have hLarge : (∏ p ∈ S, p) < X :=
    (hSmall 20 ((Finset.card_le_card hST).trans hCount)).trans_lt hXBig
  constructor
  · simpa only [List.length_singleton] using
      hBlocks (L := [X]) (by simp) (fun a ha => (List.mem_singleton.mp ha).symm ▸ hLarge)
  intro hG
  have hPartition : S.card + G.card = T.card := by
    simpa only [S, G, not_le] using
      Finset.card_filter_add_card_filter_not (s := T) (fun p => p ≤ (10 : ℕ) ^ 45)
  have hSB : (∏ p ∈ S, p) ≤ (10 : ℕ) ^ 765 := hSmall 17 (by omega)
  have hmHalf : 2657 ≤ m / 2 := core45_binary_half_ge_2657 h hS hm4 he4 hb hCore
  obtain ⟨A, D, hAD, hA, hD, _, _⟩ :=
    binary_quotient_two_factor_bounds hm4 (by omega : 6 ≤ m)
  have hPower : 5 * 10 ^ 765 < (2 : ℕ) ^ (2 * (m / 4)) :=
    (by decide +kernel : 5 * 10 ^ 765 < (2 : ℕ) ^ 2656).trans_le
      (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))
  have hBlockLarge {d : ℕ} (hd : (2 : ℕ) ^ (2 * (m / 4)) ≤ 5 * d) :
      (∏ p ∈ S, p) < d := by
    by_contra! hTooSmall
    exact hPower.not_ge (hd.trans (Nat.mul_le_mul_left 5 (hTooSmall.trans hSB)))
  have hBoth : ∀ d ∈ [A, D], (∏ p ∈ S, p) < d := by
    intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · exact hBlockLarge hA
    · exact hBlockLarge hD
  exact hBlocks (L := [A, D]) (by simpa only [List.prod_cons, List.prod_nil, Nat.mul_one] using hAD.symm) hBoth

#print axioms core45_binary_half_ge_2657
#print axioms core45_binary_support_at_twenty

end OMA.Erdos1052Z11Core45BinaryAtTwenty
