import Erdos1052Z11SixLargeSingleNonseedEarlyWindow
import Erdos1052Z11FiveLargeSupportDistribution
import Erdos1052Z11ShortElevenChainResidue
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SingleLargeNonseedAt2362AtTwenty

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45SixLargeTwoNonseedPrefixBounds (core45_exterior_binary_weight_split)
open OMA.Erdos1052Z11Core45BinaryAtTwenty (core45_binary_half_ge_2657)
open OMA.Erdos1052Z11FiveLargeElevenSupplier (core45_large_nonseed_has_successor_supplier)
open OMA.Erdos1052Z11FiveLargeSupportDistribution (eleven_normalized_dvd_iff)
open OMA.Erdos1052Z11HighWeightNonseedSuppliers (high_weight_nonseed_supplier_not_binary)
open OMA.Erdos1052Z11ShortElevenChainResidue (no_terminal_of_chain_of_residue)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private common_small_weight_le_1463 from Erdos1052Z11SixLargeSingleNonseedEarlyWindow

set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 9000

private theorem terminal_residue_at_2362 :
    let Y := (1 + (11 : ℕ) ^ 2362) / 122
    0 < Y ∧ Y ≤ (2 ^ 4087 - 4) * 2 ^ 4078 ∧ Y % 2 ^ 4087 + 4 * 2 ^ 4078 < 2 ^ 4087 := by
  decide +kernel

/-- At eleven exponent 2362 the unique large prime outside both seeds has a
direct supplier in the normalized eleven seed. Its binary successor weight
is at most 4086. -/
theorem core45_single_large_nonseed_at_2362_at_twenty {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (he : n.factorization 11 = 2362) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    let Y := (1 + 11 ^ e) / 122
    T.card ≤ 20 → G.card = 6 → N.card = 1 →
      ∃ r, N = {r} ∧ padicValNat 2 (r + 1) ≤ 4086 ∧
        ∃ y ∈ G, r < y ∧ r ∣ y + 1 ∧ y ∣ Y := by
  intro P T G m e N Y hCount hG hOne
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let w (p : ℕ) := padicValNat 2 (p + 1)
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  have hmLo : 5314 ≤ m := by
    have hHalf : 2657 ≤ m / 2 := core45_binary_half_ge_2657 h hS hm4 he4 hb hCore
    omega
  obtain ⟨r, hSingleton⟩ := Finset.card_eq_one.mp hOne
  have hrN : r ∈ N := hSingleton.symm ▸ Finset.mem_singleton_self r
  have hVal := core45_exterior_binary_weight_split h hS hm4 he4 hb hCore
  change m = (∑ p ∈ S, w p) + (G.card - N.card) + (∑ p ∈ N, w p) + 379 at hVal
  rw [hG, hOne, hSingleton, Finset.sum_singleton] at hVal
  have hSmall : (∑ p ∈ S, w p) ≤ 1463 :=
    common_small_weight_le_1463 h hS hm4 he4 hb hCore hCount hG
  obtain ⟨y, hyG, hyAfter, hrDvd⟩ :=
    core45_large_nonseed_has_successor_supplier h hS hb hCore hrN
  have hrLt : r < y := Nat.lt_of_succ_le hyAfter
  obtain ⟨hP, _, _⟩ := balance_of_n_with_core h hS hb hCore
  have hGP : G ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hrPos := (hP r (hGP (Finset.mem_of_mem_filter _ hrN))).1.pos
  have hyPrime := (hP y (hGP hyG)).1
  have hyNoBinary := high_weight_nonseed_supplier_not_binary hm4 (by omega) hrPos hyPrime hrDvd
    (show m / 4 + 6 ≤ w r by omega)
  have hyRaw : y ∣ 1 + 11 ^ e := by
    by_contra hyNoEleven
    have hyN : y ∈ N := Finset.mem_filter.mpr ⟨hyG, hyNoBinary, hyNoEleven⟩
    exact hrLt.ne' (Finset.mem_singleton.mp (hSingleton ▸ hyN))
  have hyLo : 122 < y :=
    (by decide : (122 : ℕ) ≤ 10 ^ 45).trans_lt (Finset.mem_filter.mp hyG).2
  have hyY : y ∣ Y := (eleven_normalized_dvd_iff he4 hyPrime hyLo).2 hyRaw
  have hrW : w r ≤ 4086 := by
    by_contra! hrHigh
    have hPow : (2 : ℕ) ^ 4087 ∣ r + 1 :=
      (pow_dvd_pow 2 (show 4087 ≤ w r by omega)).trans pow_padicValNat_dvd
    have hYEq : Y = (1 + (11 : ℕ) ^ 2362) / 122 :=
      congrArg (fun exponent : ℕ => (1 + 11 ^ exponent) / 122) he
    have hResidue :
        0 < Y ∧ Y ≤ (2 ^ 4087 - 4) * 2 ^ 4078 ∧ Y % 2 ^ 4087 + 4 * 2 ^ 4078 < 2 ^ 4087 := by
      rw [hYEq]
      exact terminal_residue_at_2362
    obtain ⟨hYPos, hYBound, hYRem⟩ := hResidue
    exact no_terminal_of_chain_of_residue (by decide +kernel) hPow hYPos hYBound hYRem hyY
      (Or.inl ⟨hrLt, hrDvd⟩)
  exact ⟨r, hSingleton, hrW, y, hyG, hrLt, hrDvd, hyY⟩

#print axioms core45_single_large_nonseed_at_2362_at_twenty

end OMA.Erdos1052Z11SingleLargeNonseedAt2362AtTwenty
