import Erdos1052Z11NearSixteenRelativeSeedBound
import Erdos1052Z11FarFourHugeExteriors
import Erdos1052Z11ReducedPrefixTailIteration
import Erdos1052Z11Core45ReducedDenominator
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearSixteenExplicitBound

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NearSixteenTenSmallExteriors (near_sixteen_ten_small_exteriors)
open OMA.Erdos1052Z11NearSixteenRelativeSeedBound (core45_near_sixteen_relative_seed_bound)
open OMA.Erdos1052Z11ElevenSquareSeedBlocks (normalized_sophie_binary_blocks)
open OMA.Erdos1052Z11LargeNonseedAtSixteen (nonseed_after_prefix_of_budget)
open OMA.Erdos1052Z11FarFourHugeExteriors (core45_four_large_of_three_blocks_and_nonseed)
open OMA.Erdos1052Z11Core45ReducedDenominator (core45_prefix_reduced_den_le_of_product)
open OMA.Erdos1052Z11ReducedPrefixTailIteration (no_abundance_balance_with_marked_tail)
open OMA.Erdos1052Z11ExteriorSeedBounds (abundance_eq_of_balance)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private lower_of_two_pow_dvd two_pow_dvd_of_binary_weight from Erdos1052Z11LargeNonseedAtFourteen
open private W from Erdos1052Z11Without240283

set_option maxRecDepth 18000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 21000

/-- The short prefix and the relative seed bound give an explicit upper bound
for the binary valuation in the close profiles with at most sixteen exteriors. -/
theorem core45_near_sixteen_binary_lt_40400 {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    (P \ coreWith2179742219647188991 b).card ≤ 16 → padicValNat 2 n < 40400 := by
  let C := coreWith2179742219647188991 b
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ C
  let m := padicValNat 2 n
  let e := n.factorization 11
  let s := m / 2
  change T.card ≤ 16 → m < 40400
  intro hCount
  by_contra! hmBig
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  have hmSplit : 2 * s = m := by dsimp only [s]; omega
  have hsOdd : Odd s := Nat.odd_iff.mpr (by dsimp only [s]; omega)
  have hsLo : 2503 ≤ s := by dsimp only [s]; omega
  have hRelative := core45_near_sixteen_relative_seed_bound h hS hm4 he4 hb hCore hc hcD hCount
  change 2 ^ (s - 735) ≤ 1 + 11 ^ e ∧ m ≤ 7 * e + 1470 at hRelative
  obtain ⟨heRel, hmRel⟩ := hRelative
  have he382 : 382 ≤ e := by omega
  obtain ⟨U, hU, hUCard, _, hUWeight, hUProd⟩ :=
    near_sixteen_ten_small_exteriors h hS hm4 he4 hb hCore hc hcD he382 hCount
  change U ⊆ T at hU
  obtain ⟨hP, E, hCP⟩ := balance_of_n_with_core h hS hb hCore
  have hTail : (T \ U).card ≤ 6 := by
    rw [Finset.card_sdiff_of_subset hU, hUCard]
    exact Nat.sub_le_sub_right hCount 10
  obtain ⟨r, hr, hrWeight, hrNoBinary, hrNoEleven, _⟩ :=
    nonseed_after_prefix_of_budget (k := 6) (L := 6200) hP E hm4 he4 hb hCP
      hU hTail hUWeight ((by decide : 379 + 843 + 6 * 6200 < 40400).trans_le hmBig) (by decide)
  let K : ℕ := 10 ^ 1856
  let M : ℕ := 10 ^ 5834
  have hrBig : K < r := lower_of_two_pow_dvd
    (by decide +kernel : K + 1 < (2 : ℕ) ^ 6201) (two_pow_dvd_of_binary_weight hrWeight)
  have hPrefix : (∏ p ∈ U, p) * K ^ (13 - 10) ≤ M := by
    calc
      _ ≤ (10 : ℕ) ^ 266 * K ^ (13 - 10) := Nat.mul_le_mul_right _ hUProd
      _ = M := by
        change (10 : ℕ) ^ 266 * (10 ^ 1856) ^ (13 - 10) = 10 ^ 5834
        rw [← pow_mul, ← pow_add]
  have hK : 1 ≤ K := Nat.pow_pos (by decide)
  obtain ⟨a, g, hAB, haLo, hgLo, _, _, _, _⟩ := normalized_sophie_binary_blocks hsOdd hsLo
  have hABig (d : ℕ) (hd : 2 ^ (s - 1) ≤ 5 * d) : M < d := by
    have hBound : 5 * M < (2 : ℕ) ^ (s - 1) :=
      (by decide +kernel : 5 * M < (2 : ℕ) ^ 19465).trans_le
        (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))
    exact Nat.lt_of_mul_lt_mul_left (hBound.trans_le hd)
  let Y := (1 + 11 ^ e) / 122
  have hYBig : M < Y := by
    apply Nat.lt_of_succ_le
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 122)).2
    calc
      _ ≤ (2 : ℕ) ^ 19465 := by decide +kernel
      _ ≤ (2 : ℕ) ^ (s - 735) := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
      _ ≤ _ := heRel
  have hAProd : ([a,g] : List ℕ).prod = (2 ^ m + 1) / 5 := by
    rw [← hmSplit, hAB]
    simp
  have hALarge : ∀ d ∈ ([a,g] : List ℕ), (∏ p ∈ U, p) * K ^ (13 - 10) < d := by
    intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with hd | hd
    · rw [hd]
      exact hPrefix.trans_lt (hABig a haLo)
    · rw [hd]
      exact hPrefix.trans_lt (hABig g hgLo)
  have hBLarge : ∀ d ∈ ([Y] : List ℕ), (∏ p ∈ U, p) * K ^ (13 - 10) < d := by
    intro d hd
    simpa only [List.mem_singleton.mp hd] using hPrefix.trans_lt hYBig
  obtain ⟨H, hH, hHCard, hHuge⟩ := core45_four_large_of_three_blocks_and_nonseed
    (u := 10) h hS hm4 he4 hb hCore hCount hU hUCard hr hrBig hrNoBinary hrNoEleven hK hAProd
    (by simp [Y] : ([Y] : List ℕ).prod = (1 + 11 ^ e) / 122) hALarge hBLarge (by rfl)
  change H ⊆ T \ U at hH
  let D := C ∪ U
  have hDP : D ⊆ P := Finset.union_subset hCP (hU.trans Finset.sdiff_subset)
  have hAfter : P \ D = T \ U := by
    ext p
    simp only [D, T, Finset.mem_sdiff, Finset.mem_union, not_or, and_assoc]
  have hOther : ((T \ U) \ H).card ≤ 2 := by
    rw [Finset.card_sdiff_of_subset hH, hHCard]
    exact Nat.sub_le_sub_right hTail 4
  have hDisjoint : Disjoint C U := Finset.disjoint_left.mpr fun p hpC hpU =>
    (Finset.mem_sdiff.mp (hU hpU)).2 hpC
  have hDen : (∏ p ∈ D, W p).den ≤ 10 ^ (464 - 4) := by
    have hProd := core45_prefix_reduced_den_le_of_product hb hDisjoint
      (fun p hp => (hP p (Finset.mem_sdiff.mp (hU hp)).1).1.pos) hUProd
    change (∏ p ∈ D, W p).den ≤ 10 ^ 194 * 10 ^ 266 at hProd
    rw [← pow_add] at hProd
    exact hProd
  have hmFloor : K ≤ 2 ^ m :=
    (by decide +kernel : K ≤ (2 : ℕ) ^ 6200).trans (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))
  have heFloor : K ≤ 11 ^ e := calc
    _ ≤ (11 : ℕ) ^ 1856 := Nat.pow_le_pow_left (by decide : 10 ≤ (11 : ℕ)) _
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  exact no_abundance_balance_with_marked_tail (a := 464) (k := 2) (fun p hp => (hP p hp).1.pos)
    hDP (hAfter.symm ▸ hH) (hAfter.symm ▸ hTail.trans (by decide : 6 ≤ 7)) (hAfter.symm ▸ hOther)
    (by decide) hDen hHuge hmFloor heFloor (abundance_eq_of_balance hP E)

#print axioms core45_near_sixteen_binary_lt_40400

end OMA.Erdos1052Z11NearSixteenExplicitBound
