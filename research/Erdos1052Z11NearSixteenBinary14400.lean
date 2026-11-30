import Erdos1052Z11NearSixteenRelativeSeedBound
import Erdos1052Z11ThreeSeedBlockTail
import Erdos1052Z11ReducedPrefixTailIteration
import Erdos1052Z11LargeNonseedAtSixteen
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearSixteenBinary14400

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NearSixteenRelativeSeedBound (core45_near_sixteen_relative_seed_bound)
open OMA.Erdos1052Z11ElevenSquareSeedBlocks (normalized_sophie_binary_blocks)
open OMA.Erdos1052Z11LargeNonseedAtSixteen (nonseed_after_prefix_of_budget)
open OMA.Erdos1052Z11ThreeSeedBlockTail (three_seed_blocks_and_nonseed_partition_with_cofactor_product)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed sixtyone_dvd_odd_eleven_seed)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11ExteriorBinaryBudget (binary_weight_of_even_seed)
open OMA.Erdos1052Z11Core45ReducedDenominator (core45_prefix_reduced_den_le_of_product)
open OMA.Erdos1052Z11ReducedPrefixTailIteration (no_abundance_balance_with_marked_tail)
open OMA.Erdos1052Z11ExteriorSeedBounds (abundance_eq_of_balance)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private exterior_binary_weight from Erdos1052Z11ExteriorBinaryBudget
open private lower_of_two_pow_dvd two_pow_dvd_of_binary_weight from Erdos1052Z11LargeNonseedAtFourteen
open private half_seed_spec from Erdos1052Z11TwelveElevenBound
open private W from Erdos1052Z11Without240283

set_option maxRecDepth 15000
set_option maxHeartbeats 6500000
set_option exponentiation.threshold 7000

/-- A short twelve-prime exterior prefix forces each of the four remaining
primes past the reduced-denominator cutoff when the binary valuation is large. -/
theorem core45_near_sixteen_binary_lt_14390_of_prefix {n b c : ℕ} {U : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 16 → U ⊆ T → U.card = 12 →
      (∑ p ∈ U, padicValNat 2 (p + 1)) ≤ 2861 →
      (∏ p ∈ U, p) ≤ 10 ^ 872 → padicValNat 2 n < 14390 := by
  let C := coreWith2179742219647188991 b
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ C
  let m := padicValNat 2 n
  let e := n.factorization 11
  let s := m / 2
  let X := (2 ^ m + 1) / 5
  let Y := (1 + 11 ^ e) / 122
  let K : ℕ := 10 ^ 1070
  let M : ℕ := 10 ^ 1942
  change T.card ≤ 16 → U ⊆ T → U.card = 12 →
    (∑ p ∈ U, padicValNat 2 (p + 1)) ≤ 2861 →
    (∏ p ∈ U, p) ≤ 10 ^ 872 → m < 14390
  intro hCount hU hUCard hUWeight hUProd
  by_contra! hmBig
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  have hmSplit : 2 * s = m := by dsimp only [s]; omega
  have hsOdd : Odd s := Nat.odd_iff.mpr (by dsimp only [s]; omega)
  have hsLo : 2503 ≤ s := by omega
  have hRelative := (core45_near_sixteen_relative_seed_bound h hS hm4 he4 hb hCore hc hcD hCount).1
  change 2 ^ (s - 735) ≤ 1 + 11 ^ e at hRelative
  obtain ⟨hP, E, hCP⟩ := balance_of_n_with_core h hS hb hCore
  have hTail : (T \ U).card ≤ 4 := by
    rw [Finset.card_sdiff_of_subset hU, hUCard]
    exact Nat.sub_le_sub_right hCount 12
  obtain ⟨r, hr, _, hrNoX, hrNoY, _⟩ :=
    nonseed_after_prefix_of_budget (k := 4) (L := 1) hP E hm4 he4 hb hCP hU hTail hUWeight
      ((by decide : 379 + 2861 + 4 < 14390).trans_le hmBig) (by decide)
  change r ∈ T \ U at hr
  obtain ⟨a, g, hXProd, haLo, hgLo, _, _, _, _⟩ := normalized_sophie_binary_blocks hsOdd hsLo
  rw [hmSplit] at hXProd
  change X = a * g at hXProd
  have hSophieThreshold : 5 * M < (2 : ℕ) ^ (s - 1) :=
    (by decide +kernel : 5 * M < (2 : ℕ) ^ 6459).trans_le
      (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))
  have haLarge : M < a := Nat.lt_of_mul_lt_mul_left (hSophieThreshold.trans_le haLo)
  have hgLarge : M < g := Nat.lt_of_mul_lt_mul_left (hSophieThreshold.trans_le hgLo)
  have hYLarge : M < Y := by
    apply Nat.lt_of_succ_le
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 122)).2
    calc
      _ ≤ (2 : ℕ) ^ 6459 := by decide +kernel
      _ ≤ (2 : ℕ) ^ (s - 735) := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
      _ ≤ _ := hRelative
  have h122 : 122 ∣ 1 + 11 ^ e := by
    calc
      (2 * 61 : ℕ) ∣ 2 * ((1 + 11 ^ e) / 2) :=
        Nat.mul_dvd_mul_left 2 (sixtyone_dvd_odd_eleven_seed he4)
      _ = 1 + 11 ^ e := (half_seed_spec (by omega : e % 2 = 0)).1
  have hXDiv : X ∣ 2 ^ m + 1 := Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4)
  have hYDiv : Y ∣ 1 + 11 ^ e := Nat.div_dvd_of_dvd h122
  have hPrime (p : ℕ) (hp : p ∈ T) : p.Prime := (hP p (Finset.mem_sdiff.mp hp).1).1
  have hOutP : T \ U ⊆ P := Finset.sdiff_subset.trans Finset.sdiff_subset
  have hrNo : ¬ r ∣ a * g * Y := by
    intro hrDiv
    rcases (hPrime r (Finset.mem_sdiff.mp hr).1).dvd_mul.mp hrDiv with hX | hY
    · exact hrNoX ((hXProd ▸ hX).trans hXDiv)
    · exact hrNoY (hY.trans hYDiv)
  have hDiv : a * g * Y ∣ ∏ p ∈ T, p := by
    rw [← hXProd]
    exact (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).1
  have hPrefix : (∏ p ∈ U, p) ≤ M := hUProd.trans
    (Nat.pow_le_pow_right (by decide : 0 < (10 : ℕ)) (by decide))
  obtain ⟨u, hu, v, hv, y, hy, da, dg, dy, haEq, hgEq, hyEq,
    hda, hdg, hdy, hTailSet, hTailSum, _⟩ :=
    three_seed_blocks_and_nonseed_partition_with_cofactor_product hU hPrime hTail hr hrNo hDiv
      (hPrefix.trans_lt haLarge) (hPrefix.trans_lt hgLarge) (hPrefix.trans_lt hYLarge)
  have haX : a ∣ X := hXProd.symm ▸ dvd_mul_right a g
  have hgX : g ∣ X := hXProd.symm ▸ dvd_mul_left g a
  have huInfo := hP u (hOutP hu)
  have hvInfo := hP v (hOutP hv)
  have hyInfo := hP y (hOutP hy)
  have huDiv : u ∣ a := ⟨da, haEq⟩
  have hvDiv : v ∣ g := ⟨dg, hgEq⟩
  have hyDiv : y ∣ Y := ⟨dy, hyEq⟩
  have hu2 := binary_weight_of_even_seed huInfo.1 huInfo.2 (by omega : m % 2 = 0)
    (huDiv.trans (haX.trans hXDiv))
  have hv2 := binary_weight_of_even_seed hvInfo.1 hvInfo.2 (by omega : m % 2 = 0)
    (hvDiv.trans (hgX.trans hXDiv))
  have hy2 := binary_weight_of_even_seed hyInfo.1 hyInfo.2 (by omega : e % 2 = 0)
    (by simpa only [Nat.add_comm] using hyDiv.trans hYDiv : y ∣ 11 ^ e + 1)
  let w (p : ℕ) := padicValNat 2 (p + 1)
  have hV2 : m = (∑ p ∈ T, w p) + 379 := exterior_binary_weight hP E hm4 he4 hb hCP
  rw [← Finset.sum_sdiff hU, hTailSum w] at hV2
  have hr2 : m - 3243 ≤ w r := by
    change (∑ p ∈ U, w p) ≤ 2861 at hUWeight
    change w u = 1 at hu2
    change w v = 1 at hv2
    change w y = 1 at hy2
    omega
  have hKPower : K + 1 < (2 : ℕ) ^ 4000 := by decide +kernel
  have hrBig : K < r := lower_of_two_pow_dvd hKPower
    (two_pow_dvd_of_binary_weight ((by omega : 4000 ≤ m - 3243).trans hr2))
  have hPos (p : ℕ) (hp : p ∈ U) : 0 < p := (hPrime p (hU hp)).pos
  have hBlockPrime {p d x : ℕ} (hEq : x = p * d) (hd : d ∣ ∏ q ∈ U, q)
      (hx : M < x) : K < p := by
    have hdCap := (Nat.le_of_dvd (Finset.prod_pos hPos) hd).trans hUProd
    exact Nat.lt_of_mul_lt_mul_right (calc
      K * 10 ^ 872 = M := by dsimp only [K, M]; rw [← pow_add]
      _ < x := hx
      _ = p * d := hEq
      _ ≤ p * 10 ^ 872 := Nat.mul_le_mul_left p hdCap)
  have hHuge (p : ℕ) (hp : p ∈ T \ U) : K ≤ p := by
    rw [hTailSet] at hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact hrBig.le
    · exact (hBlockPrime haEq hda haLarge).le
    · exact (hBlockPrime hgEq hdg hgLarge).le
    · exact (hBlockPrime hyEq hdy hYLarge).le
  let D := C ∪ U
  have hDP : D ⊆ P := Finset.union_subset hCP (hU.trans Finset.sdiff_subset)
  have hAfter : P \ D = T \ U := by
    ext p
    simp only [D, T, Finset.mem_sdiff, Finset.mem_union, not_or, and_assoc]
  have hDisjoint : Disjoint C U := Finset.disjoint_left.mpr fun p hpC hpU =>
    (Finset.mem_sdiff.mp (hU hpU)).2 hpC
  have hDen : (∏ p ∈ D, W p).den ≤ 10 ^ (1070 - 4) := by
    have hBound := core45_prefix_reduced_den_le_of_product hb hDisjoint hPos hUProd
    rw [← pow_add] at hBound
    exact hBound
  have hmFloor : K ≤ 2 ^ m :=
    (Nat.le_of_lt (Nat.lt_of_succ_lt hKPower)).trans
      (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))
  have heFloor : K ≤ 11 ^ e := by
    have hPower : (2 : ℕ) ^ 4000 ≤ 2 ^ (s - 735) :=
      Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
    have hBound := hKPower.le.trans (hPower.trans hRelative)
    omega
  have hTailCard : (P \ D).card ≤ 7 := by rw [hAfter]; exact hTail.trans (by decide)
  have hMarked (p : ℕ) (hp : p ∈ P \ D) : K ≤ p := hHuge p (hAfter ▸ hp)
  have hUnmarked : ((P \ D) \ (P \ D)).card ≤ 0 := by
    rw [sdiff_self]
    exact Nat.le_refl 0
  exact no_abundance_balance_with_marked_tail (H := P \ D) (a := 1070) (k := 0)
    (fun p hp => (hP p hp).1.pos) hDP (fun _ hp => hp) hTailCard hUnmarked (by decide)
    hDen hMarked hmFloor heFloor (abundance_eq_of_balance hP E)

/-- Version of the bound with the rounded cutoff (14400). -/
theorem core45_near_sixteen_binary_lt_14400_of_prefix {n b c : ℕ} {U : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 16 → U ⊆ T → U.card = 12 →
      (∑ p ∈ U, padicValNat 2 (p + 1)) ≤ 2861 →
      (∏ p ∈ U, p) ≤ 10 ^ 872 → padicValNat 2 n < 14400 := by
  dsimp only
  intro hCount hU hUCard hUWeight hUProd
  exact (core45_near_sixteen_binary_lt_14390_of_prefix h hS hm4 he4 hb hCore hc hcD
    hCount hU hUCard hUWeight hUProd).trans (by decide : 14390 < 14400)

#print axioms core45_near_sixteen_binary_lt_14390_of_prefix
#print axioms core45_near_sixteen_binary_lt_14400_of_prefix

end OMA.Erdos1052Z11NearSixteenBinary14400
