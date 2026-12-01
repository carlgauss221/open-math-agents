import Erdos1052Z11FarSeedSupplierConsequences
import Erdos1052Z11FarEighteenDenominatorModel
import Erdos1052Z11FiveLargeBinarySupport
import Erdos1052Z11FiveLargeSupportDistribution
import Erdos1052Z11SeparateListFactorsOutsidePrefix
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarHighBinarySeedCounts

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45ElevenExponentCases (fourteen_exterior_and_eleven_cases)
open OMA.Erdos1052Z11FarSevenLargeAndElevenSmall (core45_far_seven_large_and_eleven_small)
open OMA.Erdos1052Z11FarSeedSupplierConsequences (core45_far_m_lt_48494_of_three_nonseeds)
open OMA.Erdos1052Z11FarEighteenDenominatorModel (core45_far_eleven_small_product)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11FiveLargeBinarySupport (core45_binary_support_at_eighteen)
open OMA.Erdos1052Z11FiveLargeSupportDistribution (large_seed_support_partition)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private exists_factor_outside_prefix from Erdos1052Z11SeparateListFactorsOutsidePrefix

set_option maxRecDepth 15000
set_option maxHeartbeats 7000000
set_option exponentiation.threshold 512

/-- A binary exponent in the upper window fixes all three large seed-support counts. -/
theorem core45_far_large_seed_counts_of_48494_le {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let X := (2 ^ m + 1) / 5
    let Y := (1 + 11 ^ e) / 122
    let B := G.filter (fun p => p ∣ X)
    let E := G.filter (fun p => p ∣ Y)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 18 → 48494 ≤ m → B.card = 2 ∧ E.card = 1 ∧ N.card = 4 := by
  intro P T G m e X Y B E N hCount hmHigh
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  have hGCard : G.card = 7 :=
    (core45_far_seven_large_and_eleven_small h hS hm4 he4 hb hCore hAbsent hCount).2.1
  have hNLo : 4 ≤ N.card := by
    by_contra! hTooFew
    have hTooLow := core45_far_m_lt_48494_of_three_nonseeds h hS hm4 he4 hb hCore hAbsent
      hCount (show N.card ≤ 3 by omega)
    exact hmHigh.not_gt hTooLow
  obtain ⟨hP, _, _⟩ := balance_of_n_with_core h hS hb hCore
  have hPrimeT (p : ℕ) (hp : p ∈ T) : p.Prime := (hP p (Finset.mem_sdiff.mp hp).1).1
  have hPrimeG (p : ℕ) (hp : p ∈ G) : p.Prime := hPrimeT p (Finset.mem_filter.mp hp).1
  have hBig (p : ℕ) (hp : p ∈ G) : 122 < p :=
    (by decide : (122 : ℕ) ≤ 10 ^ 45).trans_lt (Finset.mem_filter.mp hp).2
  have hBLo : 2 ≤ B.card := by
    have hSwap : B = (T.filter (fun p => p ∣ X)).filter (fun p => 10 ^ 45 < p) := by
      change ((T.filter (fun p => 10 ^ 45 < p)).filter (fun p => p ∣ X)) = _
      rw [Finset.filter_comm]
    rw [hSwap]
    exact (core45_binary_support_at_eighteen h hS hm4 he4 hb hCore hCount).2
  obtain ⟨hXY, hCoprime⟩ := core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore
  change X * Y ∣ ∏ p ∈ T, p at hXY
  change X.Coprime Y at hCoprime
  have hSProd : (∏ p ∈ S, p) ≤ 10 ^ 284 :=
    core45_far_eleven_small_product h hS hm4 he4 hb hCore hAbsent hCount
  have heLo : 382 ≤ e := by
    have hCases := (fourteen_exterior_and_eleven_cases h hS hm4 he4 hb hCore).2.2
    change e = 382 ∨ e = 386 ∨ 838 ≤ e at hCases
    omega
  have hYLarge : 10 ^ 284 < Y := by
    dsimp only [Y]
    apply Nat.lt_of_succ_le
    apply (Nat.le_div_iff_mul_le (by decide : 0 < (122 : ℕ))).mpr
    have hComp : (10 ^ 284 + 1) * (122 : ℕ) ≤ 11 ^ 382 := by decide +kernel
    exact (hComp.trans (Nat.pow_le_pow_right (by decide) heLo)).trans (by omega)
  obtain ⟨y, hy, hyY⟩ := exists_factor_outside_prefix (show S ⊆ T from Finset.filter_subset _ _)
    hPrimeT ((dvd_mul_left Y X).trans hXY) (hSProd.trans_lt hYLarge)
  obtain ⟨hyT, hyNotS⟩ := Finset.mem_sdiff.mp hy
  have hyG : y ∈ G := Finset.mem_filter.mpr
    ⟨hyT, lt_of_not_ge fun hySmall => hyNotS (Finset.mem_filter.mpr ⟨hyT, hySmall⟩)⟩
  have hELo : 1 ≤ E.card := Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨hyG, hyY⟩⟩
  obtain ⟨hPart, hBE, hBN, hEN⟩ := large_seed_support_partition hPrimeG hBig hm4 he4 hCoprime
  change G = (B ∪ E) ∪ N at hPart
  have hCards := congrArg Finset.card hPart
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hBN, hEN⟩),
    Finset.card_union_of_disjoint hBE] at hCards
  change G.card = B.card + E.card + N.card at hCards
  omega

#print axioms core45_far_large_seed_counts_of_48494_le

end OMA.Erdos1052Z11FarHighBinarySeedCounts
