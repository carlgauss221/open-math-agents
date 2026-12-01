import Erdos1052Z11FarHighElevenHalfCatalog
import Erdos1052Z11FarLargeBinaryFloor
import Erdos1052Z11FarBinaryOutsidePrefix
import Erdos1052Z11FarEighteenDenominatorModel
import Erdos1052Z11FarSmallSeedSupport
import Erdos1052Z11FiveLargeSupportDistribution
import Erdos1052Z11FarSingleLargeElevenWeight
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarShortElevenWindow

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991
  (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarHighBinaryProfiles (core45_far_high_binary_counts_and_prime_halves)
open OMA.Erdos1052Z11FarLargeBinaryFloor (core45_far_binary_seeds_gt_4000)
open OMA.Erdos1052Z11FarBinaryOutsidePrefix (core45_far_binary_successor_divisor_outside_prefix)
open OMA.Erdos1052Z11FarEighteenDenominatorModel (core45_far_eighteen_denominator_model)
open OMA.Erdos1052Z11FarSmallSeedSupport (core45_far_small_seed_support_le_two)
open OMA.Erdos1052Z11FarSingleLargeElevenWeight (core45_far_single_large_eleven_cofactor)
open OMA.Erdos1052Z11FarHighElevenHalfCatalog (core45_far_high_eleven_half_mem)
open OMA.Erdos1052Z11ElevenHalfPrimesBelow15369 (elevenHalfPrimesBelow15369)
open OMA.Erdos1052Z11MixedDenominatorGap (exists_mixed_denominator_prefix)
open OMA.Erdos1052Z11FiveLargeSupportDistribution (large_seed_support_partition)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private W from Erdos1052Z11Without240283
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private supported_eleven from Erdos1052Z11UniqueSource862117

set_option maxRecDepth 18000
set_option maxHeartbeats 9000000
set_option exponentiation.threshold 7000

/-- Two distinct divisors of binary seed successors outside a three-term
prefix force a short eleven exponent. -/
theorem core45_far_e_lt_1919_of_two_binary_successor_suppliers {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n)
    (hmPow : (10 : ℕ) ^ 1928 < 2 ^ padicValNat 2 n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let C := coreWith2179742219647188991 b
    let T := P \ C
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let X := (2 ^ m + 1) / 5
    let Y := (1 + 11 ^ e) / 122
    let B := G.filter (fun p => p ∣ X)
    let E := G.filter (fun p => p ∣ Y)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 18 → B.card = 2 → E.card = 1 → N.card = 4 →
      (∀ p ∈ B, 10 ^ 1928 < p) →
      (∀ U ⊆ G, (∏ p ∈ U, p) ≤ 10 ^ 3374 →
        ∀ p ∈ B, ∃ q ∈ N \ U, q ∣ p + 1) → e < 1919 := by
  intro P C T G m e X Y B E N hCount hB hE hN hBBig hOutside
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  by_contra! he
  let L := (10 : ℕ) ^ 1928
  change L < (2 : ℕ) ^ m at hmPow
  have heFloor : (122 : ℕ) * 10 ^ 68 * L < 11 ^ 1919 := by decide +kernel
  have hElevenStrong := heFloor.trans_le (Nat.pow_le_pow_right (by decide : 0 < (11 : ℕ)) he)
  have hePow : L < (11 : ℕ) ^ e := by
    apply lt_of_le_of_lt _ hElevenStrong
    calc
      L = 1 * L := (one_mul _).symm
      _ ≤ (122 : ℕ) * 10 ^ 68 * L := Nat.mul_le_mul_right _ (by decide +kernel)
  have hEBig (y : ℕ) (hy : y ∈ E) : L < y := by
    let A := ∏ p ∈ S.filter (fun p => p ∣ Y), p
    obtain ⟨_, hA, _, hRaw, _⟩ :=
      core45_far_single_large_eleven_cofactor h hS hm4 he4 hb hCore hAbsent hCount hE hy
    change A ≤ 10 ^ 68 at hA
    change 1 + 11 ^ e = 122 * A * y at hRaw
    by_contra! hyLo
    have hCap := Nat.mul_le_mul (Nat.mul_le_mul_left 122 hA) hyLo
    rw [← hRaw] at hCap
    exact hElevenStrong.not_ge ((Nat.le_add_left _ 1).trans hCap)
  let D := insert (2 ^ m) (insert (11 ^ e) G)
  let Q := ∏ p ∈ C ∪ S, W p
  have hModel := core45_far_eighteen_denominator_model h hS hm4 he4 hb hCore hAbsent hCount
  change D.card = 9 ∧ (∀ p ∈ D, 0 < p) ∧ 0 ≤ Q ∧ Q.den ≤ 10 ^ 478 ∧
    Q * (∏ p ∈ D, W p) = 2 at hModel
  obtain ⟨hD, hDPos, hQ, hQDen, hBalance⟩ := hModel
  obtain ⟨U, hUD, hUCard, hUCut, hUProd⟩ := exists_mixed_denominator_prefix
    (k := 3) hD.le (by omega) hDPos hQ hQDen hBalance
  change ∀ p ∈ U, p < L at hUCut
  change (∏ p ∈ U, p) ≤ 10 ^ 3374 at hUProd
  have hUG : U ⊆ G := by
    intro p hp
    rcases Finset.mem_insert.mp (hUD hp) with hpM | hpD
    · exact False.elim ((hUCut p hp).not_ge (hpM.symm ▸ hmPow.le))
    rcases Finset.mem_insert.mp hpD with hpE | hpG
    · exact False.elim ((hUCut p hp).not_ge (hpE.symm ▸ hePow.le))
    · exact hpG
  obtain ⟨hP, hBalanceN, _⟩ := balance_of_n_with_core h hS hb hCore
  have hGP : G ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hPrimeG (p : ℕ) (hp : p ∈ G) : p.Prime := (hP p (hGP hp)).1
  have hLargeG (p : ℕ) (hp : p ∈ G) : 122 < p :=
    (by decide : (122 : ℕ) ≤ 10 ^ 45).trans_lt (Finset.mem_filter.mp hp).2
  have hCoprime : X.Coprime Y := (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).2
  have hPartition : G = (B ∪ E) ∪ N :=
    (large_seed_support_partition hPrimeG hLargeG hm4 he4 hCoprime).1
  have hUN : U ⊆ N := by
    intro p hp
    have hpG := hUG hp
    rw [hPartition] at hpG
    rcases Finset.mem_union.mp hpG with hpSeed | hpN
    · rcases Finset.mem_union.mp hpSeed with hpB | hpE
      · exact False.elim ((hUCut p hp).not_ge (hBBig p hpB).le)
      · exact False.elim ((hUCut p hp).not_ge (hEBig p hpE).le)
    · exact hpN
  have hRemCard : (N \ U).card = 1 := by rw [Finset.card_sdiff_of_subset hUN, hN, hUCard]
  obtain ⟨a, b', hab, hPair⟩ := Finset.card_eq_two.mp hB
  have haB : a ∈ B := hPair.symm ▸ Finset.mem_insert_self _ _
  have hbB : b' ∈ B := hPair.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  obtain ⟨p, hp, hpDvd⟩ := hOutside U hUG hUProd a haB
  obtain ⟨q, hq, hqDvd⟩ := hOutside U hUG hUProd b' hbB
  obtain ⟨r, hr⟩ := Finset.card_eq_one.mp hRemCard
  have hpq : p = q := (Finset.mem_singleton.mp (hr ▸ hp)).trans (Finset.mem_singleton.mp (hr ▸ hq)).symm
  subst q
  obtain ⟨_, _, hUnique, _, _, _, _, _⟩ := facts hP (supported_eleven (e := e)) hBalanceN
  have hpP := hGP (Finset.mem_of_mem_filter _ (Finset.mem_sdiff.mp hp).1)
  exact hab (hUnique p (hP p hpP).1 (hP p hpP).2 (Finset.mem_filter.mp hpP).2
    a (hGP (Finset.mem_of_mem_filter _ haB)) b' (hGP (Finset.mem_of_mem_filter _ hbB)) hpDvd hqDvd)

/-- The established prime index list restricted by the shorter exponent window. -/
def farHighElevenHalfPrimes : List ℕ :=
  [191, 193, 419, 421, 449, 457, 503, 569, 607, 613, 641, 647, 787, 811, 823, 827, 829, 839, 863, 953]

private theorem short_eleven_catalog_eq :
    farHighElevenHalfPrimes = elevenHalfPrimesBelow15369.filter (fun t => decide (t < 960)) := by
  decide +kernel

theorem short_eleven_catalog_card : farHighElevenHalfPrimes.toFinset.card = 20 := by
  decide +kernel

private theorem short_eleven_catalog_upper : ∀ t ∈ farHighElevenHalfPrimes, t ≤ 953 := by
  decide +kernel

/-- The two binary seed successors force the eleven exponent below 1919. -/
theorem core45_far_e_lt_1919_of_48494_le_m {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 18 → 48494 ≤ padicValNat 2 n → n.factorization 11 < 1919 := by
  intro P T hCount hm
  obtain ⟨hB, hE, hN, _, _⟩ :=
    core45_far_high_binary_counts_and_prime_halves h hS hm4 he4 hb hCore hAbsent hCount hm
  have hK := (core45_far_small_seed_support_le_two h hS hm4 he4 hb hCore hAbsent hCount).2.1
  have hBig := core45_far_binary_seeds_gt_4000 h hS hm4 he4 hb hCore hAbsent hCount hm hB
  have hmPow : (10 : ℕ) ^ 1928 < 2 ^ padicValNat 2 n :=
    (by decide +kernel : (10 : ℕ) ^ 1928 < 2 ^ 6406).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega))
  have hFloor : (10 : ℕ) ^ 1928 ≤ 10 ^ 4000 := Nat.pow_le_pow_right (by decide) (by decide)
  exact core45_far_e_lt_1919_of_two_binary_successor_suppliers h hS hm4 he4 hb hCore hAbsent
    hmPow hCount hB hE hN (fun p hp => hFloor.trans_lt (hBig p hp))
    (fun U hUG hUProd p hp => core45_far_binary_successor_divisor_outside_prefix
      h hS hm4 he4 hb hCore hAbsent hCount hK hB hp (hBig p hp) hUG hUProd)

/-- Exactly twenty prime half-indices remain in the short eleven window. -/
theorem core45_far_high_eleven_half_short {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 18 → 48494 ≤ padicValNat 2 n →
      n.factorization 11 / 2 ∈ farHighElevenHalfPrimes ∧ n.factorization 11 ≤ 1906 := by
  intro P T hCount hm
  have he := core45_far_e_lt_1919_of_48494_le_m h hS hm4 he4 hb hCore hAbsent hCount hm
  have hOld := (core45_far_high_eleven_half_mem h hS hm4 he4 hb hCore hAbsent hCount hm).1
  have hMem : n.factorization 11 / 2 ∈ farHighElevenHalfPrimes := by
    rw [short_eleven_catalog_eq, List.mem_filter]
    exact ⟨hOld, decide_eq_true (by omega)⟩
  have hTop := short_eleven_catalog_upper _ hMem
  exact ⟨hMem, by omega⟩

#print axioms core45_far_e_lt_1919_of_two_binary_successor_suppliers
#print axioms short_eleven_catalog_card
#print axioms core45_far_e_lt_1919_of_48494_le_m
#print axioms core45_far_high_eleven_half_short

end OMA.Erdos1052Z11FarShortElevenWindow
