import Erdos1052Z11Core45FourLargeAtTwenty
import Erdos1052Z11Core45FourLargeAtTwentyExponents
import Erdos1052Z11FarFourLargeAtTwentyResidues
import Erdos1052Z11NearNormalizedSophieBlocks
import Erdos1052Z11NearEighteenBinaryHalfCatalog
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11Core45FourLargeAtTwentyBinarySplit

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45FourLargeAtTwenty (core45_four_large_at_twenty)
open OMA.Erdos1052Z11Core45FourLargeAtTwentyExponents (core45_four_large_at_twenty_exponents)
open OMA.Erdos1052Z11Core45BinaryAtTwenty (core45_binary_half_ge_2657)
open OMA.Erdos1052Z11FarFourLargeAtTwentyResidues (far_four_large_at_twenty_residues_of_mem)
open OMA.Erdos1052Z11NearSophieSuccessorRows (sophieNormalizedBlock sophie_normalized_block_eq)
open OMA.Erdos1052Z11NearNormalizedSophieBlocks (normalized_sophie_blocks_large_product)
open OMA.Erdos1052Z11NearEighteenBinaryHalfCatalog (nearEighteenBinaryHalfIndices)
open OMA.Erdos1052Z11BinaryHalfModEight (core45_binary_half_mod_eight_one_or_three)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11ExteriorSeedQuotients (coprime_of_mul_dvd_prime_product)
open OMA.Erdos1052Z11FiveLargeBinarySupport (prime_divisor_filter_product_eq)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private exists_factor_outside_prefix from Erdos1052Z11SeparateListFactorsOutsidePrefix

set_option maxRecDepth 18000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 5000

/-- If there are two large binary factors, each Sophie block contains one of
them. The other prime factors belong to disjoint subsets of the small
exteriors. -/
theorem core45_two_large_binary_at_twenty_split {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let X := (2 ^ m + 1) / 5
    let B := G.filter (fun p => p ∣ X)
    let C := sophieNormalizedBlock (m / 2)
    let U := fun sign => S.filter (fun p => p ∣ C sign)
    T.card ≤ 20 → 4 ≤ G.card → B.card = 2 → m / 2 ∈ nearEighteenBinaryHalfIndices →
      C true * C false = X ∧ Disjoint (U true) (U false) ∧
        ∃ x y : ℕ, x ∈ B ∧ y ∈ B ∧ x ≠ y ∧
          C true = (∏ p ∈ U true, p) * x ∧ C false = (∏ p ∈ U false, p) * y := by
  intro P T S G m X B C U hCount hG hBCard hsCatalog
  have hPartition : S.card + G.card = T.card := by
    simpa only [S, G, not_le] using
      Finset.card_filter_add_card_filter_not (s := T) (fun p => p ≤ (10 : ℕ) ^ 45)
  have hSCard : S.card ≤ 16 := by omega
  have hSProd : (∏ p ∈ S, p) ≤ (10 : ℕ) ^ 720 := calc
    _ ≤ ∏ _p ∈ S, (10 : ℕ) ^ 45 :=
      Finset.prod_le_prod' fun p hp => (Finset.mem_filter.mp hp).2
    _ = ((10 : ℕ) ^ 45) ^ S.card := by simp
    _ ≤ ((10 : ℕ) ^ 45) ^ 16 := Nat.pow_le_pow_right (by decide) hSCard
    _ = _ := (pow_mul 10 45 16).symm
  let Y := (1 + 11 ^ n.factorization 11) / 122
  change m % 4 = 2 at hm4
  obtain ⟨hP, _, _⟩ := balance_of_n_with_core h hS hb hCore
  have hPrime (p : ℕ) (hp : p ∈ T) : p.Prime := (hP p (Finset.mem_sdiff.mp hp).1).1
  have hST : S ⊆ T := Finset.filter_subset _ _
  have hBT : B ⊆ T := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have hsLo : 2503 ≤ m / 2 :=
    (by decide : 2503 ≤ 2657).trans (core45_binary_half_ge_2657 h hS hm4 he4 hb hCore)
  have hsOdd : Odd (m / 2) := Nat.odd_iff.mpr (by omega)
  have hsMod : m / 2 % 8 = 1 ∨ m / 2 % 8 = 3 :=
    core45_binary_half_mod_eight_one_or_three h hS hm4 he4 hb hCore
  have hmEven : 2 * (m / 2) = m := by omega
  have hCC : C true * C false = X := by
    change sophieNormalizedBlock (m / 2) true * sophieNormalizedBlock (m / 2) false = X
    rw [sophie_normalized_block_eq hsMod true, sophie_normalized_block_eq hsMod false]
    simpa [hmEven, X] using (normalized_sophie_blocks_large_product hsOdd hsLo).1
  have hXDvd : X ∣ ∏ p ∈ T, p :=
    (dvd_mul_right X Y).trans (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).1
  have hCoprime : (C true).Coprime (C false) :=
    coprime_of_mul_dvd_prime_product hPrime (hCC.symm ▸ hXDvd)
  have hNotBoth {p : ℕ} (hp : p ∈ T) (hTrue : p ∣ C true) (hFalse : p ∣ C false) : False :=
    ((hPrime p hp).coprime_iff_not_dvd.mp (hCoprime.coprime_dvd_left hTrue)) hFalse
  have hUDisjoint : Disjoint (U true) (U false) := by
    apply Finset.disjoint_left.mpr
    intro p hpTrue hpFalse
    obtain ⟨hpS, hpC⟩ := Finset.mem_filter.mp hpTrue
    exact hNotBoth (hST hpS) hpC (Finset.mem_filter.mp hpFalse).2
  have hCX (sign : Bool) : C sign ∣ X := by
    rw [← hCC]
    cases sign
    · exact dvd_mul_left _ _
    · exact dvd_mul_right _ _
  have hAnchor (sign : Bool) : ∃ p ∈ B, p ∣ C sign := by
    have hCut : 2 ^ 2653 ≤ C sign := (far_four_large_at_twenty_residues_of_mem hsCatalog sign).2
    have hLarge : (∏ p ∈ S, p) < C sign :=
      (hSProd.trans_lt (by decide +kernel : (10 : ℕ) ^ 720 < 2 ^ 2653)).trans_le hCut
    obtain ⟨p, hp, hpDvd⟩ := exists_factor_outside_prefix hST hPrime ((hCX sign).trans hXDvd) hLarge
    obtain ⟨hpT, hpNotS⟩ := Finset.mem_sdiff.mp hp
    have hpG : p ∈ G := Finset.mem_filter.mpr
      ⟨hpT, lt_of_not_ge fun hpSmall => hpNotS (Finset.mem_filter.mpr ⟨hpT, hpSmall⟩)⟩
    exact ⟨p, Finset.mem_filter.mpr ⟨hpG, hpDvd.trans (hCX sign)⟩, hpDvd⟩
  obtain ⟨x, hxB, hxC⟩ := hAnchor true
  obtain ⟨y, hyB, hyC⟩ := hAnchor false
  have hxy : x ≠ y := fun heq => hNotBoth (hBT hxB) hxC (heq.symm ▸ hyC)
  have hPairSubset : ({x, y} : Finset ℕ) ⊆ B :=
    Finset.insert_subset hxB (Finset.singleton_subset_iff.mpr hyB)
  have hPair : B = {x, y} := (Finset.eq_of_subset_of_card_le hPairSubset (by
    rw [hBCard, Finset.card_pair_eq_two_iff.mpr hxy])).symm
  have hFactor (sign : Bool) {p q : ℕ} (hp : p ∈ B) (hq : q ∈ B)
      (hpDvd : p ∣ C sign) (hqDvd : q ∣ C (!sign)) (hBPair : B = {p, q}) :
      C sign = (∏ r ∈ U sign, r) * p := by
    have hNo : ¬ q ∣ C sign := by
      intro hqBoth
      cases sign
      · exact hNotBoth (hBT hq) hqDvd hqBoth
      · exact hNotBoth (hBT hq) hqBoth hqDvd
    have hSupport : T.filter (fun r => r ∣ C sign) = insert p (U sign) := by
      ext r
      constructor
      · intro hr
        obtain ⟨hrT, hrDvd⟩ := Finset.mem_filter.mp hr
        by_cases hrSmall : r ≤ (10 : ℕ) ^ 45
        · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨hrT, hrSmall⟩, hrDvd⟩)
        have hrG : r ∈ G := Finset.mem_filter.mpr ⟨hrT, lt_of_not_ge hrSmall⟩
        have hrB : r ∈ B := Finset.mem_filter.mpr ⟨hrG, hrDvd.trans (hCX sign)⟩
        rcases Finset.mem_insert.mp (hBPair ▸ hrB) with hEq | hrQ
        · exact Finset.mem_insert.mpr (Or.inl hEq)
        · exact (hNo ((Finset.mem_singleton.mp hrQ) ▸ hrDvd)).elim
      · intro hr
        rcases Finset.mem_insert.mp hr with rfl | hrU
        · exact Finset.mem_filter.mpr ⟨hBT hp, hpDvd⟩
        · obtain ⟨hrS, hrDvd⟩ := Finset.mem_filter.mp hrU
          exact Finset.mem_filter.mpr ⟨hST hrS, hrDvd⟩
    have hpFresh : p ∉ U sign := fun hpU =>
      (Finset.mem_filter.mp (Finset.mem_of_mem_filter _ hp)).2.not_ge
        (Finset.mem_filter.mp (Finset.mem_of_mem_filter _ hpU)).2
    have hProd := prime_divisor_filter_product_eq hPrime ((hCX sign).trans hXDvd)
    rw [hSupport, Finset.prod_insert hpFresh] at hProd
    exact hProd.symm.trans (Nat.mul_comm _ _)
  exact ⟨hCC, hUDisjoint, x, y, hxB, hyB, hxy,
    hFactor true hxB hyB hxC hyC hPair,
    hFactor false hyB hxB hyC hxC (hPair.trans (Finset.pair_comm _ _))⟩

/-- With four large exterior primes, each Sophie block has exactly one
of the two large binary factors. The remaining prime factors of the blocks
lie in disjoint subsets of the small exteriors. -/
theorem core45_four_large_at_twenty_binary_split {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let X := (2 ^ m + 1) / 5
    let B := G.filter (fun p => p ∣ X)
    let C := sophieNormalizedBlock (m / 2)
    let U := fun sign => S.filter (fun p => p ∣ C sign)
    T.card ≤ 20 → G.card = 4 →
      C true * C false = X ∧ Disjoint (U true) (U false) ∧
        ∃ x y : ℕ, x ∈ B ∧ y ∈ B ∧ x ≠ y ∧
          C true = (∏ p ∈ U true, p) * x ∧ C false = (∏ p ∈ U false, p) * y := by
  intro P T S G m X B C U hCount hG
  have hBCard : B.card = 2 :=
    ((core45_four_large_at_twenty h hS hm4 he4 hb hCore hCount).2 hG).1
  have hsCatalog :=
    (core45_four_large_at_twenty_exponents h hS hm4 he4 hb hCore hCount hG).2.2
  exact core45_two_large_binary_at_twenty_split h hS hm4 he4 hb hCore hCount
    hG.ge hBCard hsCatalog

#print axioms core45_two_large_binary_at_twenty_split
#print axioms core45_four_large_at_twenty_binary_split

end OMA.Erdos1052Z11Core45FourLargeAtTwentyBinarySplit
