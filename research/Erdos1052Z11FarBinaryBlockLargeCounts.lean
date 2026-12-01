import Erdos1052Z11FarTwoBinaryLowerClosure
import Erdos1052Z11ExteriorSeedQuotients
import Erdos1052Z11FiveLargeBinarySupport

namespace OMA.Erdos1052Z11FarBinaryBlockLargeCounts

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11ExteriorSeedQuotients (coprime_of_mul_dvd_prime_product)
open OMA.Erdos1052Z11FiveLargeBinarySupport (prime_divisor_filter_product_eq)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)

set_option maxRecDepth 16000
set_option maxHeartbeats 7200000

private theorem block_factor_counts {T : Finset ℕ} {A : ℕ}
    (hPrime : ∀ p ∈ T, p.Prime) (hA : 1 < A) (hDvd : A ∣ ∏ p ∈ T, p) :
    let QA := T.filter (fun p => p ∣ A)
    0 < QA.card ∧ (¬ A.Prime → 1 < QA.card) := by
  intro QA
  have hProduct : (∏ p ∈ QA, p) = A := prime_divisor_filter_product_eq hPrime hDvd
  have hPos : 0 < QA.card := by
    by_contra! hZero
    have hEmpty := Finset.card_eq_zero.mp (show QA.card = 0 by omega)
    rw [hEmpty, Finset.prod_empty] at hProduct
    omega
  refine ⟨hPos, ?_⟩
  intro hComposite
  by_contra! hFew
  obtain ⟨p, hSingle⟩ := Finset.card_eq_one.mp (show QA.card = 1 by omega)
  have hpQA : p ∈ QA := hSingle.symm ▸ Finset.mem_singleton_self p
  have hpT := (Finset.mem_filter.mp hpQA).1
  rw [hSingle, Finset.prod_singleton] at hProduct
  exact hComposite (hProduct ▸ hPrime p hpT)

/-- If the binary seed has only large factors, each nonprime block
increases the number of large factors by at least one. -/
theorem core45_large_binary_count_of_seed_split_without_small_factors {n b A D : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hA : 1 < A) (hD : 1 < D) (hSplit : (2 ^ padicValNat 2 n + 1) / 5 = A * D) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let X := (2 ^ padicValNat 2 n + 1) / 5
    let B := G.filter (fun p => p ∣ X)
    (∀ p ∈ S, ¬ p ∣ X) → (¬ A.Prime ∨ ¬ D.Prime → 3 ≤ B.card) ∧
      (¬ A.Prime → ¬ D.Prime → 4 ≤ B.card) := by
  intro P T S G X B hNoSmall
  let Y := (1 + 11 ^ n.factorization 11) / 122
  let QA := T.filter (fun p => p ∣ A)
  let QD := T.filter (fun p => p ∣ D)
  have hPrime (p : ℕ) (hp : p ∈ T) : p.Prime :=
    Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _
      (Finset.mem_sdiff.mp hp).1))
  have hXT : X ∣ ∏ p ∈ T, p :=
    (dvd_mul_right X Y).trans (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).1
  change X = A * D at hSplit
  have hProdDvd : A * D ∣ ∏ p ∈ T, p := hSplit ▸ hXT
  have hCoprime := coprime_of_mul_dvd_prime_product hPrime hProdDvd
  have hDisjoint : Disjoint QA QD := by
    apply Finset.disjoint_left.mpr
    intro p hpa hpd
    have hpT := (Finset.mem_filter.mp hpa).1
    have hp := Nat.dvd_gcd (Finset.mem_filter.mp hpa).2 (Finset.mem_filter.mp hpd).2
    rw [hCoprime.gcd_eq_one] at hp
    have hpOne := Nat.dvd_one.mp hp
    exact (hPrime p hpT).ne_one hpOne
  have hPart : B = QA ∪ QD := by
    ext p
    constructor
    · intro hpB
      obtain ⟨hpG, hpX⟩ := Finset.mem_filter.mp hpB
      have hpT := (Finset.mem_filter.mp hpG).1
      rw [hSplit] at hpX
      rcases (hPrime p hpT).dvd_mul.mp hpX with hpA | hpD
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpT, hpA⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hpT, hpD⟩)
    · intro hp
      have hpPair : p ∈ T ∧ p ∣ X := by
        rw [hSplit]
        rcases Finset.mem_union.mp hp with hpA | hpD
        · obtain ⟨hpT, hpA⟩ := Finset.mem_filter.mp hpA
          exact ⟨hpT, hpA.trans (dvd_mul_right A D)⟩
        · obtain ⟨hpT, hpD⟩ := Finset.mem_filter.mp hpD
          exact ⟨hpT, hpD.trans (dvd_mul_left D A)⟩
      have hpSize : 10 ^ 45 < p := by
        by_contra! hpLe
        exact hNoSmall p (Finset.mem_filter.mpr ⟨hpPair.1, hpLe⟩) hpPair.2
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hpPair.1, hpSize⟩, hpPair.2⟩
  have hCount : B.card = QA.card + QD.card := by
    rw [hPart, Finset.card_union_of_disjoint hDisjoint]
  have hACount : 0 < QA.card ∧ (¬ A.Prime → 1 < QA.card) :=
    block_factor_counts hPrime hA ((dvd_mul_right A D).trans hProdDvd)
  have hDCount : 0 < QD.card ∧ (¬ D.Prime → 1 < QD.card) :=
    block_factor_counts hPrime hD ((dvd_mul_left D A).trans hProdDvd)
  constructor
  · rintro (hA' | hD')
    · have := hACount.2 hA'
      have := hDCount.1
      omega
    · have := hACount.1
      have := hDCount.2 hD'
      omega
  · intro hA' hD'
    have := hACount.2 hA'
    have := hDCount.2 hD'
    omega

#print axioms core45_large_binary_count_of_seed_split_without_small_factors

end OMA.Erdos1052Z11FarBinaryBlockLargeCounts
