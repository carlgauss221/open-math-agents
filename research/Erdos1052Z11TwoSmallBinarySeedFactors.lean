import Erdos1052Z11ThreeSophieExponents
import Erdos1052Z11ExteriorSeedQuotients
import Erdos1052Z11FiveLargeBinarySupport

namespace OMA.Erdos1052Z11TwoSmallBinarySeedFactors

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11ExteriorSeedQuotients (coprime_of_mul_dvd_prime_product)
open OMA.Erdos1052Z11FiveLargeBinarySupport (prime_divisor_filter_product_eq)
open OMA.Erdos1052Z11SophieSourceBudget (block normalized_blocks_at_three_exponents)

set_option maxRecDepth 12000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 1000

private theorem composite_factorization_has_four_primes {T : Finset ℕ} {A D : ℕ}
    (hPrime : ∀ p ∈ T, p.Prime) (hA : 1 < A) (hD : 1 < D)
    (hCompA : ¬ A.Prime) (hCompD : ¬ D.Prime) (hProd : A * D ∣ ∏ p ∈ T, p) :
    4 ≤ (T.filter fun p => p ∣ A * D).card := by
  let F (d : ℕ) := T.filter (fun p => p ∣ d)
  have hSize (d : ℕ) (hd : d ∣ ∏ p ∈ T, p) (hOne : 1 < d) (hComp : ¬ d.Prime) :
      2 ≤ (F d).card := by
    have hProduct := prime_divisor_filter_product_eq hPrime hd
    change (∏ p ∈ F d, p) = d at hProduct
    by_contra! hLt
    have hCases : (F d).card = 0 ∨ (F d).card = 1 := by omega
    rcases hCases with hZero | hSingle
    · rw [Finset.card_eq_zero.mp hZero, Finset.prod_empty] at hProduct
      exact (ne_of_lt hOne) hProduct
    · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hSingle
      have hpF : p ∈ F d := hp.symm ▸ Finset.mem_singleton_self p
      have hpT : p ∈ T := Finset.mem_of_mem_filter _ hpF
      rw [hp, Finset.prod_singleton] at hProduct
      exact hComp (hProduct ▸ hPrime p hpT)
  have hFMono {d e : ℕ} (hde : d ∣ e) : F d ⊆ F e := by
    intro p hp
    obtain ⟨hpT, hpd⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hpT, hpd.trans hde⟩
  have hCop := coprime_of_mul_dvd_prime_product hPrime hProd
  have hDis : Disjoint (F A) (F D) := Finset.disjoint_left.mpr fun p hpA hpD => by
    obtain ⟨hpT, hdA⟩ := Finset.mem_filter.mp hpA
    have hOne := Nat.dvd_gcd hdA (Finset.mem_filter.mp hpD).2
    rw [hCop.gcd_eq_one] at hOne
    exact (hPrime p hpT).ne_one (Nat.dvd_one.mp hOne)
  have hAmul := dvd_mul_right A D
  have hDmul := dvd_mul_left D A
  calc
    4 ≤ (F A).card + (F D).card := Nat.add_le_add
      (hSize A (hAmul.trans hProd) hA hCompA) (hSize D (hDmul.trans hProd) hD hCompD)
    _ = (F A ∪ F D).card := (Finset.card_union_of_disjoint hDis).symm
    _ ≤ (F (A * D)).card := Finset.card_le_card (Finset.union_subset (hFMono hAmul) (hFMono hDmul))

/-- The two composite binary blocks need four distinct exterior primes.
With two large factors, at least two factors belong to the small support. -/
theorem core45_two_small_binary_seed_factors_at_three_exponents {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hmCases : padicValNat 2 n = 5314 ∨ padicValNat 2 n = 5318 ∨ padicValNat 2 n = 7522) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let X := (2 ^ padicValNat 2 n + 1) / 5
    let L := S.filter (fun p => p ∣ X)
    let B := G.filter (fun p => p ∣ X)
    B.card = 2 → 2 ≤ L.card := by
  intro P T S G X L B hB
  let m := padicValNat 2 n
  obtain ⟨hX, hPlus, hMinus, hCompPlus, hCompMinus⟩ :=
    normalized_blocks_at_three_exponents hmCases
  change block m false * block m true = X at hX
  have hXDvd : X ∣ ∏ p ∈ T, p := (dvd_mul_right _ _).trans
    (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).1
  have hPrime (p : ℕ) (hp : p ∈ T) : p.Prime :=
    Nat.prime_of_mem_primeFactors
      (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ (Finset.mem_sdiff.mp hp).1))
  have hSize : (1 : ℕ) ≤ 10 ^ 799 := by decide +kernel
  have hFour : 4 ≤ (T.filter (fun p => p ∣ X)).card := by
    rw [← hX]
    exact composite_factorization_has_four_primes hPrime (hSize.trans_lt hPlus)
      (hSize.trans_lt hMinus) hCompPlus hCompMinus (hX.symm ▸ hXDvd)
  have hPartition : T.filter (fun p => p ∣ X) = L ∪ B := by
    ext p
    simp only [L, B, S, G, Finset.mem_filter, Finset.mem_union, ← not_le]
    tauto
  rw [hPartition] at hFour
  have hUpper := Finset.card_union_le L B
  omega

#print axioms core45_two_small_binary_seed_factors_at_three_exponents

end OMA.Erdos1052Z11TwoSmallBinarySeedFactors
