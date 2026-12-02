import Erdos1052Z11NineJointSuccessorSupport
import Erdos1052Z11NineSophieCompanionCofactors
import Erdos1052Z11NineSophieBinaryFactorCounts
import Erdos1052Z11Core45FourLargeSuccessorsAtTwenty
import Erdos1052Z11FarNineBinaryRemainingWindow
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineOneNonseedEarlyBlockData

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052Z11ExteriorBinaryBudget (binary_weight_of_even_seed)
open OMA.Erdos1052Z11Core45FourLargeSuccessorsAtTwenty
  (core45_single_large_nonseed_no_binary_supplier_at_twenty)
open OMA.Erdos1052Z11FarNineBinaryRemainingWindow (core45_nine_large_seed_support_at_twenty)
open OMA.Erdos1052Z11NearNormalizedSophieBlocks (normalized_sophie_blocks_large_product)
open OMA.Erdos1052Z11NineSophieBinaryFactorCounts (normalized_sophie_prime_factor_partition)
open OMA.Erdos1052Z11NineSophieLowElevenFactor (divisor_prime_factors_of_prime_product)
open OMA.Erdos1052Z11NineJointSuccessorSupport (core45_nine_joint_successor_support)
open private plusBlock minusBlock from Erdos1052Z11EarlyBinarySophieComposites
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private free free_data from Erdos1052Z11Core45FarSieveData
open private exact_eleven_weight from Erdos1052Z11NineSophieCompanionCofactors

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 16000000
set_option exponentiation.threshold 1000

/-- The nine large exterior successors share one ordinary cofactor budget,
with the exact two and eleven weights. The binary successors contribute
no large divisor when the large nonseed is unique. -/
theorem core45_nine_one_nonseed_early_joint_cofactors {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ n.factorization 11)
    let C (a : ℕ) := G.filter (fun p => p ∣ a + 1)
    let w (a : ℕ) := padicValNat 2 (a + 1)
    let j (a : ℕ) := padicValNat 11 (a + 1)
    T.card ≤ 20 → G.card = 9 → N.card = 1 →
      ∃ cf : ℕ → ℕ, (∀ a ∈ G, 0 < cf a) ∧ (∏ a ∈ G, cf a) ≤ 10 ^ 508 ∧
        (∀ a ∈ G, a + 1 = 2 ^ w a * 11 ^ j a * cf a * ∏ q ∈ C a, q) ∧
        ∀ a ∈ B, a + 1 = 2 * 11 ^ j a * cf a := by
  intro P T G m B N C w j hCount hNine hN
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  obtain ⟨hPrime, _, hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  have hGP : G ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hBG : B ⊆ G := Finset.filter_subset _ _
  have hFreeSmall : free b ∪ S ⊆ P := Finset.union_subset ((free_data b hb).1.trans hCoreP)
    ((Finset.filter_subset _ _).trans Finset.sdiff_subset)
  obtain ⟨k, U, hEach, hJoint⟩ :=
    core45_nine_joint_successor_support h hS hm4 he4 hb hCore hCount hNine (Finset.Subset.refl G)
  let cf (v : ℕ) := ∏ a ∈ U v, a
  have hOrdinary {v : ℕ} (hvG : v ∈ G) : U v ⊆ P :=
    (hEach v hvG).1.trans hFreeSmall
  have hNoElevenProd {D : Finset ℕ} (hDP : D ⊆ P) : ¬ 11 ∣ ∏ a ∈ D, a := by
    have hEleven : Nat.Prime 11 := by decide
    apply hEleven.prime.not_dvd_finsetProd
    intro a ha hDvd
    have haP := hDP ha
    have hEq := (Nat.prime_dvd_prime_iff_eq hEleven (hPrime a haP).1).mp hDvd
    exact (Finset.mem_filter.mp haP).2 (Finset.mem_singleton.mpr hEq.symm)
  have hPositive (v : ℕ) (hvG : v ∈ G) : 0 < cf v :=
    Finset.prod_pos fun a ha => (hPrime a (hOrdinary hvG ha)).1.pos
  have hShape (v : ℕ) (hvG : v ∈ G) :
      v + 1 = 2 ^ w v * 11 ^ j v * cf v * ∏ q ∈ C v, q := by
    have hOld : v + 1 = 2 ^ w v * 11 ^ k v * cf v * ∏ q ∈ C v, q :=
      (hEach v hvG).2.2
    have hCP : C v ⊆ P := (Finset.filter_subset _ _).trans hGP
    have hk : j v = k v := exact_eleven_weight hOld (hNoElevenProd (hOrdinary hvG))
      (hNoElevenProd hCP)
    rw [hk]
    exact hOld
  refine ⟨cf, hPositive, hJoint, hShape, ?_⟩
  intro v hvB
  have hvG := hBG hvB
  have hClean : C v = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro q hq
    obtain ⟨hqG, hqDvd⟩ := Finset.mem_filter.mp hq
    exact core45_single_large_nonseed_no_binary_supplier_at_twenty h hS hm4 he4 hb hCore
      hCount hN v hvB q hqG hqDvd
  have hvDvd : v ∣ 2 ^ m + 1 :=
    (Finset.mem_filter.mp hvB).2.trans (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4))
  obtain ⟨hvPrime, hvTwo⟩ := hPrime v (hGP hvG)
  have hmEven : m % 2 = 0 := by
    change m % 4 = 2 at hm4
    omega
  have hvWeight : w v = 1 := binary_weight_of_even_seed hvPrime hvTwo hmEven hvDvd
  simpa only [hClean, Finset.prod_empty, hvWeight, pow_one, mul_one] using hShape v hvG

/-- Each normalized Sophie block is the product of its prime divisors,
and the two disjoint factor sets partition the large binary factors. -/
theorem core45_nine_early_sophie_block_products {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
    let u := m / 2
    let Qp := (plusBlock u).primeFactors
    let Qm := (minusBlock u).primeFactors
    T.card ≤ 20 → G.card = 9 → 2503 ≤ u →
      Disjoint Qp Qm ∧ Qp ∪ Qm = B ∧
        (∏ a ∈ Qp, a) = plusBlock u ∧ (∏ a ∈ Qm, a) = minusBlock u := by
  intro P T G m B u Qp Qm hCount hNine huEnough
  change m % 4 = 2 at hm4
  have huOdd : Odd u := Nat.odd_iff.mpr (by dsimp only [u]; omega)
  have hEven : 2 * u = m := by dsimp only [u]; omega
  have hProduct : (∏ p ∈ B, p) = (2 ^ (2 * u) + 1) / 5 := by
    rw [hEven]
    exact (core45_nine_large_seed_support_at_twenty h hS hm4 he4 hb hCore hCount hNine).1
  have hGP : G ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hBP : B ⊆ P := (Finset.filter_subset _ _).trans hGP
  have hPrimes (p : ℕ) (hp : p ∈ B) : p.Prime :=
    Nat.prime_of_mem_primeFactors
      (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ (hBP hp)))
  obtain ⟨hBlocks, hPlus, hMinus⟩ := normalized_sophie_blocks_large_product huOdd huEnough
  have hBlockProduct : plusBlock u * minusBlock u = ∏ p ∈ B, p :=
    hBlocks.trans hProduct.symm
  have hUnion : Qp ∪ Qm = B := by
    change (plusBlock u).primeFactors ∪ (minusBlock u).primeFactors = B
    rw [← Nat.primeFactors_mul (Nat.zero_lt_of_lt hPlus).ne' (Nat.zero_lt_of_lt hMinus).ne',
      hBlockProduct, Nat.primeFactors_prod hPrimes]
  exact ⟨(normalized_sophie_prime_factor_partition huOdd huEnough hPrimes hProduct).1, hUnion,
    (divisor_prime_factors_of_prime_product hPrimes (hBlockProduct ▸ dvd_mul_right _ _)).2,
    (divisor_prime_factors_of_prime_product hPrimes (hBlockProduct ▸ dvd_mul_left _ _)).2⟩

#print axioms core45_nine_one_nonseed_early_joint_cofactors
#print axioms core45_nine_early_sophie_block_products

end OMA.Erdos1052Z11NineOneNonseedEarlyBlockData
