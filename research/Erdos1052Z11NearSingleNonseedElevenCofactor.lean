import Erdos1052Z11NearEighteenSeedPartition
import Erdos1052Z11FarFourteenAbundanceClosure
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearSingleNonseedElevenCofactor

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NearEighteenSeedPartition (core45_near_seed_partition_at_eighteen)
open OMA.Erdos1052Z11NearEighteenNonseedWeight (core45_near_single_nonseed_has_eleven_supplier)
open OMA.Erdos1052Z11NearEighteenTenSmall (core45_near_eighteen_large_and_small)
open OMA.Erdos1052Z11HigherBinaryHalfIndices (core45_binary_5006_and_half_prime_or_ge_12530018)
open OMA.Erdos1052Z11ExteriorBinaryBudget (binary_weight_of_even_seed)
open OMA.Erdos1052OddIndexPowerDivisibility (pow_add_one_dvd_of_odd_index)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private supported_eleven from Erdos1052Z11UniqueSource862117
open private core_product_bound from Erdos1052Z11FarFourteenAbundanceClosure

set_option maxRecDepth 15000
set_option maxHeartbeats 6500000
set_option exponentiation.threshold 5000

/-- In the close profiles, a unique large nonseed and a unique large eleven
factor give a small correction to the eleven seed modulo the nonseed's
binary successor power. -/
theorem core45_near_single_nonseed_eleven_cofactor_pow {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
    T.card ≤ 18 → N.card = 1 → E.card = 1 →
      ∃ A : ℕ, 0 < A ∧ A ≤ 10 ^ 663 ∧ 2 ^ (m - 1110) ∣ 11 ^ e + 123 + 244 * A := by
  intro P T G m e N E hCount hN hE
  let C := coreWith2179742219647188991 b
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let Y := (1 + 11 ^ e) / 122
  change e % 4 = 2 at he4
  obtain ⟨_, hG, _, _, hYProd, _⟩ :=
    core45_near_seed_partition_at_eighteen h hS hm4 he4 hb hCore hc hcD hCount
  obtain ⟨r, hr, hrWeight, y, hy, _, hrSupply⟩ :=
    core45_near_single_nonseed_has_eleven_supplier h hS hm4 he4 hb hCore hc hcD hCount hG hN
  change r ∈ N at hr
  change y ∈ E at hy
  change (∏ p ∈ E, p) = Y at hYProd
  have hSingleton : E = {y} :=
    (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hy) (by simp [hE])).symm
  have hROnly : N = {r} :=
    (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hr) (by simp [hN])).symm
  rw [hSingleton, Finset.prod_singleton] at hYProd
  obtain ⟨hP, hBalance, hCP⟩ := balance_of_n_with_core h hS hb hCore
  have hGP : G ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hrP := hGP (Finset.mem_of_mem_filter _ hr)
  have hyP := hGP (Finset.mem_of_mem_filter _ hy)
  have hNot11 {p : ℕ} (hp : p ∈ P) : p ∉ ({11} : Finset ℕ) := (Finset.mem_filter.mp hp).2
  obtain ⟨hrPrime, hrTwo⟩ := hP r hrP
  obtain ⟨hyPrime, hyTwo⟩ := hP y hyP
  obtain ⟨hMem, _, _, hNoBinary, _, hNoSquare, _, hNoEleven⟩ :=
    facts hP (supported_eleven (e := e)) hBalance
  have h122 : 122 ∣ (1 + 11 ^ e : ℕ) := by
    rw [Nat.add_comm 1]
    exact (by decide : 122 ∣ (11 : ℕ) ^ (2 * 1) + 1).trans
      (pow_add_one_dvd_of_odd_index he4 (by decide : Odd 1) (one_dvd _))
  have hyRaw : 122 * y = 1 + 11 ^ e := by
    rw [hYProd]
    exact Nat.mul_div_cancel' h122
  have hySeed : y ∣ (1 + 11 ^ e : ℕ) := hyRaw ▸ dvd_mul_left y 122
  have hyWeight : padicValNat 2 (y + 1) = 1 :=
    binary_weight_of_even_seed (a := 11) (j := e) hyPrime hyTwo (by omega)
      (by simpa only [Nat.add_comm] using hySeed)
  have hyEven : 2 ∣ y + 1 := by
    simpa only [hyWeight, pow_one] using
      (pow_padicValNat_dvd : (2 : ℕ) ^ padicValNat 2 (y + 1) ∣ y + 1)
  have hyNoFour : ¬ (2 : ℕ) ^ 2 ∣ y + 1 := by
    intro hd
    have hFact := (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.succ_ne_zero y)).mp hd
    rw [Nat.factorization_def _ Nat.prime_two, hyWeight] at hFact
    omega
  have hyNo11 : ¬ 11 ∣ y + 1 := by
    intro hd
    have hSum : 11 ∣ (11 : ℕ) ^ e + 123 := by
      have hScaled := hd.mul_left 122
      rw [Nat.mul_add, Nat.mul_one, hyRaw] at hScaled
      rwa [show 1 + 11 ^ e + 122 = (11 : ℕ) ^ e + 123 by omega] at hScaled
    have hPow : 11 ∣ (11 : ℕ) ^ e := by
      simpa only [pow_one] using (pow_dvd_pow 11 (show 1 ≤ e by omega))
    exact (by decide : ¬ 11 ∣ (123 : ℕ)) ((Nat.dvd_add_iff_right hPow).mpr hSum)
  have hCoprime : (2 : ℕ).Coprime r :=
    (hrPrime.coprime_iff_not_dvd.mpr fun hd =>
      hrTwo ((Nat.prime_dvd_prime_iff_eq hrPrime Nat.prime_two).mp hd)).symm
  obtain ⟨A, hA⟩ := hCoprime.mul_dvd_of_dvd_of_dvd hyEven hrSupply
  have hAPos : 0 < A := by
    by_contra! hAZ
    simp [Nat.eq_zero_of_le_zero hAZ] at hA
  have hADvd : A ∣ y + 1 := by rw [hA]; exact dvd_mul_left A (2 * r)
  have hANoTwo : ¬ 2 ∣ A := by
    intro hd
    apply hyNoFour
    rw [hA, show 2 * r * A = r * (2 * A) by ac_rfl, pow_two]
    exact (mul_dvd_mul_left 2 hd).trans (dvd_mul_left _ _)
  have hANoEleven : ¬ 11 ∣ A := fun hd => hyNo11 (hd.trans hADvd)
  have hOther {p : ℕ} (hpA : p ∣ A) : p ≠ 2 ∧ p ∉ ({11} : Finset ℕ) := by
    refine ⟨fun heq => hANoTwo (heq ▸ hpA), ?_⟩
    intro hm
    exact hANoEleven ((Finset.mem_singleton.mp hm) ▸ hpA)
  have hSquare : Squarefree A := by
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro p hp hd
    obtain ⟨hp2, hp11⟩ := hOther ((dvd_mul_right p p).trans hd)
    exact hNoSquare p hp hp2 hp11 y hyP (hd.trans hADvd)
  have hRNoA : ¬ r ∣ A := by
    intro hd
    apply hNoSquare r hrPrime hrTwo (hNot11 hrP) y hyP
    rw [hA]
    exact mul_dvd_mul (dvd_mul_left r 2) hd
  have hSupport : A.primeFactors ⊆ C ∪ S := by
    intro p hp
    obtain ⟨hpPrime, hpA, _⟩ := Nat.mem_primeFactors.mp hp
    obtain ⟨hp2, hp11⟩ := hOther hpA
    have hpSucc := hpA.trans hADvd
    have hpP : p ∈ P := hMem p hpPrime hp2 hp11 y hyP hpSucc
    by_cases hpC : p ∈ C
    · exact Finset.mem_union_left _ hpC
    have hpT : p ∈ T := Finset.mem_sdiff.mpr ⟨hpP, hpC⟩
    by_cases hpSize : p ≤ (10 : ℕ) ^ 45
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hpT, hpSize⟩)
    have hpG : p ∈ G := Finset.mem_filter.mpr ⟨hpT, lt_of_not_ge hpSize⟩
    have hpN : p ∈ N := Finset.mem_filter.mpr ⟨hpG,
      fun hd => hNoBinary p hpPrime hp2 hp11 hd y hyP hpSucc,
      fun hd => hNoEleven p hpPrime hp2 hp11 hd y hyP hpSucc⟩
    have hEq : p = r := Finset.mem_singleton.mp (hROnly ▸ hpN)
    exact (hRNoA (hEq ▸ hpA)).elim
  have hSP : S ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hDisjoint : Disjoint C S := Finset.disjoint_left.mpr fun _ hpC hpS =>
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp hpS).1).2 hpC
  have hBound : A ≤ (10 : ℕ) ^ 663 := calc
    _ = ∏ p ∈ A.primeFactors, p := (Nat.prod_primeFactors_of_squarefree hSquare).symm
    _ ≤ ∏ p ∈ C ∪ S, p := Nat.le_of_dvd
      (Finset.prod_pos fun p hp => (hP p (Finset.union_subset hCP hSP hp)).1.pos)
      (Finset.prod_dvd_prod_of_subset _ _ id hSupport)
    _ = (∏ p ∈ C, p) * ∏ p ∈ S, p := Finset.prod_union hDisjoint
    _ ≤ 10 ^ 353 * 10 ^ 310 :=
      Nat.mul_le_mul (core_product_bound hb)
        (core45_near_eighteen_large_and_small h hS hm4 he4 hb hCore hc hcD hCount).2.2.2.1
    _ = _ := (pow_add 10 353 310).symm
  have hEq : 11 ^ e + 123 + 244 * A = (r + 1) * (244 * A) := calc
    _ = 122 * (y + 1) + 244 * A := by rw [Nat.mul_add, Nat.mul_one, hyRaw]; omega
    _ = _ := by rw [hA]; ring
  have hRPow : (2 : ℕ) ^ (m - 1110) ∣ r + 1 :=
    (pow_dvd_pow 2 hrWeight).trans pow_padicValNat_dvd
  exact ⟨A, hAPos, hBound, hEq.symm ▸ hRPow.trans (dvd_mul_right (r + 1) (244 * A))⟩

/-- The minimum binary exponent gives a uniform modulus for the small correction. -/
theorem core45_near_single_nonseed_eleven_cofactor {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
    T.card ≤ 18 → N.card = 1 → E.card = 1 →
      ∃ A : ℕ, 0 < A ∧ A ≤ 10 ^ 663 ∧ 2 ^ 3896 ∣ 11 ^ e + 123 + 244 * A := by
  intro P T G m e N E hCount hN hE
  have hmLo : 5006 ≤ m :=
    (core45_binary_5006_and_half_prime_or_ge_12530018 h hS hm4 he4 hb hCore).1
  obtain ⟨A, hPos, hBound, hDvd⟩ :=
    core45_near_single_nonseed_eleven_cofactor_pow h hS hm4 he4 hb hCore hc hcD hCount hN hE
  exact ⟨A, hPos, hBound, (pow_dvd_pow 2 (show 3896 ≤ m - 1110 by omega)).trans hDvd⟩

#print axioms core45_near_single_nonseed_eleven_cofactor_pow
#print axioms core45_near_single_nonseed_eleven_cofactor

end OMA.Erdos1052Z11NearSingleNonseedElevenCofactor
