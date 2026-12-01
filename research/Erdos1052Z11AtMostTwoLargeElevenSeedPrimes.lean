import Erdos1052Z11TwoLargeBinarySophieCofactors
import Erdos1052Z11FiveLargeSupportDistribution
import Erdos1052Z11SixLargeNormalizedElevenChain
import Erdos1052Z11SixLargeBinaryBound
import Erdos1052Z11SeedSuccessorShapeBound
import Erdos1052Z11FourSophieBinaryBlocks
import Erdos1052Z11ThreeLargeElevenResidueChecks
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11AtMostTwoLargeElevenSeedPrimes

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11FiveLargeBinarySupport (core45_binary_support_at_eighteen)
open OMA.Erdos1052Z11FiveLargeSupportDistribution (large_seed_support_partition)
open OMA.Erdos1052Z11HigherBinaryHalfIndices (core45_binary_5006_and_half_prime_or_ge_12530018)
open OMA.Erdos1052Z11NestedSophieDivisibility (sophieMinus sophiePlus)
open OMA.Erdos1052Z11SeedSuccessorShapeBound (core45_seed_successor_shape_bound)
open OMA.Erdos1052Z11SixLargeBinaryBound (core45_m_lt_28406_at_six_large)
open OMA.Erdos1052Z11SixLargeNormalizedElevenChain (core45_six_large_nonseed_weight_budget_1408)
open OMA.Erdos1052Z11SixLargeSmallSupport (core45_small_support_product_at_eighteen)
open OMA.Erdos1052Z11ThreeLargeElevenResidueChecks (sophie_correction_not_dvd_at_190)
open OMA.Erdos1052Z11TwoLargeBinarySophieCofactors
  (core45_two_large_binary_sophie_cofactors_of_product)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private sophie_pair_bounds sophie_product from Erdos1052Z11FourSophieBinaryBlocks
open private supported_eleven from Erdos1052Z11UniqueSource862117

set_option maxRecDepth 16000
set_option maxHeartbeats 6500000
set_option exponentiation.threshold 3200

/-- If the large exterior prime outside both seeds is unique, it is
larger than the successor of every large binary seed divisor. -/
theorem core45_no_large_nonseed_divisor_of_single {n b p : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n ↔ q = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun q => ¬ q ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun q => 10 ^ 45 < q)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let X := (2 ^ m + 1) / 5
    let N := G.filter (fun q => ¬ q ∣ 2 ^ m + 1 ∧ ¬ q ∣ 1 + 11 ^ e)
    T.card ≤ 18 → G.card ≤ 6 → N.card = 1 → p ∈ G.filter (fun q => q ∣ X) →
      ∀ q ∈ N, ¬ q ∣ p + 1 := by
  intro P T G m e X N hCount hG hN hpB q hq hqDiv
  let s := m / 2
  obtain ⟨hP, _, _⟩ := balance_of_n_with_core h hS hb hCore
  have hTP (q : ℕ) (hq : q ∈ T) : q ∈ P := (Finset.mem_sdiff.mp hq).1
  obtain ⟨hpG, hpX⟩ := Finset.mem_filter.mp hpB
  have hpT : p ∈ T := Finset.mem_of_mem_filter _ hpG
  change m % 4 = 2 at hm4
  have hFive : 5 ∣ 2 ^ m + 1 := five_dvd_binary_seed hm4
  have hpRaw : p ∣ 2 ^ m + 1 := hpX.trans (Nat.div_dvd_of_dvd hFive)
  have hmLo : 5006 ≤ m := (core45_binary_5006_and_half_prime_or_ge_12530018 h hS hm4 he4 hb hCore).1
  have hsOdd : Odd s := Nat.odd_iff.mpr (by dsimp only [s]; omega)
  have hsLo : 2503 ≤ s := by dsimp only [s]; omega
  have hmEq : m = 2 * s := by dsimp only [s]; omega
  have hBlocks : 2 ^ m + 1 = sophieMinus s * sophiePlus s := by
    rw [hmEq]
    exact sophie_product hsOdd
  obtain ⟨hMinusLo, hPlusLo, hMinusHi, hPlusHi⟩ := sophie_pair_bounds (by omega : 3 ≤ s)
  have hpHi : p ≤ 2 ^ (s + 1) := by
    have hChoice := (hP p (hTP p hpT)).1.dvd_mul.mp (hBlocks ▸ hpRaw)
    have hPower : 0 < (2 : ℕ) ^ (s - 1) := Nat.pow_pos (by decide)
    exact hChoice.elim
      (fun hDiv => (Nat.le_of_dvd (hPower.trans_le hMinusLo) hDiv).trans hMinusHi)
      (fun hDiv => (Nat.le_of_dvd (hPower.trans_le hPlusLo) hDiv).trans hPlusHi)
  obtain ⟨r, hr⟩ := Finset.card_eq_one.mp hN
  obtain ⟨_, _, _, _, _, hBudget⟩ :=
    core45_six_large_nonseed_weight_budget_1408 h hS hm4 he4 hb hCore hCount hG
  change m ≤ 1408 + ∑ q ∈ N, padicValNat 2 (q + 1) at hBudget
  rw [hr, Finset.sum_singleton] at hBudget
  have hrPow : (2 : ℕ) ^ (s + 2) ≤ r + 1 :=
    Nat.le_of_dvd (Nat.succ_pos r)
      ((pow_dvd_pow 2 (by omega : s + 2 ≤ padicValNat 2 (r + 1))).trans pow_padicValNat_dvd)
  have hpBefore : p + 1 < r := by
    rw [show s + 2 = (s + 1) + 1 by omega, pow_succ] at hrPow
    have hPower : 3 ≤ (2 : ℕ) ^ (s + 1) := (by decide : (3 : ℕ) ≤ 2 ^ 2).trans
      (Nat.pow_le_pow_right (by decide) (by omega))
    omega
  have hqEq := Finset.mem_singleton.mp (hr ▸ hq)
  exact hpBefore.not_ge (hqEq ▸ Nat.le_of_dvd (Nat.succ_pos p) hqDiv)

/-- If no large exterior prime outside both seeds divides a binary
seed divisor's successor, its Sophie factor correction uses only the
available core primes and small exterior primes. -/
theorem core45_sophie_correction_bound_of_no_large_nonseed_divisor {n b p F d : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n ↔ q = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun q => ¬ q ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun q => q ≤ 10 ^ 45)
    let G := T.filter (fun q => 10 ^ 45 < q)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let X := (2 ^ m + 1) / 5
    let Q := T.filter (fun q => q ∣ X)
    let N := G.filter (fun q => ¬ q ∣ 2 ^ m + 1 ∧ ¬ q ∣ 1 + 11 ^ e)
    T.card ≤ 18 → p ∈ G.filter (fun q => q ∣ X) →
      (∀ q ∈ N, ¬ q ∣ p + 1) → F = p * d → d ≤ 5 * (∏ q ∈ S ∩ Q, q) →
        ∃ j : ℕ, 11 ^ j ∣ F + d ∧ F + d ≤ 10 * 11 ^ j * 10 ^ 555 := by
  intro P T S G m e X Q N hCount hpB hNo hF hd
  let U := S \ Q
  obtain ⟨hP, E, _⟩ := balance_of_n_with_core h hS hb hCore
  have hTP (q : ℕ) (hq : q ∈ T) : q ∈ P := (Finset.mem_sdiff.mp hq).1
  obtain ⟨hpG, hpX⟩ := Finset.mem_filter.mp hpB
  have hpT : p ∈ T := Finset.mem_of_mem_filter _ hpG
  have hFive : 5 ∣ 2 ^ m + 1 := five_dvd_binary_seed hm4
  have hpRaw : p ∣ 2 ^ m + 1 := hpX.trans (Nat.div_dvd_of_dvd hFive)
  obtain ⟨_, _, _, hNoB, _, _, _, hNoE⟩ := facts hP (supported_eleven (e := e)) E
  have hFactors (q : ℕ) (hqT : q ∈ T) (hqDiv : q ∣ p + 1) : q ∈ U := by
    have hqP := hTP q hqT
    obtain ⟨hq, hq2⟩ := hP q hqP
    have hq11 : q ∉ ({11} : Finset ℕ) := (Finset.mem_filter.mp hqP).2
    have hqNotBinary : ¬ q ∣ 2 ^ m + 1 :=
      fun hDiv => hNoB q hq hq2 hq11 hDiv p (hTP p hpT) hqDiv
    have hqNotEleven : ¬ q ∣ 1 + 11 ^ e :=
      fun hDiv => hNoE q hq hq2 hq11 hDiv p (hTP p hpT) hqDiv
    have hqSmall : q ≤ 10 ^ 45 := by
      by_contra! hqLarge
      have hqN : q ∈ N := Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨hqT, hqLarge⟩, hqNotBinary, hqNotEleven⟩
      exact hNo q hqN hqDiv
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hqT, hqSmall⟩, ?_⟩
    exact fun hqQ => hqNotBinary ((Finset.mem_filter.mp hqQ).2.trans (Nat.div_dvd_of_dvd hFive))
  have hUT : U ⊆ T := Finset.sdiff_subset.trans (Finset.filter_subset _ _)
  have hpOut : p ∉ U := fun hpU =>
    (Finset.mem_filter.mp hpG).2.not_ge (Finset.mem_filter.mp (Finset.mem_sdiff.mp hpU).1).2
  obtain ⟨j, hjDvd, hSize⟩ := core45_seed_successor_shape_bound h hS hm4 he4 hb hCore
    hpT (Or.inl hpRaw) hUT hpOut hFactors
  have hSProd : (∏ q ∈ S, q) ≤ 10 ^ 361 :=
    (core45_small_support_product_at_eighteen h hS hm4 he4 hb hCore hCount).2
  have hJoint : d * (∏ q ∈ U, q) ≤ 5 * 10 ^ 361 := calc
    _ ≤ (5 * ∏ q ∈ S ∩ Q, q) * (∏ q ∈ U, q) := Nat.mul_le_mul_right _ hd
    _ = 5 * ((∏ q ∈ S ∩ Q, q) * ∏ q ∈ U, q) := Nat.mul_assoc _ _ _
    _ = 5 * (∏ q ∈ S, q) := by
      dsimp only [U]
      rw [Finset.prod_inter_mul_prod_sdiff S Q (fun q : ℕ => q)]
    _ ≤ _ := Nat.mul_le_mul_left _ hSProd
  have hEq : F + d = d * (p + 1) := by rw [hF, Nat.mul_add, mul_one, Nat.mul_comm d p]
  refine ⟨j, hEq.symm ▸ dvd_mul_of_dvd_right hjDvd d, ?_⟩
  calc
    F + d = d * (p + 1) := hEq
    _ ≤ d * (2 * 11 ^ j * (10 ^ 194 * ∏ q ∈ U, q)) := Nat.mul_le_mul_left d hSize
    _ = (2 * 11 ^ j * 10 ^ 194) * (d * ∏ q ∈ U, q) := by ac_rfl
    _ ≤ (2 * 11 ^ j * 10 ^ 194) * (5 * 10 ^ 361) := Nat.mul_le_mul_left _ hJoint
    _ = (2 * 5) * 11 ^ j * (10 ^ 194 * 10 ^ 361) := by ac_rfl
    _ = _ := by rw [← pow_add]

/-- When the only large exterior prime outside both seeds is too large to
divide a binary seed divisor's successor, the correction for its raw
Sophie factor is bounded by the available core and small primes. -/
theorem core45_sophie_correction_bound_of_single_large_nonseed {n b p F d : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n ↔ q = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun q => ¬ q ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun q => q ≤ 10 ^ 45)
    let G := T.filter (fun q => 10 ^ 45 < q)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let X := (2 ^ m + 1) / 5
    let Q := T.filter (fun q => q ∣ X)
    let N := G.filter (fun q => ¬ q ∣ 2 ^ m + 1 ∧ ¬ q ∣ 1 + 11 ^ e)
    T.card ≤ 18 → G.card ≤ 6 → N.card = 1 → p ∈ G.filter (fun q => q ∣ X) →
      F = p * d → d ≤ 5 * (∏ q ∈ S ∩ Q, q) →
        ∃ j : ℕ, 11 ^ j ∣ F + d ∧ F + d ≤ 10 * 11 ^ j * 10 ^ 555 := by
  intro P T S G m e X Q N hCount hG hN hpB hF hd
  exact core45_sophie_correction_bound_of_no_large_nonseed_divisor
    h hS hm4 he4 hb hCore hCount hpB
      (core45_no_large_nonseed_divisor_of_single h hS hm4 he4 hb hCore hCount hG hN hpB) hF hd

private theorem eleven_190_dvd_of_sophie_correction_bound {F d j : ℕ}
    (hFLo : (2 : ℕ) ^ 2502 ≤ F) (hDvd : 11 ^ j ∣ F + d)
    (hBound : F + d ≤ 10 * 11 ^ j * 10 ^ 555) : 11 ^ 190 ∣ F + d := by
  have hj : 190 ≤ j := by
    by_contra! hjLow
    have hPower : (11 : ℕ) ^ j ≤ 11 ^ 189 := Nat.pow_le_pow_right (by decide) (by omega)
    have hBound' := hBound.trans (Nat.mul_le_mul_right (10 ^ 555) (Nat.mul_le_mul_left 10 hPower))
    have hNumeric : 10 * (11 : ℕ) ^ 189 * 10 ^ 555 < 2 ^ 2502 := by decide +kernel
    exact hNumeric.not_ge ((hFLo.trans (Nat.le_add_right F d)).trans hBound')
  exact (pow_dvd_pow _ hj).trans hDvd

/-- With exactly two large binary seed divisors, at least one has a
large exterior prime outside both seeds dividing its successor. -/
theorem core45_two_large_binary_has_nonseed_successor_divisor {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n ↔ q = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun q => ¬ q ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun q => 10 ^ 45 < q)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let X := (2 ^ m + 1) / 5
    let N := G.filter (fun q => ¬ q ∣ 2 ^ m + 1 ∧ ¬ q ∣ 1 + 11 ^ e)
    let B := G.filter (fun q => q ∣ X)
    T.card ≤ 18 → G.card ≤ 6 → B.card = 2 → ∃ p ∈ B, ∃ q ∈ N, q ∣ p + 1 := by
  intro P T G m e X N B hCount hG hBCard
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let s := m / 2
  let Q := T.filter (fun p => p ∣ X)
  by_contra hNone
  have hNo (p : ℕ) (hp : p ∈ B) (q : ℕ) (hq : q ∈ N) : ¬ q ∣ p + 1 :=
    fun hDiv => hNone ⟨p, hp, q, hq, hDiv⟩
  obtain ⟨hP, _, _⟩ := balance_of_n_with_core h hS hb hCore
  have hTPrime (p : ℕ) (hp : p ∈ T) : p.Prime := (hP p (Finset.mem_sdiff.mp hp).1).1
  have hST : S ⊆ T := Finset.filter_subset _ _
  have hGPrime (p : ℕ) (hp : p ∈ G) : p.Prime := hTPrime p (Finset.mem_of_mem_filter _ hp)
  have hSProd : (∏ p ∈ S, p) ≤ 10 ^ 361 :=
    (core45_small_support_product_at_eighteen h hS hm4 he4 hb hCore hCount).2
  obtain ⟨u, v, du, dv, hBSet, _, hduPos, _, hdvPos, _, hMinus, hPlus, hProduct⟩ :=
    core45_two_large_binary_sophie_cofactors_of_product h hS hm4 he4 hb hCore
      (by decide +kernel : (10 : ℕ) ^ 361 ≤ 10 ^ 442) hSProd hBCard
  change sophieMinus s = u * du at hMinus
  change sophiePlus s = v * dv at hPlus
  change 2 ^ m + 1 = 5 * (∏ p ∈ S ∩ Q, p) * (u * v) at hProduct
  change B = {u, v} at hBSet
  have hu : u ∈ B := by rw [hBSet]; exact Finset.mem_insert_self _ _
  have hv : v ∈ B := by
    rw [hBSet]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hBPos (p : ℕ) (hp : p ∈ B) : 0 < p := (hGPrime p (Finset.mem_of_mem_filter _ hp)).pos
  have hmLo : 5006 ≤ m := (core45_binary_5006_and_half_prime_or_ge_12530018 h hS hm4 he4 hb hCore).1
  have hmHi : m < 28406 := core45_m_lt_28406_at_six_large h hS hm4 he4 hb hCore hCount hG
  change m % 4 = 2 at hm4
  have hsOdd : Odd s := Nat.odd_iff.mpr (by dsimp only [s]; omega)
  have hsLo : 2503 ≤ s := by dsimp only [s]; omega
  have hsHi : s ≤ 14202 := by dsimp only [s]; omega
  have hmEq : m = 2 * s := by dsimp only [s]; omega
  have hCofactors : du * dv = 5 * (∏ p ∈ S ∩ Q, p) := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (hBPos u hu) (hBPos v hv))
    calc
      (u * v) * (du * dv) = sophieMinus s * sophiePlus s := by rw [hMinus, hPlus]; ac_rfl
      _ = 2 ^ m + 1 := by rw [hmEq]; exact (sophie_product hsOdd).symm
      _ = _ := by rw [hProduct]; ac_rfl
  have hSPos : 0 < ∏ p ∈ S, p := Finset.prod_pos fun p hp => (hTPrime p (hST hp)).pos
  have hCofactorsHi : du * dv ≤ 5 * 10 ^ 361 := by
    rw [hCofactors]
    have hInt := Finset.prod_dvd_prod_of_subset (S ∩ Q) S id Finset.inter_subset_left
    exact Nat.mul_le_mul_left _ ((Nat.le_of_dvd hSPos hInt).trans hSProd)
  have hCorrection {p F d : ℕ} (hpB : p ∈ B) (hFLo : (2 : ℕ) ^ 2502 ≤ F)
      (hF : F = p * d) (hdProd : d ≤ du * dv) : 11 ^ 190 ∣ F + d := by
    obtain ⟨j, hDvd, hBound⟩ := core45_sophie_correction_bound_of_no_large_nonseed_divisor
      h hS hm4 he4 hb hCore hCount hpB (hNo p hpB) hF (hdProd.trans hCofactors.le)
    exact eleven_190_dvd_of_sophie_correction_bound hFLo hDvd hBound
  obtain ⟨hMinusLo, hPlusLo, _, _⟩ := sophie_pair_bounds (by omega : 3 ≤ s)
  have hFloor : (2 : ℕ) ^ 2502 ≤ 2 ^ (s - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  by_cases hduCap : du ≤ 10 ^ 181
  · exact (sophie_correction_not_dvd_at_190 hsOdd hsLo hsHi hduPos hduCap).1
      (hCorrection hu (hFloor.trans hMinusLo) hMinus (Nat.le_mul_of_pos_right _ hdvPos))
  · have hdvCap : dv ≤ 10 ^ 181 := by
      by_contra! hdvLarge
      have hBig := Nat.mul_le_mul (Nat.le_of_lt (lt_of_not_ge hduCap)) (Nat.le_of_lt hdvLarge)
      exact (by decide +kernel : 5 * (10 : ℕ) ^ 361 < 10 ^ 181 * 10 ^ 181).not_ge
        (hBig.trans hCofactorsHi)
    exact (sophie_correction_not_dvd_at_190 hsOdd hsLo hsHi hdvPos hdvCap).2
      (hCorrection hv (hFloor.trans hPlusLo) hPlus (Nat.le_mul_of_pos_left _ hduPos))

/-- With a single large exterior prime outside both seeds, there cannot be
three large divisors of the normalized eleven seed. -/
theorem core45_single_nonseed_has_at_most_two_large_eleven_primes {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let Y := (1 + 11 ^ e) / 122
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 18 → G.card ≤ 6 → N.card = 1 → (G.filter (fun p => p ∣ Y)).card < 3 := by
  intro P T G m e Y N hCount hG hN
  let X := (2 ^ m + 1) / 5
  let Q := T.filter (fun p => p ∣ X)
  let B := G.filter (fun p => p ∣ X)
  let GY := G.filter (fun p => p ∣ Y)
  change GY.card < 3
  by_contra! hYCard
  obtain ⟨hP, _, _⟩ := balance_of_n_with_core h hS hb hCore
  have hTP (p : ℕ) (hp : p ∈ T) : p ∈ P := (Finset.mem_sdiff.mp hp).1
  have hTPrime (p : ℕ) (hp : p ∈ T) : p.Prime := (hP p (hTP p hp)).1
  have hGT : G ⊆ T := Finset.filter_subset _ _
  have hGPrime (p : ℕ) (hp : p ∈ G) : p.Prime := hTPrime p (hGT hp)
  have hGSize (p : ℕ) (hp : p ∈ G) : 122 < p :=
    (by decide : (122 : ℕ) ≤ 10 ^ 45).trans_lt (Finset.mem_filter.mp hp).2
  have hCoprime := (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).2
  obtain ⟨hCover, hBinaryEleven, hBinaryFree, hElevenFree⟩ :
      G = (B ∪ GY) ∪ N ∧ Disjoint B GY ∧ Disjoint B N ∧ Disjoint GY N :=
    large_seed_support_partition hGPrime hGSize hm4 he4 hCoprime
  have hSum : B.card + GY.card + N.card = G.card := by
    rw [hCover, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hBinaryFree, hElevenFree⟩),
      Finset.card_union_of_disjoint hBinaryEleven]
  have hBMin : 2 ≤ B.card := by
    have hEq : B = Q.filter (fun p => 10 ^ 45 < p) := by
      ext p
      simp only [B, G, Q, Finset.mem_filter]
      tauto
    rw [hEq]
    exact (core45_binary_support_at_eighteen h hS hm4 he4 hb hCore hCount).2
  have hBCard : B.card = 2 := by omega
  obtain ⟨p, hp, q, hq, hDvd⟩ :=
    core45_two_large_binary_has_nonseed_successor_divisor h hS hm4 he4 hb hCore hCount hG hBCard
  exact core45_no_large_nonseed_divisor_of_single h hS hm4 he4 hb hCore hCount hG hN hp q hq hDvd

#print axioms core45_no_large_nonseed_divisor_of_single
#print axioms core45_sophie_correction_bound_of_no_large_nonseed_divisor
#print axioms core45_sophie_correction_bound_of_single_large_nonseed
#print axioms core45_two_large_binary_has_nonseed_successor_divisor
#print axioms core45_single_nonseed_has_at_most_two_large_eleven_primes

end OMA.Erdos1052Z11AtMostTwoLargeElevenSeedPrimes
