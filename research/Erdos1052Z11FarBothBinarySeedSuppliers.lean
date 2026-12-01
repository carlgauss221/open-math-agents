import Erdos1052Z11FarBinarySuccessorResidues52109
import Erdos1052Z11FarSevenLargeBinaryBound
import Erdos1052Z11FarEighteenDenominatorModel
import Erdos1052Z11SeedSuccessorShapeBound
import Erdos1052Z11FiveLargeBinarySupport
import Erdos1052Z11ElevenSquareSeedBlocks
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarBothBinarySeedSuppliers

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarBinarySuccessorResidues52109
  (raw_sophie_block_successor_obstruction_scaled_52109 raw_sophie_block_successor_weight_le_69_52109)
open OMA.Erdos1052Z11FarSevenLargeBinaryBound (core45_far_m_lt_104218_at_seven_large)
open OMA.Erdos1052Z11FarEighteenDenominatorModel (core45_far_eleven_small_product)
open OMA.Erdos1052Z11HigherBinaryHalfIndices (core45_binary_5006_and_half_prime_or_ge_12530018)
open OMA.Erdos1052Z11ElevenSquareSeedBlocks (normalized_sophie_binary_blocks)
open OMA.Erdos1052Z11NestedSophieDivisibility (sophieMinus sophiePlus)
open OMA.Erdos1052Z11SeedSuccessorShapeBound (core45_seed_successor_shape_bound)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11ExteriorSeedQuotients (coprime_of_mul_dvd_prime_product)
open OMA.Erdos1052Z11FiveLargeBinarySupport (prime_divisor_filter_product_eq)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private supported_eleven from Erdos1052Z11UniqueSource862117

set_option maxRecDepth 18000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 5000

private theorem far_binary_successor_weight_and_supplier {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    let K := S.filter (fun p => p ∣ 2 ^ m + 1 ∨ p ∣ 1 + 11 ^ e)
    T.card ≤ 18 → (∏ p ∈ K, p) ≤ 10 ^ 68 → B.card = 2 →
      ∀ p ∈ B, padicValNat 11 (p + 1) ≤ 69 ∧ ∃ q ∈ N, q ∣ p + 1 := by
  intro P T S G m e B N K hCount hK hB
  let X := (2 ^ m + 1) / 5
  let Y := (1 + 11 ^ e) / 122
  let s := m / 2
  let small (Z : ℕ) := S.filter (fun p => p ∣ Z)
  let large (Z : ℕ) := G.filter (fun p => p ∣ Z)
  have hmEq : m = 2 * s := by change m % 4 = 2 at hm4; dsimp only [s]; omega
  have hsOdd : Odd s := Nat.odd_iff.mpr (by change m % 4 = 2 at hm4; omega)
  have hmLo := (core45_binary_5006_and_half_prime_or_ge_12530018 h hS hm4 he4 hb hCore).1
  have hsLo : 2503 ≤ s := by change 5006 ≤ m at hmLo; omega
  have hsHi : s < 52109 := by
    have hmHi := core45_far_m_lt_104218_at_seven_large h hS hm4 he4 hb hCore hAbsent hCount
    change m < 104218 at hmHi
    omega
  obtain ⟨A, D, hFactor, hALo, hDLo, _, _, hAMinus, hDPlus⟩ :=
    normalized_sophie_binary_blocks hsOdd hsLo
  have hXFactor : X = A * D := by dsimp only [X]; rw [hmEq]; exact hFactor
  have hPowLo : (5 : ℕ) * 10 ^ 284 < 2 ^ (s - 1) :=
    (by decide +kernel : (5 : ℕ) * 10 ^ 284 < 2 ^ 2502).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega))
  have hABig := Nat.lt_of_mul_lt_mul_left (hPowLo.trans_le hALo)
  have hDBig := Nat.lt_of_mul_lt_mul_left (hPowLo.trans_le hDLo)
  obtain ⟨hP, hBalance, _⟩ := balance_of_n_with_core h hS hb hCore
  have hPrimeT (p : ℕ) (hp : p ∈ T) : p.Prime := (hP p (Finset.mem_sdiff.mp hp).1).1
  have hPrimeS (p : ℕ) (hp : p ∈ S) : p.Prime := hPrimeT p (Finset.mem_of_mem_filter _ hp)
  have hSProduct : (∏ p ∈ S, p) ≤ 10 ^ 284 :=
    core45_far_eleven_small_product h hS hm4 he4 hb hCore hAbsent hCount
  have hXT : X ∣ ∏ p ∈ T, p :=
    (dvd_mul_right X Y).trans (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).1
  have hAX : A ∣ X := by rw [hXFactor]; exact dvd_mul_right A D
  have hDX : D ∣ X := by rw [hXFactor]; exact dvd_mul_left D A
  have hCoprime : A.Coprime D := by
    apply coprime_of_mul_dvd_prime_product hPrimeT
    rw [← hXFactor]
    exact hXT
  have hBlockProd (Z : ℕ) (hZX : Z ∣ X) :
      (∏ p ∈ small Z, p) * (∏ p ∈ large Z, p) = Z := by
    let Q := T.filter (fun p => p ∣ Z)
    have hFirst : small Z = Q.filter (fun p => p ≤ 10 ^ 45) := by
      dsimp only [small, S, Q]
      rw [Finset.filter_comm]
    have hSecond : large Z = Q.filter (fun p => ¬ p ≤ 10 ^ 45) := by
      dsimp only [large, G, Q]
      rw [Finset.filter_comm]
      simp only [not_le]
    rw [hFirst, hSecond, Finset.prod_filter_mul_prod_filter_not]
    exact prime_divisor_filter_product_eq hPrimeT (hZX.trans hXT)
  have hLargePos (Z : ℕ) (hZX : Z ∣ X) (hZBig : 10 ^ 284 < Z) : 0 < (large Z).card := by
    by_contra! hEmpty
    have hSet : large Z = ∅ := Finset.card_eq_zero.mp (by omega)
    have hEquation := hBlockProd Z hZX
    rw [hSet, Finset.prod_empty, mul_one] at hEquation
    have hProduct : (∏ p ∈ small Z, p) ≤ ∏ p ∈ S, p :=
      Finset.prod_le_prod_of_subset_of_one_le' (Finset.filter_subset _ _)
        (fun p hp _ => (hPrimeS p hp).pos)
    rw [hEquation] at hProduct
    exact hZBig.not_ge (hProduct.trans hSProduct)
  have hDisjoint : Disjoint (large A) (large D) := by
    apply Finset.disjoint_left.mpr
    intro p hpA hpD
    obtain ⟨hpG, hpDvdA⟩ := Finset.mem_filter.mp hpA
    have hpDvdD := (Finset.mem_filter.mp hpD).2
    exact (hPrimeT p (Finset.mem_of_mem_filter _ hpG)).not_dvd_one
      (hCoprime.gcd_eq_one ▸ Nat.dvd_gcd hpDvdA hpDvdD)
  have hBUnion : B = large A ∪ large D := by
    ext p
    constructor
    · intro hp
      obtain ⟨hpG, hpX⟩ := Finset.mem_filter.mp hp
      have hpPrime := hPrimeT p (Finset.mem_of_mem_filter _ hpG)
      change p ∣ X at hpX
      rw [hXFactor] at hpX
      rcases hpPrime.dvd_mul.mp hpX with hpA | hpD
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpG, hpA⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hpG, hpD⟩)
    · intro hp
      rcases Finset.mem_union.mp hp with hpA | hpD
      · obtain ⟨hpG, hpDiv⟩ := Finset.mem_filter.mp hpA
        exact Finset.mem_filter.mpr ⟨hpG, hpDiv.trans hAX⟩
      · obtain ⟨hpG, hpDiv⟩ := Finset.mem_filter.mp hpD
        exact Finset.mem_filter.mpr ⟨hpG, hpDiv.trans hDX⟩
  have hTotal : (large A).card + (large D).card = 2 := by
    rw [← Finset.card_union_of_disjoint hDisjoint, ← hBUnion]
    exact hB
  have h1A := hLargePos A hAX hABig
  have h1D := hLargePos D hDX hDBig
  have hACard : (large A).card = 1 := by omega
  have hDCard : (large D).card = 1 := by omega
  have h5 : 5 ∣ 2 ^ m + 1 := five_dvd_binary_seed hm4
  obtain ⟨_, _, _, hNoB, _, _, _, hNoE⟩ := facts hP (supported_eleven (e := e)) hBalance
  have hSupplies {Z F d p : ℕ} (hZX : Z ∣ X)
      (hF : F = sophieMinus s ∨ F = sophiePlus s)
      (hdPos : 0 < d) (hdCap : d ≤ 5) (hRaw : F = d * Z)
      (hp : p ∈ large Z) (hCard : (large Z).card = 1) :
      padicValNat 11 (p + 1) ≤ 69 ∧ ∃ q ∈ N, q ∣ p + 1 := by
    obtain ⟨hpG, hpZ⟩ := Finset.mem_filter.mp hp
    have hpT : p ∈ T := Finset.mem_of_mem_filter _ hpG
    have hpP := (Finset.mem_sdiff.mp hpT).1
    have hpRaw := (hpZ.trans hZX).trans (Nat.div_dvd_of_dvd h5)
    obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hCard
    have hpEq := Finset.mem_singleton.mp (hq ▸ hp)
    have hSingle : large Z = {p} := by rw [hpEq]; exact hq
    let U := S \ small Z
    let x := ∏ q ∈ small Z, q
    have hSmallSub : small Z ⊆ S := Finset.filter_subset _ _
    have hUS : U ⊆ S := Finset.sdiff_subset
    have hUT : U ⊆ T := hUS.trans (Finset.filter_subset _ _)
    have hpU : p ∉ U := fun hpU =>
      (Finset.mem_filter.mp hpG).2.not_ge (Finset.mem_filter.mp (hUS hpU)).2
    have hxPos : 0 < x := Finset.prod_pos fun q hq => (hPrimeS q (hSmallSub hq)).pos
    have hxSub : small Z ⊆ K := by
      intro q hq
      obtain ⟨hqS, hqZ⟩ := Finset.mem_filter.mp hq
      exact Finset.mem_filter.mpr ⟨hqS, Or.inl ((hqZ.trans hZX).trans (Nat.div_dvd_of_dvd h5))⟩
    have hxCap : x ≤ 10 ^ 68 :=
      (Finset.prod_le_prod_of_subset_of_one_le' hxSub
        (fun q hq _ => (hPrimeS q (Finset.mem_filter.mp hq).1).pos)).trans hK
    have hBlock := hBlockProd Z hZX
    rw [hSingle, Finset.prod_singleton] at hBlock
    have hFactor' : F = d * x * p := by rw [hRaw, ← hBlock, mul_assoc]
    refine ⟨raw_sophie_block_successor_weight_le_69_52109
      hsOdd hsLo hsHi hF hFactor' hdPos hdCap hxPos hxCap, ?_⟩
    by_contra! hNone
    have hFactors (r : ℕ) (hrT : r ∈ T) (hrDvd : r ∣ p + 1) : r ∈ U := by
      have hrP := (Finset.mem_sdiff.mp hrT).1
      obtain ⟨hrPrime, hrTwo⟩ := hP r hrP
      have hr11 := (Finset.mem_filter.mp hrP).2
      have hrNotBinary : ¬ r ∣ 2 ^ m + 1 :=
        fun hDvd => hNoB r hrPrime hrTwo hr11 hDvd p hpP hrDvd
      have hrNotEleven : ¬ r ∣ 1 + 11 ^ e :=
        fun hDvd => hNoE r hrPrime hrTwo hr11 hDvd p hpP hrDvd
      have hrSmall : r ∈ S := Finset.mem_filter.mpr ⟨hrT, by
        by_contra! hrLarge
        exact hNone r (Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨hrT, hrLarge⟩, hrNotBinary, hrNotEleven⟩) hrDvd⟩
      exact Finset.mem_sdiff.mpr ⟨hrSmall, fun hr => hrNotBinary
        (((Finset.mem_filter.mp hr).2.trans hZX).trans (Nat.div_dvd_of_dvd h5))⟩
    obtain ⟨j, hjDvd, hjBound⟩ :=
      core45_seed_successor_shape_bound h hS hm4 he4 hb hCore hpT (Or.inl hpRaw) hUT hpU hFactors
    have hProduct : x * (∏ q ∈ U, q) = ∏ q ∈ S, q := by
      dsimp only [x, U]
      rw [mul_comm, Finset.prod_sdiff hSmallSub]
    have hBound : x * (p + 1) ≤ 2 * 11 ^ j * 10 ^ 478 := calc
      _ ≤ x * (2 * 11 ^ j * (10 ^ 194 * ∏ q ∈ U, q)) := Nat.mul_le_mul_left _ hjBound
      _ = 2 * 11 ^ j * (10 ^ 194 * (x * (∏ q ∈ U, q))) := by ac_rfl
      _ ≤ 2 * 11 ^ j * (10 ^ 194 * 10 ^ 284) := by
        rw [hProduct]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hSProduct)
      _ = _ := by rw [← pow_add]
    exact raw_sophie_block_successor_obstruction_scaled_52109
      hsOdd hsLo hsHi hF hFactor' hdPos hdCap hxPos hxCap hjDvd hBound
  intro p hp
  rw [hBUnion] at hp
  rcases Finset.mem_union.mp hp with hpA | hpD
  · obtain ⟨d, hdCap, hdPos, hdEq⟩ := hAMinus
    exact hSupplies hAX (Or.inl rfl) hdPos hdCap hdEq hpA hACard
  · obtain ⟨d, hdCap, hdPos, hdEq⟩ := hDPlus
    exact hSupplies hDX (Or.inr rfl) hdPos hdCap hdEq hpD hDCard

/-- With two large binary seed primes and the small seed product bound,
each of those primes has a large nonseed dividing its successor. -/
theorem core45_far_both_binary_seed_primes_supply_of_small_seed_product {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    let K := S.filter (fun p => p ∣ 2 ^ m + 1 ∨ p ∣ 1 + 11 ^ e)
    T.card ≤ 18 → (∏ p ∈ K, p) ≤ 10 ^ 68 → B.card = 2 →
      ∀ p ∈ B, ∃ q ∈ N, q ∣ p + 1 := by
  intro P T S G m e B N K hCount hK hB p hp
  exact (far_binary_successor_weight_and_supplier h hS hm4 he4 hb hCore hAbsent hCount hK hB p hp).2

/-- In the far two-binary-seed configuration, each large binary seed
prime has successor valuation at most 69 at eleven. -/
theorem core45_far_binary_successor_weight_le_69 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
    let K := S.filter (fun p => p ∣ 2 ^ m + 1 ∨ p ∣ 1 + 11 ^ e)
    T.card ≤ 18 → (∏ p ∈ K, p) ≤ 10 ^ 68 → B.card = 2 →
      ∀ p ∈ B, padicValNat 11 (p + 1) ≤ 69 := by
  intro P T S G m e B K hCount hK hB p hp
  exact (far_binary_successor_weight_and_supplier h hS hm4 he4 hb hCore hAbsent hCount hK hB p hp).1

/-- The two binary seed primes must use two distinct large nonseeds. -/
theorem core45_far_two_large_nonseeds_of_two_large_binary {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    let K := S.filter (fun p => p ∣ 2 ^ m + 1 ∨ p ∣ 1 + 11 ^ e)
    T.card ≤ 18 → (∏ p ∈ K, p) ≤ 10 ^ 68 → B.card = 2 → 2 ≤ N.card := by
  intro P T S G m e B N K hCount hK hB
  have hCover := core45_far_both_binary_seed_primes_supply_of_small_seed_product
    h hS hm4 he4 hb hCore hAbsent hCount hK hB
  obtain ⟨p, q, hpq, hPair⟩ := Finset.card_eq_two.mp hB
  have hpB : p ∈ B := hPair.symm ▸ Finset.mem_insert_self _ _
  have hqB : q ∈ B := hPair.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  obtain ⟨r, hrN, hrDvd⟩ := hCover p hpB
  obtain ⟨t, htN, htDvd⟩ := hCover q hqB
  obtain ⟨hP, hBalance, _⟩ := balance_of_n_with_core h hS hb hCore
  obtain ⟨_, _, hUnique, _, _, _, _, _⟩ := facts hP (supported_eleven (e := e)) hBalance
  have hGP : G ⊆ P := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hrP := hGP (Finset.mem_of_mem_filter _ hrN)
  have hrNe : r ≠ t := by
    intro hrEq
    subst t
    apply hpq
    exact hUnique r (hP r hrP).1 (hP r hrP).2 (Finset.mem_filter.mp hrP).2
      p (hGP (Finset.mem_of_mem_filter _ hpB)) q (hGP (Finset.mem_of_mem_filter _ hqB))
      hrDvd htDvd
  have hRT : ({r, t} : Finset ℕ) ⊆ N :=
    Finset.insert_subset hrN (Finset.singleton_subset_iff.mpr htN)
  rw [← Finset.card_pair hrNe]
  exact Finset.card_le_card hRT

#print axioms core45_far_binary_successor_weight_le_69
#print axioms core45_far_both_binary_seed_primes_supply_of_small_seed_product
#print axioms core45_far_two_large_nonseeds_of_two_large_binary

end OMA.Erdos1052Z11FarBothBinarySeedSuppliers
