import Erdos1052Z11NearFiveSeedTail
import Erdos1052Z11NearFourSeedTail
import Mathlib.Algebra.BigOperators.Associated
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearFiveBlocksRelativeBound

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11HigherBinaryHalfIndices (core45_binary_5006_and_half_prime_or_ge_12530018)
open OMA.Erdos1052Z11NearFiveSeedTail (FiveSeedTail)
open OMA.Erdos1052Z11NearFourSeedTail (NearFourSeedTail)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_mul_le)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private two_pow_dvd_of_binary_weight from Erdos1052Z11LargeNonseedAtFourteen

set_option maxRecDepth 15000
set_option exponentiation.threshold 1600

private theorem mul_floor_lt_list_prod {A : List ℕ} {a L : ℕ}
    (hLarge : ∀ d ∈ A, L < d) (hLen : 2 ≤ A.length) (ha : a ∈ A) :
    a * L < A.prod := by
  have hRest : A.erase a ≠ [] := by
    intro hEmpty
    have hLength := List.length_erase_of_mem ha
    rw [hEmpty, List.length_nil] at hLength
    omega
  obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil _ hRest
  have hRestPos : 0 < (A.erase a).prod :=
    List.prod_pos fun z hz => (hLarge z (List.mem_of_mem_erase hz)).pos
  have hRestLarge := (hLarge d (List.mem_of_mem_erase hd)).trans_le
    (Nat.le_of_dvd hRestPos (List.dvd_prod hd))
  rw [← List.prod_erase ha]
  exact Nat.mul_lt_mul_of_pos_left hRestLarge (hLarge a ha).pos

private theorem eleven_supplier_of_large_nonseed {n b r : ℕ} {U : Finset ℕ} {A B : List ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAProd : A.prod = (2 ^ padicValNat 2 n + 1) / 5)
    (hALarge : ∀ a ∈ A, 10 ^ 751 < a) (hALen : 2 ≤ A.length) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    (∀ p ∈ U, p < 10 ^ 72) → r ∈ T \ U →
    padicValNat 2 n - 1466 ≤ padicValNat 2 (r + 1) →
    (¬ r ∣ 2 ^ padicValNat 2 n + 1) → (¬ r ∣ 1 + 11 ^ n.factorization 11) →
    (∀ q ∈ T.erase r \ U, q ∣ A.prod * B.prod) →
    ∃ q ∈ T.erase r \ U, q ∣ B.prod ∧ r ∣ q + 1 ∧ r + 1 ≤ q := by
  let C := coreWith2179742219647188991 b
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ C
  let m := padicValNat 2 n
  let e := n.factorization 11
  change (∀ p ∈ U, p < 10 ^ 72) → r ∈ T \ U →
    m - 1466 ≤ padicValNat 2 (r + 1) → (¬ r ∣ 2 ^ m + 1) → (¬ r ∣ 1 + 11 ^ e) →
    (∀ q ∈ T.erase r \ U, q ∣ A.prod * B.prod) → _
  intro hShort hr hWeight hrNoX hrNoY hSeed
  obtain ⟨hP, E, _⟩ := balance_of_n_with_core h hS hb hCore
  have hm : 5006 ≤ m :=
    (core45_binary_5006_and_half_prime_or_ge_12530018 h hS hm4 he4 hb hCore).1
  have hrP : r ∈ P := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hr).1).1
  obtain ⟨hrPrime, hrTwo⟩ := hP r hrP
  have hrDiv : r ∣ (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) := by
    rw [E]
    exact (Finset.dvd_prod_of_mem (fun p => p) hrP).mul_left _
  have hrSucc := (hrPrime.dvd_mul.mp hrDiv).resolve_left fun hd =>
    (hrPrime.dvd_mul.mp hd).elim hrNoX hrNoY
  obtain ⟨q, hqP, hSupply⟩ := (hrPrime.prime.dvd_finsetProd_iff (fun p => p + 1)).mp hrSucc
  obtain ⟨hqPrime, hqTwo⟩ := hP q hqP
  have hTwice := two_mul_le hrPrime hrTwo hqPrime hqTwo hSupply
  have hqLo : r + 1 ≤ q := by have hrFloor := hrPrime.two_le; omega
  have hrPow : (2 : ℕ) ^ (m - 1466) ≤ r + 1 :=
    Nat.le_of_dvd (Nat.succ_pos r) (two_pow_dvd_of_binary_weight hWeight)
  have hqPow : (2 : ℕ) ^ (m - 1466) ≤ q := hrPow.trans hqLo
  have hqLarge : (10 : ℕ) ^ 72 < q :=
    ((by decide +kernel : (10 : ℕ) ^ 72 < 2 ^ 240).trans_le
      (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))).trans_le hqPow
  have hCoreSmall : ∀ b ∈ partners, ∀ p ∈ coreWith2179742219647188991 b, p < 10 ^ 72 := by
    decide +kernel
  have hqT : q ∈ T := Finset.mem_sdiff.mpr
    ⟨hqP, fun hqC => (hCoreSmall b hb q hqC).not_ge hqLarge.le⟩
  have hqTail : q ∈ T.erase r \ U := Finset.mem_sdiff.mpr
    ⟨Finset.mem_erase.mpr ⟨by omega, hqT⟩,
      fun hqU => (hShort q hqU).not_ge hqLarge.le⟩
  have hqNoA : ¬ q ∣ A.prod := by
    intro hqA
    obtain ⟨a, ha, hqa⟩ : ∃ a ∈ A, q ∣ a := by
      simpa only [Multiset.mem_coe] using
        hqPrime.prime.exists_mem_multiset_dvd (s := (A : Multiset ℕ))
          (show q ∣ (A : Multiset ℕ).prod from hqA)
    have hqMem := Nat.le_of_dvd (hALarge a ha).pos hqa
    have hBlock : q * 10 ^ 751 < A.prod :=
      (Nat.mul_le_mul_right _ hqMem).trans_lt (mul_floor_lt_list_prod hALarge hALen ha)
    have hAHi : A.prod ≤ (2 : ℕ) ^ m + 1 := by
      rw [hAProd]
      exact Nat.div_le_self _ _
    have hSeedHi : (2 : ℕ) ^ m + 1 ≤ 2 ^ (m + 1) := by
      have hPos := Nat.pow_pos (n := m) Nat.zero_lt_two
      rw [pow_succ]
      omega
    have hLower : (2 : ℕ) ^ (m + 1) ≤ q * 10 ^ 751 := calc
      _ = (2 : ℕ) ^ (m - 1466) * 2 ^ 1467 := by
        rw [← pow_add, show m - 1466 + 1467 = m + 1 by omega]
      _ ≤ _ := Nat.mul_le_mul hqPow (by decide +kernel)
    exact (hBlock.trans_le (hAHi.trans hSeedHi)).not_ge hLower
  exact ⟨q, hqTail, (hqPrime.dvd_mul.mp (hSeed q hqTail)).resolve_left hqNoA,
    hSupply, hqLo⟩

/-- The nonseed prime in a five-block tail has a supplier from the eleven seed. -/
theorem core45_near_five_blocks_eleven_supplier {n b r : ℕ} {U : Finset ℕ} {A B : List ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAProd : A.prod = (2 ^ padicValNat 2 n + 1) / 5)
    (hALarge : ∀ a ∈ A, 10 ^ 751 < a) (hALen : 2 ≤ A.length) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    FiveSeedTail T U (padicValNat 2 n) (n.factorization 11) r A B →
    ∃ q ∈ T.erase r \ U, q ∣ B.prod ∧ r ∣ q + 1 ∧ r + 1 ≤ q := by
  dsimp only
  intro hTail
  exact eleven_supplier_of_large_nonseed h hS hm4 he4 hb hCore hAProd hALarge hALen
    (fun p hp => (hTail.prefix_lt p hp).trans_le (by decide : (10 : ℕ) ^ 39 ≤ 10 ^ 72))
    hTail.nonseed_mem (by have := hTail.nonseed_weight; omega)
    hTail.nonseed_not_binary hTail.nonseed_not_eleven hTail.seed_primes_dvd

/-- The nonseed prime in a four-block tail has a supplier from the eleven seed. -/
theorem core45_near_four_blocks_eleven_supplier {n b r : ℕ} {U : Finset ℕ} {A B : List ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAProd : A.prod = (2 ^ padicValNat 2 n + 1) / 5)
    (hALarge : ∀ a ∈ A, 10 ^ 751 < a) (hALen : 2 ≤ A.length) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    NearFourSeedTail T U (padicValNat 2 n) (n.factorization 11) r A B →
    ∃ q ∈ T.erase r \ U, q ∣ B.prod ∧ r ∣ q + 1 ∧ r + 1 ≤ q := by
  dsimp only
  intro hTail
  exact eleven_supplier_of_large_nonseed h hS hm4 he4 hb hCore hAProd hALarge hALen
    hTail.prefix_lt hTail.nonseed_mem hTail.nonseed_weight
    hTail.nonseed_not_binary hTail.nonseed_not_eleven hTail.seed_primes_dvd

/-- The eleven supplier compares the binary exponent to the eleven exponent. -/
theorem core45_near_five_blocks_relative_bound {n b r : ℕ} {U : Finset ℕ} {A B : List ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAProd : A.prod = (2 ^ padicValNat 2 n + 1) / 5)
    (hBProd : B.prod = (1 + 11 ^ n.factorization 11) / 122)
    (hALarge : ∀ a ∈ A, 10 ^ 751 < a) (hALen : 2 ≤ A.length) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let m := padicValNat 2 n
    let e := n.factorization 11
    FiveSeedTail T U m e r A B → m ≤ 4 * e + 1227 := by
  let m := padicValNat 2 n
  let e := n.factorization 11
  dsimp only
  intro hTail
  obtain ⟨q, _, hqDiv, _, hqLo⟩ :=
    core45_near_five_blocks_eleven_supplier h hS hm4 he4 hb hCore hAProd hALarge hALen hTail
  change e % 4 = 2 at he4
  change B.prod = (1 + 11 ^ e) / 122 at hBProd
  have hBPos : 0 < B.prod := by
    rw [hBProd]
    apply Nat.div_pos_iff.mpr
    exact ⟨by decide, (by decide : 122 ≤ (1 : ℕ) + 11 ^ 2).trans
      (Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) (by omega : 2 ≤ e)) 1)⟩
  have hBHi : B.prod ≤ (1 : ℕ) + 11 ^ e := by
    rw [hBProd]
    exact Nat.div_le_self _ _
  have hElevenHi : (1 : ℕ) + 11 ^ e ≤ 2 ^ (4 * e) := by
    rw [Nat.add_comm 1, pow_mul]
    exact Nat.succ_le_of_lt (Nat.pow_lt_pow_left (by decide) (by omega))
  have hrPow : (2 : ℕ) ^ (m - 1227) ≤ r + 1 :=
    Nat.le_of_dvd (Nat.succ_pos r) (two_pow_dvd_of_binary_weight hTail.nonseed_weight)
  have hPow : (2 : ℕ) ^ (m - 1227) ≤ 2 ^ (4 * e) :=
    hrPow.trans (hqLo.trans ((Nat.le_of_dvd hBPos hqDiv).trans (hBHi.trans hElevenHi)))
  have hExp : m - 1227 ≤ 4 * e := (Nat.pow_le_pow_iff_right Nat.one_lt_two).mp hPow
  change m ≤ 4 * e + 1227
  omega

#print axioms core45_near_four_blocks_eleven_supplier
#print axioms core45_near_five_blocks_eleven_supplier
#print axioms core45_near_five_blocks_relative_bound

end OMA.Erdos1052Z11NearFiveBlocksRelativeBound
