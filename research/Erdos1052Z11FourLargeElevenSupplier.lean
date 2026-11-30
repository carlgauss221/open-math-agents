import Erdos1052Z11SeedRepresentativesAtEighteen
import Erdos1052Z11LargeNonseedAtFourteen
import Erdos1052Z11NearExactTwelveBinarySplit
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FourLargeElevenSupplier

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11SeedRepresentativesAtEighteen (core45_seed_representatives_at_eighteen)
open OMA.Erdos1052Z11HigherBinaryHalfIndices (core45_binary_5006_and_half_prime_or_ge_12530018)
open OMA.Erdos1052Z11NearExactTwelveBinarySplit (binary_seed_two_factor_bounds_with_mod)
open OMA.Erdos1052Z11ExteriorBinaryBudget (binary_weight_of_even_seed)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_mul_le)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private exterior_binary_weight from Erdos1052Z11ExteriorBinaryBudget
open private binary_weight_le_of_bound from Erdos1052Z11LargeNonseedAtFourteen

set_option maxRecDepth 13000
set_option maxHeartbeats 5500000
set_option exponentiation.threshold 512

/-- With exactly the four forced large primes, the eleven-seed representative
is the successor source of the prime that divides neither seed. -/
theorem core45_eleven_supplier_of_four_large {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (he838 : 838 ≤ n.factorization 11) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let S := T \ G
    let m := padicValNat 2 n
    let e := n.factorization 11
    T.card ≤ 18 → G.card ≤ 4 →
    ∃ r ∈ T, ∃ u ∈ T, ∃ v ∈ T, ∃ y ∈ T,
      G = {r, u, v, y} ∧ ([r, u, v, y] : List ℕ).Nodup ∧
      10 ^ 77 < r ∧ (¬ r ∣ 2 ^ m + 1) ∧ (¬ r ∣ 1 + 11 ^ e) ∧
      u ∣ 2 ^ m + 1 ∧ v ∣ 2 ^ m + 1 ∧ y ∣ 1 + 11 ^ e ∧
      10 ^ 47 < u ∧ 10 ^ 47 < v ∧ 10 ^ 47 < y ∧
      S.card ≤ 14 ∧ (∀ p ∈ S, p ≤ 10 ^ 45) ∧
      m ≤ 2468 + padicValNat 2 (r + 1) ∧ r < y ∧ r ∣ y + 1 := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let C := coreWith2179742219647188991 b
  let T := P \ C
  let G := T.filter (fun p => 10 ^ 45 < p)
  let S := T \ G
  let m := padicValNat 2 n
  let e := n.factorization 11
  let w (p : ℕ) := padicValNat 2 (p + 1)
  change T.card ≤ 18 → G.card ≤ 4 → _
  intro hCount hGCount
  obtain ⟨hP, E, hCP⟩ := balance_of_n_with_core h hS hb hCore
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  obtain ⟨r, hr, u, hu, v, hv, y, hy, hDistinct, hrBig, hrNotB, hrNotE,
    huB, hvB, hyE, huBig, hvBig, hyBig⟩ :=
    core45_seed_representatives_at_eighteen h hS hm4 he4 hb hCore hCount
  have hyLarge := hyBig he838
  have h45le47 : (10 : ℕ) ^ 45 ≤ 10 ^ 47 := by decide
  have hrLarge : 10 ^ 45 < r := (by decide : (10 : ℕ) ^ 45 ≤ 10 ^ 77).trans_lt hrBig
  have hGSub : G ⊆ T := Finset.filter_subset _ _
  let U := ([r, u, v, y] : List ℕ).toFinset
  have hUG : U ⊆ G := by
    intro p hp
    simp only [U, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨hr, hrLarge⟩
    · exact Finset.mem_filter.mpr ⟨hu, h45le47.trans_lt huBig⟩
    · exact Finset.mem_filter.mpr ⟨hv, h45le47.trans_lt hvBig⟩
    · exact Finset.mem_filter.mpr ⟨hy, h45le47.trans_lt hyLarge⟩
  have hUCard : U.card = 4 := List.toFinset_card_of_nodup hDistinct
  have hGList : G = U := (Finset.eq_of_subset_of_card_le hUG (by rwa [hUCard])).symm
  have hGCard : G.card = 4 := hGList ▸ hUCard
  have hGSet : G = {r, u, v, y} := by
    rw [hGList]
    ext p
    simp [U]
  have hSCard : S.card ≤ 14 := by
    change (T \ G).card ≤ 14
    rw [Finset.card_sdiff_of_subset hGSub, hGCard]
    exact Nat.sub_le_sub_right hCount 4
  have hSSmall (p : ℕ) (hp : p ∈ S) : p ≤ 10 ^ 45 := by
    obtain ⟨hpT, hpG⟩ := Finset.mem_sdiff.mp hp
    exact le_of_not_gt (fun hpBig => hpG (Finset.mem_filter.mpr ⟨hpT, hpBig⟩))
  have hSeedWeight (p : ℕ) (hp : p ∈ T) (hSeed : p ∣ 2 ^ m + 1 ∨ p ∣ 1 + 11 ^ e) :
      w p = 1 := by
    obtain ⟨hpPrime, hpTwo⟩ := hP p (Finset.mem_sdiff.mp hp).1
    rcases hSeed with hpB | hpE
    · exact binary_weight_of_even_seed hpPrime hpTwo (by omega : m % 2 = 0) hpB
    · exact binary_weight_of_even_seed hpPrime hpTwo (by omega : e % 2 = 0)
        (by simpa only [Nat.add_comm] using hpE)
  have hGWeight : (∑ p ∈ G, w p) = w r + 3 := by
    rw [hGList]
    change (∑ p ∈ ([r, u, v, y] : List ℕ).toFinset, w p) = _
    rw [List.sum_toFinset _ hDistinct]
    simp [hSeedWeight u hu (Or.inl huB), hSeedWeight v hv (Or.inl hvB),
      hSeedWeight y hy (Or.inr hyE)]
  have hSSum : (∑ p ∈ S, w p) ≤ 14 * 149 := calc
    _ ≤ ∑ _p ∈ S, 149 := Finset.sum_le_sum fun p hp =>
      binary_weight_le_of_bound (Nat.lt_succ_of_le (hSSmall p hp)) (by decide +kernel)
    _ = S.card * 149 := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hSCard
  have hTotal : m = (∑ p ∈ T, w p) + 379 := exterior_binary_weight hP E hm4 he4 hb hCP
  rw [← Finset.sum_sdiff (f := w) hGSub, hGWeight] at hTotal
  change m = (∑ p ∈ S, w p) + (w r + 3) + 379 at hTotal
  have hrWeight : m ≤ 2468 + w r := by omega
  have hmLo : 5006 ≤ m :=
    (core45_binary_5006_and_half_prime_or_ge_12530018 h hS hm4 he4 hb hCore).1
  have hrP : r ∈ P := (Finset.mem_sdiff.mp hr).1
  obtain ⟨hrPrime, hrTwo⟩ := hP r hrP
  have hrDvd : r ∣ (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) := by
    rw [E]
    exact (Finset.dvd_prod_of_mem (fun p : ℕ => p) hrP).mul_left _
  have hrSucc := (hrPrime.dvd_mul.mp hrDvd).resolve_left
    (fun hSeeds => (hrPrime.dvd_mul.mp hSeeds).elim hrNotB hrNotE)
  obtain ⟨q, hqP, hqDvd⟩ := (hrPrime.prime.dvd_finsetProd_iff (fun p => p + 1)).mp hrSucc
  obtain ⟨hqPrime, hqTwo⟩ := hP q hqP
  have hqAfter : r + 1 ≤ q := by
    have hTwice := two_mul_le hrPrime hrTwo hqPrime hqTwo hqDvd
    have hrLo := hrPrime.two_le
    omega
  have hqLarge : 10 ^ 45 < q := hrLarge.trans_le ((Nat.le_succ r).trans hqAfter)
  have hCoreBound : ∀ b ∈ partners, ∀ p ∈ coreWith2179742219647188991 b, p < 10 ^ 45 := by
    decide +kernel
  have hqT : q ∈ T := Finset.mem_sdiff.mpr ⟨hqP,
    fun hqC => hqLarge.not_ge (hCoreBound b hb q hqC).le⟩
  have hqG : q ∈ G := Finset.mem_filter.mpr ⟨hqT, hqLarge⟩
  have hqAboveBinary : (2 : ℕ) ^ (m / 2 + 1) < q := by
    have hrPow : (2 : ℕ) ^ (m - 2468) ∣ r + 1 :=
      (pow_dvd_pow 2 (by omega : m - 2468 ≤ w r)).trans pow_padicValNat_dvd
    exact (Nat.pow_lt_pow_right (by decide) (by omega : m / 2 + 1 < m - 2468)).trans_le
      ((Nat.le_of_dvd (Nat.succ_pos r) hrPow).trans hqAfter)
  have hqNotB : ¬ q ∣ 2 ^ m + 1 := by
    intro hDiv
    obtain ⟨A, B, hEq, hALo, hBLo, hAHi, hBHi, _, _⟩ :=
      binary_seed_two_factor_bounds_with_mod hm4 (by omega : 6 ≤ m)
    rw [hEq] at hDiv
    rcases hqPrime.dvd_mul.mp hDiv with hqA | hqB
    · exact hqAboveBinary.not_ge ((Nat.le_of_dvd ((Nat.pow_pos Nat.zero_lt_two).trans_le hALo) hqA).trans hAHi)
    · exact hqAboveBinary.not_ge ((Nat.le_of_dvd ((Nat.pow_pos Nat.zero_lt_two).trans_le hBLo) hqB).trans hBHi)
  have hqy : q = y := by
    rw [hGSet] at hqG
    simp only [Finset.mem_insert, Finset.mem_singleton] at hqG
    rcases hqG with hqr | hqu | hqv | hqy
    · omega
    · exact (hqNotB (hqu ▸ huB)).elim
    · exact (hqNotB (hqv ▸ hvB)).elim
    · exact hqy
  subst q
  exact ⟨r, hr, u, hu, v, hv, y, hy, hGSet, hDistinct, hrBig, hrNotB, hrNotE, huB, hvB, hyE,
    huBig, hvBig, hyLarge, hSCard, hSSmall, hrWeight, hqAfter, hqDvd⟩

#print axioms core45_eleven_supplier_of_four_large

end OMA.Erdos1052Z11FourLargeElevenSupplier
