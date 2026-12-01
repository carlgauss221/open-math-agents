import Erdos1052Z11FarBothBinarySeedSuppliers
import Erdos1052Z11FarSmallSeedSupport
import Erdos1052Z11TwoLargeBinarySophieCofactors
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarBinarySupplyOutsidePrefix

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarBothBinarySeedSuppliers (core45_far_binary_successor_weight_le_69)
open OMA.Erdos1052Z11FarEighteenDenominatorModel (core45_far_eleven_small_product)
open OMA.Erdos1052Z11FarSmallSeedSupport (core45_far_small_seed_support_le_two)
open OMA.Erdos1052Z11SeedSuccessorShapeBound (core45_seed_successor_shape_bound)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private core45_sophie_large_blocks from Erdos1052Z11TwoLargeBinarySophieCofactors
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private supported_eleven from Erdos1052Z11UniqueSource862117

set_option maxRecDepth 18000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 16000

/-- The two binary seed divisors cannot have all of their large successor
factors in a prefix with product at most `10 ^ 3374`. -/
theorem core45_far_two_binary_supply_outside_prefix {n b : ℕ} {U : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
    T.card ≤ 18 → 15500 ≤ m → B.card = 2 → U ⊆ G → (∏ p ∈ U, p) ≤ 10 ^ 3374 →
      ∃ p ∈ B, ∃ q ∈ G \ U, q ∣ p + 1 := by
  intro P T G m B hCount hm hB hUG hUProd
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let X := (2 ^ m + 1) / 5
  let e := n.factorization 11
  let Q := T.filter (fun p => p ∣ X)
  let K := S.filter (fun p => p ∣ 2 ^ m + 1 ∨ p ∣ 1 + 11 ^ e)
  let A := S ∪ U
  let Adiv (p : ℕ) := A.filter (fun q => q ∣ p + 1)
  let H := (2 : ℕ) * 11 ^ 69 * 10 ^ 194
  by_contra hNone
  have hAll (p : ℕ) (hp : p ∈ B) (q : ℕ) (hq : q ∈ G) (hd : q ∣ p + 1) : q ∈ U := by
    by_contra hNotU
    exact hNone ⟨p, hp, q, Finset.mem_sdiff.mpr ⟨hq, hNotU⟩, hd⟩
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  obtain ⟨hPrimeP, hBalance, _⟩ := balance_of_n_with_core h hS hb hCore
  obtain ⟨_, _, hUnique, _, _, _, _, _⟩ := facts hPrimeP (supported_eleven (e := e)) hBalance
  have hGT : G ⊆ T := Finset.filter_subset _ _
  have hBP : B ⊆ P := ((Finset.filter_subset _ _).trans hGT).trans Finset.sdiff_subset
  have hST : S ⊆ T := Finset.filter_subset _ _
  have hAT : A ⊆ T := Finset.union_subset hST (hUG.trans hGT)
  have hDivA (p : ℕ) : Adiv p ⊆ A := Finset.filter_subset _ _
  have hSU : Disjoint S U := Finset.disjoint_left.mpr fun p hpS hpU =>
    (Finset.mem_filter.mp (hUG hpU)).2.not_ge (Finset.mem_filter.mp hpS).2
  have hFive := five_dvd_binary_seed hm4
  have hRaw {p : ℕ} (hp : p ∈ B) : p ∣ 2 ^ m + 1 :=
    (Finset.mem_filter.mp hp).2.trans (Nat.div_dvd_of_dvd hFive)
  have hK : (∏ p ∈ K, p) ≤ 10 ^ 68 :=
    (core45_far_small_seed_support_le_two h hS hm4 he4 hb hCore hAbsent hCount).2.1

  have hBound (p : ℕ) (hp : p ∈ B) : p + 1 ≤ H * ∏ q ∈ Adiv p, q := by
    have hpT : p ∈ T := hGT (Finset.mem_of_mem_filter _ hp)
    have hOut : p ∉ Adiv p := fun hMem => (hPrimeP p (hBP hp)).1.not_dvd_one
      ((Nat.dvd_add_iff_right (dvd_refl p)).mpr (Finset.mem_filter.mp hMem).2)
    have hCover (q : ℕ) (hq : q ∈ T) (hd : q ∣ p + 1) : q ∈ Adiv p := by
      have hqA : q ∈ A := by
        rcases le_or_gt q (10 ^ 45) with hSmall | hLarge
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hq, hSmall⟩)
        · exact Finset.mem_union_right _ (hAll p hp q (Finset.mem_filter.mpr ⟨hq, hLarge⟩) hd)
      exact Finset.mem_filter.mpr ⟨hqA, hd⟩
    obtain ⟨j, hjDvd, hShape⟩ := core45_seed_successor_shape_bound h hS hm4 he4 hb hCore
      hpT (Or.inl (hRaw hp)) ((hDivA p).trans hAT) hOut hCover
    have hElevenPrime : (11 : ℕ).Prime := by decide
    have hjVal : j ≤ padicValNat 11 (p + 1) := by
      rw [← Nat.factorization_def _ hElevenPrime]
      exact (hElevenPrime.pow_dvd_iff_le_factorization (Nat.succ_ne_zero p)).mp hjDvd
    have hj : j ≤ 69 := hjVal.trans
      (core45_far_binary_successor_weight_le_69 h hS hm4 he4 hb hCore hAbsent hCount hK hB p hp)
    calc
      _ ≤ 2 * 11 ^ j * (10 ^ 194 * ∏ q ∈ Adiv p, q) := hShape
      _ ≤ 2 * 11 ^ 69 * (10 ^ 194 * ∏ q ∈ Adiv p, q) := Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) hj))
      _ = H * ∏ q ∈ Adiv p, q := by simp only [H, Nat.mul_assoc]

  obtain ⟨p, q, hpq, hPair⟩ := Finset.card_eq_two.mp hB
  have hp : p ∈ B := hPair.symm ▸ Finset.mem_insert_self _ _
  have hq : q ∈ B := hPair.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hDisjoint : Disjoint (Adiv p) (Adiv q) := Finset.disjoint_left.mpr fun r hrP hrQ => by
    obtain ⟨hrA, hdP⟩ := Finset.mem_filter.mp hrP
    have hr := Finset.sdiff_subset (hAT hrA)
    exact hpq (hUnique r (hPrimeP r hr).1 (hPrimeP r hr).2 (Finset.mem_filter.mp hr).2
      p (hBP hp) q (hBP hq) hdP (Finset.mem_filter.mp hrQ).2)
  have hSProd : (∏ p ∈ S, p) ≤ 10 ^ 284 :=
    core45_far_eleven_small_product h hS hm4 he4 hb hCore hAbsent hCount
  have hAProd : (∏ r ∈ Adiv p ∪ Adiv q, r) ≤ 10 ^ 284 * 10 ^ 3374 := calc
    _ ≤ ∏ r ∈ A, r := Finset.prod_le_prod_of_subset_of_one_le'
      (Finset.union_subset (hDivA p) (hDivA q)) fun r hr _ =>
        (hPrimeP r (Finset.sdiff_subset (hAT hr))).1.pos
    _ = (∏ r ∈ S, r) * ∏ r ∈ U, r := Finset.prod_union hSU
    _ ≤ _ := Nat.mul_le_mul hSProd hUProd
  have hBProd : (∏ p ∈ B, p) ≤ H ^ 2 * (10 ^ 284 * 10 ^ 3374) := calc
    _ = p * q := by rw [hPair, Finset.prod_pair hpq]
    _ ≤ (p + 1) * (q + 1) := Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)
    _ ≤ (H * ∏ r ∈ Adiv p, r) * (H * ∏ r ∈ Adiv q, r) := Nat.mul_le_mul (hBound p hp) (hBound q hq)
    _ = H ^ 2 * (∏ r ∈ Adiv p ∪ Adiv q, r) := by rw [Finset.prod_union hDisjoint, pow_two]; ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ hAProd

  have hSQK : S ∩ Q ⊆ K := by
    intro p hp
    obtain ⟨hpS, hpQ⟩ := Finset.mem_inter.mp hp
    exact Finset.mem_filter.mpr ⟨hpS, Or.inl ((Finset.mem_filter.mp hpQ).2.trans (Nat.div_dvd_of_dvd hFive))⟩
  have hSmallBin : (∏ p ∈ S ∩ Q, p) ≤ 10 ^ 68 :=
    (Finset.prod_le_prod_of_subset_of_one_le' hSQK fun p hp _ =>
      (hPrimeP p (Finset.sdiff_subset (hST (Finset.mem_of_mem_filter _ hp)))).1.pos).trans hK
  obtain ⟨_, _, _, _, _, _, _, _, _, hRawBinary⟩ := core45_sophie_large_blocks
    h hS hm4 he4 hb hCore (M := 10 ^ 284) (Nat.pow_le_pow_right (by decide) (by decide)) hSProd
  change 2 ^ m + 1 = 5 * (∏ p ∈ S ∩ Q, p) * ∏ p ∈ B, p at hRawBinary
  have hContradiction : (2 : ℕ) ^ m + 1 < 2 ^ m := calc
    _ = 5 * (∏ p ∈ S ∩ Q, p) * ∏ p ∈ B, p := hRawBinary
    _ ≤ (5 * 10 ^ 68) * (H ^ 2 * (10 ^ 284 * 10 ^ 3374)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 5 hSmallBin) hBProd
    _ < 2 ^ 14149 := by dsimp only [H]; decide +kernel
    _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (by omega)
  exact (Nat.not_lt_of_ge (Nat.le_succ _)) hContradiction

#print axioms core45_far_two_binary_supply_outside_prefix

end OMA.Erdos1052Z11FarBinarySupplyOutsidePrefix
