import Erdos1052Z11ExactOddSuccessorSupport
import Erdos1052Z11ExteriorBinaryBudget
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11OneLargeBinarySuccessorSupport

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052Z11ExactOddSuccessorSupport (core45_exact_odd_successor_support)
open OMA.Erdos1052Z11ExteriorSuccessorOddSupport (prime_dvd_successor_iff_dvd_odd_part)
open OMA.Erdos1052Z11ExteriorBinaryBudget (binary_weight_of_even_seed)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private supported_eleven from Erdos1052Z11UniqueSource862117
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private free free_data from Erdos1052Z11Core45FarSieveData

set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

private theorem reorder_successor_product (a q F R : ℕ) :
    2 * (11 ^ a * F * (q * R)) = q * (2 * 11 ^ a * (F * R)) := by ac_rfl

/-- A binary seed prime with a single large successor divisor has an exact
successor factorization using that divisor and the free ordinary factors.
The small factors used by its successor avoid the binary seed. -/
theorem core45_one_large_binary_successor_support {n b p q : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ x, x.Prime ∧ x ≠ 2 ∧ x ^ 2 ∣ n ↔ x = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun x => ¬ x ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun x => x ≤ 10 ^ 45)
    let G := T.filter (fun x => 10 ^ 45 < x)
    let X := (2 ^ padicValNat 2 n + 1) / 5
    let L := S.filter (fun x => x ∣ X)
    p ∈ G → p ∣ X → q ∈ G → q ∣ p + 1 →
      (∀ x ∈ G, x ∣ p + 1 → x = q) →
      ∃ a : ℕ, ∃ R ⊆ free b ∪ (S \ L),
        p + 1 = q * (2 * 11 ^ a * ∏ x ∈ R, x) ∧ a ≤ padicValNat 11 (p + 1) := by
  intro P T S G X L hpG hpX hqG hqLink hUnique
  let e := n.factorization 11
  let m := padicValNat 2 n
  let z := (p + 1) / 2
  let D := T.filter (fun x => x ∣ z)
  obtain ⟨hP, E, _⟩ := balance_of_n_with_core h hS hb hCore
  obtain ⟨_, _, _, hNoBinary, _, _, _, _⟩ := facts hP (supported_eleven (e := e)) E
  have hpT := (Finset.mem_filter.mp hpG).1
  have hqT := (Finset.mem_filter.mp hqG).1
  have hpP := (Finset.mem_sdiff.mp hpT).1
  have hqP := (Finset.mem_sdiff.mp hqT).1
  obtain ⟨hpPrime, hp2⟩ := hP p hpP
  obtain ⟨hqPrime, hq2⟩ := hP q hqP
  have hmEven : m % 2 = 0 := by dsimp [m]; omega
  have hpSeed : p ∣ 2 ^ m + 1 := hpX.trans (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4))
  have hpWeight : padicValNat 2 (p + 1) = 1 :=
    binary_weight_of_even_seed hpPrime hp2 hmEven hpSeed
  have hpDivTwo : 2 ∣ p + 1 := by
    have hpOdd := Nat.odd_iff.mp (hpPrime.odd_of_ne_two hp2)
    omega
  have hTwoZ : p + 1 = 2 * z := (Nat.mul_div_cancel' hpDivTwo).symm
  have hPowZ : p + 1 = 2 ^ padicValNat 2 (p + 1) * z := by
    simpa only [hpWeight, pow_one] using hTwoZ
  obtain ⟨a, F, hFree, hZ⟩ := core45_exact_odd_successor_support h hS hm4 he4 hb hCore hpT hPowZ
  change z = 11 ^ a * (∏ x ∈ F, x) * ∏ x ∈ D, x at hZ
  have hqD : q ∈ D := Finset.mem_filter.mpr ⟨hqT,
    (prime_dvd_successor_iff_dvd_odd_part hqPrime hq2 hPowZ).mp hqLink⟩
  have hD : D.erase q ⊆ S \ L := by
    intro x hx
    obtain ⟨hxNe, hxD⟩ := Finset.mem_erase.mp hx
    obtain ⟨hxT, hxZ⟩ := Finset.mem_filter.mp hxD
    have hxP := (Finset.mem_sdiff.mp hxT).1
    have hxSucc : x ∣ p + 1 := by rw [hTwoZ]; exact hxZ.mul_left 2
    have hxSmall : x ≤ 10 ^ 45 := by
      by_contra! hxLarge
      exact hxNe (hUnique x (Finset.mem_filter.mpr ⟨hxT, hxLarge⟩) hxSucc)
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hxT, hxSmall⟩, ?_⟩
    intro hxL
    obtain ⟨hxPrime, hx2⟩ := hP x hxP
    exact hNoBinary x hxPrime hx2 (Finset.mem_filter.mp hxP).2
      ((Finset.mem_filter.mp hxL).2.trans (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4))) p hpP hxSucc
  have hFD : Disjoint F (D.erase q) := Finset.disjoint_left.mpr fun x hxF hxD => by
    have hxT := Finset.mem_of_mem_filter _ (Finset.mem_of_mem_erase hxD)
    exact (Finset.mem_sdiff.mp hxT).2 ((free_data b hb).1 (hFree hxF))
  let R := F ∪ D.erase q
  have hShape : p + 1 = q * (2 * 11 ^ a * ∏ x ∈ R, x) := by
    dsimp only [R]
    rw [hTwoZ, hZ, Finset.prod_union hFD, ← Finset.mul_prod_erase D (fun x : ℕ => x) hqD]
    exact reorder_successor_product _ _ _ _
  refine ⟨a, R, Finset.union_subset_union hFree hD, hShape, ?_⟩
  have hDvd : (11 : ℕ) ^ a ∣ p + 1 := by
    rw [hShape]
    exact ((dvd_mul_left (11 ^ a) 2).mul_right _).mul_left q
  exact (padicValNat_dvd_iff_le_of_ne_one (by decide : (11 : ℕ) ≠ 1) (Nat.succ_ne_zero p)).mp hDvd

#print axioms core45_one_large_binary_successor_support

end OMA.Erdos1052Z11OneLargeBinarySuccessorSupport
