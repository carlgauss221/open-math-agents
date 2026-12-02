import Erdos1052Z11ExactOddSuccessorSupport
import Erdos1052Z11ExteriorBinaryBudget
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SophieSourceBudget

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed sixtyone_dvd_odd_eleven_seed)
open OMA.Erdos1052Z11ExactOddSuccessorSupport (core45_exact_odd_successor_support)
open OMA.Erdos1052Z11ExteriorBinaryBudget (binary_weight_of_even_seed)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open private half_seed_spec from Erdos1052Z11TwelveElevenBound
open private supported_eleven from Erdos1052Z11UniqueSource862117
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private free free_data from Erdos1052Z11Core45FarSieveData

set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

/-- The free factors in both 45-prime cores fit the size cap used by
the source budget. -/
theorem core45_free_product_le (b : ℕ) (hb : b ∈ partners) :
    (∏ d ∈ free b, d) ≤ 10 ^ 192 :=
  (by decide +kernel : ∀ b ∈ partners, (∏ d ∈ free b, d) ≤ 10 ^ 192) b hb

/-- If a large binary successor has no large exterior factor, its ordinary
factors come from the free core and from small primes outside both seeds. -/
theorem core45_binary_successor_free_support {n b p : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n ↔ q = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun q => ¬ q ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun q => q ≤ 10 ^ 45)
    let G := T.filter (fun q => 10 ^ 45 < q)
    let X := (2 ^ padicValNat 2 n + 1) / 5
    let Y := (1 + 11 ^ n.factorization 11) / 122
    let L := S.filter (fun q => q ∣ X)
    let J := S.filter (fun q => q ∣ Y)
    p ∈ G → p ∣ X → (∀ q ∈ G, ¬ q ∣ p + 1) →
      ∃ a : ℕ, ∃ R ⊆ free b ∪ (S \ (L ∪ J)), p + 1 = 2 * 11 ^ a * ∏ q ∈ R, q := by
  intro P T S G X Y L J hpG hpX hNo
  let e := n.factorization 11
  let m := padicValNat 2 n
  let z := (p + 1) / 2
  let D := T.filter (fun q => q ∣ z)
  obtain ⟨hP, E, _⟩ := balance_of_n_with_core h hS hb hCore
  obtain ⟨_, _, _, hNoBinary, _, _, _, hNoEleven⟩ := facts hP (supported_eleven (e := e)) E
  have hpT := (Finset.mem_filter.mp hpG).1
  have hpP := (Finset.mem_sdiff.mp hpT).1
  obtain ⟨hpPrime, hp2⟩ := hP p hpP
  have hmEven : m % 2 = 0 := by dsimp [m]; omega
  have heEven : e % 2 = 0 := by dsimp [e]; omega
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
  change z = 11 ^ a * (∏ q ∈ F, q) * ∏ q ∈ D, q at hZ
  have h122 : 122 ∣ 1 + 11 ^ e := by
    rw [show (122 : ℕ) = 2 * 61 by decide, ← (half_seed_spec heEven).1]
    exact Nat.mul_dvd_mul_left 2 (sixtyone_dvd_odd_eleven_seed he4)
  have hD : D ⊆ S \ (L ∪ J) := by
    intro q hqD
    obtain ⟨hqT, hqZ⟩ := Finset.mem_filter.mp hqD
    have hqP := (Finset.mem_sdiff.mp hqT).1
    have hqSucc : q ∣ p + 1 := by rw [hTwoZ]; exact hqZ.mul_left 2
    have hqSmall : q ≤ 10 ^ 45 := by
      by_contra! hqLarge
      exact hNo q (Finset.mem_filter.mpr ⟨hqT, hqLarge⟩) hqSucc
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hqT, hqSmall⟩, ?_⟩
    have hq11 := (Finset.mem_filter.mp hqP).2
    have hqPrime := hP q hqP
    rintro hqLJ
    rcases Finset.mem_union.mp hqLJ with hqL | hqJ
    · exact hNoBinary q hqPrime.1 hqPrime.2 hq11
        ((Finset.mem_filter.mp hqL).2.trans (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4))) p hpP hqSucc
    · exact hNoEleven q hqPrime.1 hqPrime.2 hq11
        ((Finset.mem_filter.mp hqJ).2.trans (Nat.div_dvd_of_dvd h122)) p hpP hqSucc
  have hFD : Disjoint F D := by
    refine Finset.disjoint_left.mpr fun q hqF hqD => ?_
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hqD).1).2
      ((free_data b hb).1 (hFree hqF))
  refine ⟨a, F ∪ D, Finset.union_subset_union hFree hD, ?_⟩
  rw [hTwoZ, hZ, Finset.prod_union hFD]
  ac_rfl

#print axioms core45_free_product_le
#print axioms core45_binary_successor_free_support

end OMA.Erdos1052Z11SophieSourceBudget
