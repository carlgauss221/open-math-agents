import Erdos1052Z11FarFirstNineValuationBounds
import Erdos1052Z11FarLeastSmallBinaryPrime
import Erdos1052Z11FarSmallBinarySuccessorShapes
import Erdos1052Z11FarSmallBinaryCoreMultipliers
import Erdos1052Z11FarSmallBinaryCoreOrderChecks
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarFirstSmallBinarySources

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarFirstNineValuationBounds (core45_far_first_nine_valuation_bounds)
open OMA.Erdos1052Z11FarLeastSmallBinaryPrime (core45_far_least_small_binary_prime)
open OMA.Erdos1052Z11FarSmallBinarySuccessorShapes (far_small_binary_successor_shape)
open OMA.Erdos1052Z11FarSmallBinaryCoreMultipliers (far_small_binary_core_multiplier_mem)
open OMA.Erdos1052Z11FarSmallBinaryCoreOrderChecks (far_small_binary_core_not_dvd)
open OMA.Erdos1052Z11ShortNinthExterior (far_ninth_short_minimum)
open OMA.Erdos1052Z11FarRootsAfterFirst (farFirsts)
open OMA.Erdos1052Z11FarTwoBinaryIndexCatalogs
  (farSingleSophieTwoBinaryIndexList far_single_sophie_two_binary_index_list_eq)
open OMA.Erdos1052Z11SingleSophieEndpointCatalogs (farSingleSophieEndpointBinaryIndices)
open OMA.Erdos1052Z11FarSevenBinaryOrderChecks (far_endpoint_binary_index_prime_of_mem)
open OMA.Erdos1052Z11PrimeBinarySeedOrder (four_mul_index_dvd_prime_sub_one_of_binary_seed)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open private free from Erdos1052Z11Core45FarSieveData
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 14000
set_option maxHeartbeats 7000000
set_option exponentiation.threshold 1024

/-- All simple exteriors in either far core are at least the common
lower bound from the first exterior catalog. -/
theorem far_exterior_prime_floor {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    ∀ p ∈ T, 58922351164924629223 ≤ p := by
  dsimp only
  intro x hx
  obtain ⟨p, _, q, _, r, _, s, _, t, _, u, _, v, _, w, _, y, _,
      hPair, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hpMin, _⟩ :=
    far_ninth_short_minimum h hS hm4 he4 hb hCore hAbsent
  obtain ⟨hIndependent, hpHi, _⟩ := Finset.mem_filter.mp hPair
  have hpFirst : p ∈ farFirsts b := Finset.mem_filter.mpr
    ⟨(Finset.mem_product.mp (Finset.mem_filter.mp hIndependent).1).1, hpHi⟩
  have hpFloor : 58922351164924629223 ≤ p :=
    (by decide +kernel : ∀ b ∈ partners, ∀ p ∈ farFirsts b, 58922351164924629223 ≤ p)
      b hb p hpFirst
  exact hpFloor.trans (hpMin x hx)

/-- The least small binary exterior in the far five-large window has an
exterior source in its successor. Its two possible forms retain the
bounds on the number of free core factors and on the power of eleven. -/
theorem core45_far_first_small_binary_source_cases {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let C := coreWith2179742219647188991 b
    let T := P \ C
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let Q := T.filter (fun p => p ∣ (2 ^ padicValNat 2 n + 1) / 5)
    T.card ≤ 18 → G.card ≤ 5 →
      ∃ U ⊆ S, U.card = 9 ∧ S \ U = S ∩ Q ∧
        (∀ d ∈ U, ¬ d ∣ 2 ^ padicValNat 2 n + 1) ∧
        ∃ x ∈ S ∩ Q, x < 10 ^ 45 ∧ (∀ y ∈ P \ (C ∪ U), x ≤ y) ∧
          ((∃ d ∈ U, ∃ j : ℕ, ∃ F : Finset ℕ, j ≤ 23 ∧ F ⊆ free b ∧ F.card ≤ 2 ∧
            x + 1 = 2 * 11 ^ j * d * ∏ f ∈ F, f) ∨
           (∃ d ∈ U, ∃ f ∈ U, d ≠ f ∧ ∃ j ≤ 4, x + 1 = 2 * 11 ^ j * d * f)) := by
  dsimp only
  intro hCount hG
  obtain ⟨U, hUS, hUCard, hNo, hPartition, _, x, hx, hxOut, hxHi, hxMin⟩ :=
    core45_far_least_small_binary_prime h hS hm4 he4 hb hCore hAbsent hCount hG
  refine ⟨U, hUS, hUCard, hPartition, hNo, x, hx, hxHi, hxMin, ?_⟩
  obtain ⟨hP, E, hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  have hUExterior := hUS.trans (Finset.filter_subset _ _)
  have hFloor := far_exterior_prime_floor h hS hm4 he4 hb hCore hAbsent
  have hUFloor : ∀ d ∈ U, 58922351164924629223 ≤ d := fun d hd => hFloor d (hUExterior hd)
  obtain ⟨hxS, hxQ⟩ := Finset.mem_inter.mp hx
  have hxFloor := hFloor x (Finset.mem_filter.mp hxS).1
  have hxPrime := (hP x (Finset.mem_sdiff.mp hxOut).1).1
  have hxLo : 5 < x := by omega
  have hxBin := (Finset.mem_filter.mp hxQ).2.trans
    (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4))
  let s := padicValNat 2 n / 2
  have hs := (core45_far_first_nine_valuation_bounds h hS hm4 he4 hb hCore hAbsent hCount hG).1
  have hsList : s ∈ farSingleSophieTwoBinaryIndexList := by
    rw [← far_single_sophie_two_binary_index_list_eq, List.mem_toFinset] at hs
    exact hs
  have hsEndpoint : s ∈ farSingleSophieEndpointBinaryIndices := by
    have hIndex := Finset.mem_filter.mp hs
    exact Finset.mem_filter.mpr ⟨hIndex.1, hIndex.2.trans (by decide : 2591 ≤ 3251)⟩
  obtain ⟨hsPrime, hsOdd⟩ := far_endpoint_binary_index_prime_of_mem hsEndpoint
  have hmEq : 2 * s = padicValNat 2 n := by dsimp [s]; omega
  have hxBinRaw : x ∣ 2 ^ (2 * s) + 1 := by simpa only [hmEq] using hxBin
  have hxOrder := four_mul_index_dvd_prime_sub_one_of_binary_seed hxPrime hxLo hsPrime hsOdd hxBinRaw
  have hxFour : 4 ∣ x - 1 := (dvd_mul_right 4 s).trans hxOrder
  have hxSucc : x + 1 ≤ (10 : ℕ) ^ 45 := Nat.succ_le_of_lt hxHi
  rcases far_small_binary_successor_shape hP E hm4 he4 hb hCoreP hUExterior hUFloor
      hxOut hxMin hxSucc hxFour with hCoreCase | hOneSource | hTwoSources
  · obtain ⟨j, F, hj, hF, hFCard, hShape⟩ := hCoreCase
    have hBound : 2 * (∏ d ∈ F, d) ≤ (10 : ℕ) ^ 45 := by
      calc
        _ ≤ 2 * 11 ^ j * ∏ d ∈ F, d := Nat.mul_le_mul_right _
          (Nat.le_mul_of_pos_right _ (by positivity))
        _ = x + 1 := hShape.symm
        _ ≤ _ := hxSucc
    have hM := far_small_binary_core_multiplier_mem hb hF hFCard hBound
    have hxEq : x = 2 * 11 ^ j * (∏ d ∈ F, d) - 1 := by omega
    exact False.elim (far_small_binary_core_not_dvd hb hsList hM hj (hxEq ▸ hxFloor)
      (hxEq ▸ hxHi) (hxEq ▸ hxOrder) (hxEq ▸ hxBinRaw))
  · exact Or.inl hOneSource
  · exact Or.inr hTwoSources

#print axioms far_exterior_prime_floor
#print axioms core45_far_first_small_binary_source_cases

end OMA.Erdos1052Z11FarFirstSmallBinarySources
