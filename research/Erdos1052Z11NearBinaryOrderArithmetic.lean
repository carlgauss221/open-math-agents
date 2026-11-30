import Erdos1052Z11NearFiveCandidateSupport
import Erdos1052Z11FarSevenBinaryOrderChecks
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.NormNum.Prime

namespace OMA.Erdos1052Z11NearBinaryOrderArithmetic

open OMA.Erdos1052Z11NearFiveCandidateSupport (nearFirstFourCandidateList)
open OMA.Erdos1052Z11NearEightCandidates (nearEightCoreList)
open OMA.Erdos1052Z11NearFifthCoreCandidates (nearFifthHighCoreList)
open OMA.Erdos1052Z11SingleSophieEndpointCatalogs
  (farSingleSophieEndpointBinaryIndexList nearSingleSophieEndpointBinaryIndexList
    nearSingleSophieEndpointBinaryIndices far_single_sophie_endpoint_binary_index_list_eq
    near_single_sophie_endpoint_binary_index_list_eq)
open OMA.Erdos1052Z11FarSevenBinaryOrderChecks (far_endpoint_binary_index_prime_of_mem)

/-- The endpoint half-indices in the near catalogs are odd primes. -/
theorem near_endpoint_binary_index_prime_of_mem {s : ℕ}
    (hs : s ∈ nearSingleSophieEndpointBinaryIndices) : s.Prime ∧ Odd s := by
  rw [← near_single_sophie_endpoint_binary_index_list_eq, List.mem_toFinset,
    nearSingleSophieEndpointBinaryIndexList, List.mem_append] at hs
  rcases hs with hFar | hExtra
  · exact far_endpoint_binary_index_prime_of_mem
      (far_single_sophie_endpoint_binary_index_list_eq ▸ List.mem_toFinset.mpr hFar)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hExtra
    rcases hExtra with rfl | rfl <;> exact ⟨by norm_num, by decide⟩

private def endpointProduct : ℕ := 1359614603233518553359926248163836561563889249

private theorem endpoint_product_eq : nearSingleSophieEndpointBinaryIndexList.prod = endpointProduct := by
  decide +kernel

private def modularProduct (xs : List ℕ) : ℕ :=
  xs.foldl (fun acc x => acc * x % endpointProduct) 1

private theorem foldl_product_mod_eq (xs : List ℕ) (a : ℕ) :
    Nat.ModEq endpointProduct
      (xs.foldl (fun acc x => acc * x % endpointProduct) a) (a * xs.prod) := by
  induction xs generalizing a with
  | nil => simp [Nat.ModEq]
  | cons x xs ih =>
    simpa only [List.foldl_cons, List.prod_cons, Nat.mul_assoc] using
      (ih ((a * x) % endpointProduct)).trans
        ((Nat.mod_modEq (a * x) endpointProduct).mul_right xs.prod)

private theorem no_index_divisor_of_checked_product {s n : ℕ} {xs : List ℕ}
    (hs : s ∈ nearSingleSophieEndpointBinaryIndices) (hn : n ∈ xs)
    (hCheck : Nat.gcd (modularProduct xs) endpointProduct = 1) : ¬ s ∣ n := by
  intro hd
  have hsPrime := (near_endpoint_binary_index_prime_of_mem hs).1
  rw [← near_single_sophie_endpoint_binary_index_list_eq, List.mem_toFinset] at hs
  have hsProduct : s ∣ endpointProduct := endpoint_product_eq ▸ List.dvd_prod hs
  have hsRaw : s ∣ xs.prod := hd.trans (List.dvd_prod hn)
  have hMod : Nat.ModEq endpointProduct (modularProduct xs) xs.prod := by
    simpa only [modularProduct, Nat.one_mul] using foldl_product_mod_eq xs 1
  have hsReduced : s ∣ modularProduct xs :=
    Nat.modEq_zero_iff_dvd.mp ((hMod.of_dvd hsProduct).trans hsRaw.modEq_zero_nat)
  have hsGcd := Nat.dvd_gcd hsReduced hsProduct
  rw [hCheck] at hsGcd
  exact hsPrime.ne_one (Nat.dvd_one.mp hsGcd)

private def coreFactor (p : ℕ) : ℕ :=
  if (p - 1) % 4 = 0 then p - 1 else 1

def coreOrderCheck (xs : List ℕ) : Bool :=
  xs.all (fun p => decide (5 < p)) &&
    decide (Nat.gcd (modularProduct (xs.map coreFactor)) endpointProduct = 1)

theorem result_of_core_order_check {s p : ℕ} {xs : List ℕ}
    (hCheck : coreOrderCheck xs = true) (hs : s ∈ nearSingleSophieEndpointBinaryIndices)
    (hp : p ∈ xs) : 5 < p ∧ ¬ (4 * s) ∣ p - 1 := by
  obtain ⟨hFloor, hGcd⟩ := Bool.and_eq_true_iff.mp hCheck
  refine ⟨of_decide_eq_true (List.all_eq_true.mp hFloor p hp), fun hd => ?_⟩
  have hFour : (p - 1) % 4 = 0 := Nat.dvd_iff_mod_eq_zero.mp ((dvd_mul_right 4 s).trans hd)
  have hFactor : p - 1 ∈ xs.map coreFactor :=
    List.mem_map.mpr ⟨p, hp, if_pos hFour⟩
  exact no_index_divisor_of_checked_product hs hFactor (of_decide_eq_true hGcd)
    ((dvd_mul_left s 4).trans hd)

private def fifthSourceValue (j d : ℕ) : ℕ :=
  2 * 11 ^ j * d - 1

private def sourceFactor (j d : ℕ) : ℕ :=
  let p := fifthSourceValue j d
  if p < 22 * 10 ^ 26 ∧ p % 3 ≠ 0 ∧ (p - 1) % 4 = 0 then p - 1 else 1

def fifthCoreOrderCheck (b c : ℕ) : Bool :=
  coreOrderCheck (nearEightCoreList b c 4 ++ nearFifthHighCoreList b c)

def sourceOrderCheck (b c j : ℕ) : Bool :=
  decide (Nat.gcd (modularProduct ((nearFirstFourCandidateList b c).map (sourceFactor j)))
    endpointProduct = 1)

theorem result_of_source_order_check {b c s d j : ℕ} (hCheck : sourceOrderCheck b c j = true)
    (hs : s ∈ nearSingleSophieEndpointBinaryIndices) (hd : d ∈ nearFirstFourCandidateList b c)
    (hLo : 3 < 2 * 11 ^ j * d - 1) (hHi : 2 * 11 ^ j * d - 1 < 22 * 10 ^ 26)
    (hPrime : (2 * 11 ^ j * d - 1).Prime) : ¬ (4 * s) ∣ (2 * 11 ^ j * d - 1) - 1 := by
  let p := fifthSourceValue j d
  change 3 < p at hLo
  change p < 22 * 10 ^ 26 at hHi
  change p.Prime at hPrime
  change ¬ (4 * s) ∣ p - 1
  intro hDvd
  have hNoThree : p % 3 ≠ 0 := by
    intro hThree
    rcases (Nat.dvd_prime hPrime).mp (Nat.dvd_of_mod_eq_zero hThree) with ha | ha <;> omega
  have hFour : (p - 1) % 4 = 0 := Nat.dvd_iff_mod_eq_zero.mp ((dvd_mul_right 4 s).trans hDvd)
  have hFactor : p - 1 ∈ (nearFirstFourCandidateList b c).map (sourceFactor j) :=
    List.mem_map.mpr ⟨d, hd, if_pos ⟨hHi, hNoThree, hFour⟩⟩
  exact no_index_divisor_of_checked_product hs hFactor (of_decide_eq_true hCheck)
    ((dvd_mul_left s 4).trans hDvd)

end OMA.Erdos1052Z11NearBinaryOrderArithmetic
