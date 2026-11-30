import Erdos1052Z11FarSevenExteriorCandidates
import Erdos1052Z11SingleSophieEndpointCatalogs
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic.NormNum.Prime

namespace OMA.Erdos1052Z11FarSevenBinaryOrderChecks

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11FarSevenExteriorCandidates (farSevenExteriorCandidates)
open OMA.Erdos1052Z11FarRootsAfterFirst (farFirsts)
open OMA.Erdos1052Z11WeightedSecondExteriorAfterCore45 (weightedSecondPairs)
open OMA.Erdos1052Z11FarExteriorPairsAfterCore45 (independentPairs)
open OMA.Erdos1052Z11SecondCoreSieve (secondCandidates)
open OMA.Erdos1052Z11FifthExteriorCandidateCases (fifthCandidates)
open OMA.Erdos1052Z11SixthExteriorCandidateCases (sixthCandidates)
open OMA.Erdos1052Z11SeventhExteriorCandidateCases (seventhCandidates)
open OMA.Erdos1052Z11SingleSophieEndpointCatalogs
  (farSingleSophieEndpointBinaryIndices farSingleSophieEndpointBinaryIndexList
    far_single_sophie_endpoint_binary_index_list_eq)
open private candidateList from Erdos1052Z11SixthCoreSieve
open private pairList from Erdos1052Z11SixthSourceSieve
open private candidateTable from Erdos1052Z11SeventhCoreSieve
open private pairTable from Erdos1052Z11SeventhSourceSieve

set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

private def endpointProduct : ℕ := 118939993531112416713805004730852739817

private theorem endpoint_product_eq : farSingleSophieEndpointBinaryIndexList.prod = endpointProduct := by
  decide +kernel

private def passesOrders (p : ℕ) : Bool :=
  if 5 < p then
    if (p - 1) % 4 = 0 then decide (Nat.gcd (p - 1) endpointProduct = 1) else true
  else false

private theorem first_checks :
    ∀ b ∈ partners, (farFirsts b).filter (fun p => passesOrders p = false) = ∅ := by
  decide +kernel

private theorem third_checks : ∀ b ∈ partners,
    ((secondCandidates b).filter (fun p => p < (10 : ℕ) ^ 26)).filter
      (fun p => passesOrders p = false) = ∅ := by
  decide +kernel

private theorem fifth_checks : ∀ b ∈ partners,
    ((fifthCandidates b).filter (fun p => p < (10 : ℕ) ^ 26)).filter
      (fun p => passesOrders p = false) = ∅ := by
  decide +kernel

private theorem sixth_core_checks :
    ∀ b ∈ partners, (candidateList b).all passesOrders = true := by
  decide +kernel

private theorem sixth_source_checks :
    ∀ b ∈ partners, (pairList b).all (fun row => passesOrders row.2) = true := by
  decide +kernel

private theorem seventh_core_checks :
    candidateTable.all (fun row => passesOrders row.1) = true := by
  decide +kernel

private theorem seventh_source_checks :
    pairTable.all (fun row => passesOrders row.2) = true := by
  decide +kernel

private theorem passes_of_sixth {b p : ℕ} (hb : b ∈ partners) (hp : p ∈ sixthCandidates b) :
    passesOrders p = true := by
  rcases Finset.mem_union.mp hp with hCore | hSource
  · exact List.all_eq_true.mp (sixth_core_checks b hb) p (List.mem_toFinset.mp hCore)
  · obtain ⟨row, hRow, rfl⟩ := Finset.mem_image.mp hSource
    exact List.all_eq_true.mp (sixth_source_checks b hb) row (List.mem_toFinset.mp hRow)

private theorem passes_of_seventh {b p : ℕ} (hp : p ∈ seventhCandidates b) :
    passesOrders p = true := by
  rcases Finset.mem_union.mp hp with hCore | hSource
  · obtain ⟨row, hRow, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hCore)
    exact List.all_eq_true.mp seventh_core_checks row (List.mem_filter.mp hRow).1
  · obtain ⟨row, hRow, rfl⟩ := Finset.mem_image.mp hSource
    exact List.all_eq_true.mp seventh_source_checks row
      (List.mem_toFinset.mp (Finset.mem_of_mem_filter _ hRow))

private theorem check_of_mem {C : Finset ℕ} {p : ℕ}
    (hEmpty : C.filter (fun p => passesOrders p = false) = ∅) (hp : p ∈ C) :
    passesOrders p = true := by
  cases h : passesOrders p
  · have hpBad : p ∈ C.filter (fun p => passesOrders p = false) :=
      Finset.mem_filter.mpr ⟨hp, h⟩
    rw [hEmpty] at hpBad
    exact (Finset.notMem_empty p hpBad).elim
  · rfl

private theorem passes_of_mem_far_seven {b p : ℕ} (hb : b ∈ partners)
    (hp : p ∈ farSevenExteriorCandidates b) : passesOrders p = true := by
  simp only [farSevenExteriorCandidates, Finset.mem_union, or_assoc] at hp
  rcases hp with hFirst | hSecond | hThird | hFourth | hFifth | hSixth | hSeventh
  · exact check_of_mem (first_checks b hb) hFirst
  · obtain ⟨pq, hpq, rfl⟩ := Finset.mem_image.mp hSecond
    have hPair : pq ∈ independentPairs b := (Finset.mem_filter.mp hpq).1
    have hCandidate := (Finset.mem_product.mp (Finset.mem_filter.mp hPair).1).2
    have hCap := (Finset.mem_filter.mp hpq).2.2
    exact check_of_mem (third_checks b hb)
      (Finset.mem_filter.mpr ⟨hCandidate, hCap.trans (by decide)⟩)
  · exact check_of_mem (third_checks b hb) hThird
  · obtain ⟨hCandidate, hCap⟩ := Finset.mem_filter.mp hFourth
    exact check_of_mem (third_checks b hb)
      (Finset.mem_filter.mpr ⟨Finset.mem_of_mem_filter _ hCandidate, hCap⟩)
  · exact check_of_mem (fifth_checks b hb) hFifth
  · exact passes_of_sixth hb (Finset.mem_of_mem_filter _ hSixth)
  · exact passes_of_seventh (Finset.mem_of_mem_filter _ hSeventh)

/-- The remaining far binary half-indices are odd primes. -/
theorem far_endpoint_binary_index_prime_of_mem {s : ℕ}
    (hs : s ∈ farSingleSophieEndpointBinaryIndices) : s.Prime ∧ Odd s := by
  rw [← far_single_sophie_endpoint_binary_index_list_eq, List.mem_toFinset] at hs
  simp only [farSingleSophieEndpointBinaryIndexList, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by norm_num, by decide⟩

/-- Every candidate for the first seven far exteriors fails the necessary
order congruence at each remaining binary half-index. -/
theorem far_seven_binary_order_check {b s p : ℕ}
    (hb : b ∈ partners) (hs : s ∈ farSingleSophieEndpointBinaryIndices)
    (hp : p ∈ farSevenExteriorCandidates b) : 5 < p ∧ ¬ (4 * s) ∣ p - 1 := by
  have hsPrime := (far_endpoint_binary_index_prime_of_mem hs).1
  rw [← far_single_sophie_endpoint_binary_index_list_eq, List.mem_toFinset] at hs
  have hCheck := passes_of_mem_far_seven hb hp
  have hpLo : 5 < p := by
    by_contra h
    simp [passesOrders, h] at hCheck
  refine ⟨hpLo, fun hd => ?_⟩
  have hFour := Nat.dvd_iff_mod_eq_zero.mp ((dvd_mul_right 4 s).trans hd)
  have hGcd : Nat.gcd (p - 1) endpointProduct = 1 := by
    rw [passesOrders, if_pos hpLo, if_pos hFour] at hCheck
    exact of_decide_eq_true hCheck
  have hsProduct : s ∣ endpointProduct := endpoint_product_eq ▸ List.dvd_prod hs
  have hDvd := Nat.dvd_gcd ((dvd_mul_left s 4).trans hd) hsProduct
  rw [hGcd] at hDvd
  exact hsPrime.ne_one (Nat.dvd_one.mp hDvd)

#print axioms far_endpoint_binary_index_prime_of_mem
#print axioms far_seven_binary_order_check

end OMA.Erdos1052Z11FarSevenBinaryOrderChecks
