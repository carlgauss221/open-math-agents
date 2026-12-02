import Erdos1052Z11FarPrimeElevenSuccessorCheck

namespace OMA.Erdos1052Z11FarPrimeElevenCoreOnlyRows

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11FarPrimeElevenSuccessorCheck (farPrimeElevenCoreOnlyRow)

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000

private def check (b k : ℕ) : Bool := farPrimeElevenCoreOnlyRow b (2 * k)

private theorem check_start_zero {b : ℕ} (hb : b ∈ partners) :
    (List.range' 0 2).all (check b) = true := by
  simp only [partners, Finset.mem_insert, Finset.mem_singleton] at hb
  rcases hb with rfl | rfl <;> decide +kernel

private theorem check_start_two {b : ℕ} (hb : b ∈ partners) :
    (List.range' 2 2).all (check b) = true := by
  simp only [partners, Finset.mem_insert, Finset.mem_singleton] at hb
  rcases hb with rfl | rfl <;> decide +kernel

private theorem check_start_four {b : ℕ} (hb : b ∈ partners) :
    (List.range' 4 2).all (check b) = true := by
  simp only [partners, Finset.mem_insert, Finset.mem_singleton] at hb
  rcases hb with rfl | rfl <;> decide +kernel

private theorem check_start_six {b : ℕ} (hb : b ∈ partners) :
    (List.range' 6 6).all (check b) = true := by
  simp only [partners, Finset.mem_insert, Finset.mem_singleton] at hb
  rcases hb with rfl | rfl <;> decide +kernel

private theorem check_start_twelve {b : ℕ} (hb : b ∈ partners) :
    (List.range' 12 6).all (check b) = true := by
  simp only [partners, Finset.mem_insert, Finset.mem_singleton] at hb
  rcases hb with rfl | rfl <;> decide +kernel

private theorem check_start_eighteen {b : ℕ} (hb : b ∈ partners) :
    (List.range' 18 4).all (check b) = true := by
  simp only [partners, Finset.mem_insert, Finset.mem_singleton] at hb
  rcases hb with rfl | rfl <;> decide +kernel

/-- The core-only successors pass the prime eleven window check at every permitted exponent. -/
theorem far_prime_eleven_core_only_rows {b j : ℕ} (hb : b ∈ partners)
    (hj : j ≤ 42) (hjEven : j % 2 = 0) : farPrimeElevenCoreOnlyRow b j = true := by
  have hSplit : List.range 22 =
      List.range' 0 2 ++ List.range' 2 2 ++ List.range' 4 2 ++ List.range' 6 6 ++
        List.range' 12 6 ++ List.range' 18 4 := by decide
  have hAll : (List.range 22).all (check b) = true := by
    rw [hSplit]
    simp only [List.all_append, check_start_zero hb, check_start_two hb, check_start_four hb,
      check_start_six hb, check_start_twelve hb, check_start_eighteen hb, Bool.true_and]
  have hHalf : j / 2 ∈ List.range 22 := List.mem_range.mpr (by omega)
  have hEven : 2 * (j / 2) = j := by omega
  simpa only [check, hEven] using List.all_eq_true.mp hAll _ hHalf

#print axioms far_prime_eleven_core_only_rows

end OMA.Erdos1052Z11FarPrimeElevenCoreOnlyRows
