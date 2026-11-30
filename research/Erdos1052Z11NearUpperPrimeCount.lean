import Erdos1052Z11FastPrimeCheck20538
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat

namespace OMA.Erdos1052Z11NearUpperPrimeCount

open OMA.Erdos1052Z11FastPrimeCheck20538 (fastPrimeCheck fast_prime_check_iff)

private def primeCount (lo hi : ℕ) : ℕ := ((Finset.Ico lo hi).filter fun n => fastPrimeCheck n).card

private theorem prime_count_split {lo mid hi : ℕ} (hLo : lo ≤ mid) (hHi : mid ≤ hi) :
    primeCount lo hi = primeCount lo mid + primeCount mid hi := by
  simp only [primeCount]
  rw [← Finset.Ico_union_Ico_eq_Ico hLo hHi, Finset.filter_union]
  exact Finset.card_union_of_disjoint ((Finset.Ico_disjoint_Ico_consecutive lo mid hi).mono
    (Finset.filter_subset _ _) (Finset.filter_subset _ _))

set_option maxRecDepth 16000
set_option maxHeartbeats 3500000

-- Evaluate small intervals separately to limit kernel memory.
private theorem count_1382 : primeCount 1382 2400 = 136 := by decide +kernel

private theorem count_2400 : primeCount 2400 3600 = 146 := by decide +kernel

private theorem count_3600 : primeCount 3600 4800 = 143 := by decide +kernel

private theorem count_4800 : primeCount 4800 6000 = 137 := by decide +kernel

private theorem count_6000 : primeCount 6000 7200 = 136 := by decide +kernel

private theorem count_7200 : primeCount 7200 8400 = 132 := by decide +kernel

private theorem count_8400 : primeCount 8400 9600 = 133 := by decide +kernel

private theorem count_9600 : primeCount 9600 10800 = 131 := by decide +kernel

private theorem count_10800 : primeCount 10800 12000 = 123 := by decide +kernel

private theorem count_12000 : primeCount 12000 13200 = 132 := by decide +kernel

private theorem count_13200 : primeCount 13200 14400 = 116 := by decide +kernel

private theorem count_14400 : primeCount 14400 15600 = 132 := by decide +kernel

private theorem count_15600 : primeCount 15600 16800 = 121 := by decide +kernel

private theorem count_16800 : primeCount 16800 18000 = 125 := by decide +kernel

private theorem count_18000 : primeCount 18000 19200 = 112 := by decide +kernel

private theorem count_19200 : primeCount 19200 20400 = 129 := by decide +kernel

private theorem count_20400 : primeCount 20400 20538 = 12 := by decide +kernel

/-- Exact number of prime eleven half-indices in the upper sieve interval. -/
theorem upper_eleven_prime_interval_card :
    ((Finset.Ico (1382 : ℕ) 20538).filter Nat.Prime).card = 2096 := by
  have hFilter : (Finset.Ico (1382 : ℕ) 20538).filter Nat.Prime =
      (Finset.Ico 1382 20538).filter (fun n => fastPrimeCheck n) := by
    apply Finset.filter_congr
    intro n hn
    obtain ⟨hnLo, hnHi⟩ := Finset.mem_Ico.mp hn
    exact (fast_prime_check_iff hnLo hnHi).symm
  rw [hFilter]
  change primeCount 1382 20538 = 2096
  rw [prime_count_split (lo := 1382) (mid := 2400) (hi := 20538) (by decide) (by decide), count_1382]
  rw [prime_count_split (lo := 2400) (mid := 3600) (hi := 20538) (by decide) (by decide), count_2400]
  rw [prime_count_split (lo := 3600) (mid := 4800) (hi := 20538) (by decide) (by decide), count_3600]
  rw [prime_count_split (lo := 4800) (mid := 6000) (hi := 20538) (by decide) (by decide), count_4800]
  rw [prime_count_split (lo := 6000) (mid := 7200) (hi := 20538) (by decide) (by decide), count_6000]
  rw [prime_count_split (lo := 7200) (mid := 8400) (hi := 20538) (by decide) (by decide), count_7200]
  rw [prime_count_split (lo := 8400) (mid := 9600) (hi := 20538) (by decide) (by decide), count_8400]
  rw [prime_count_split (lo := 9600) (mid := 10800) (hi := 20538) (by decide) (by decide), count_9600]
  rw [prime_count_split (lo := 10800) (mid := 12000) (hi := 20538) (by decide) (by decide), count_10800]
  rw [prime_count_split (lo := 12000) (mid := 13200) (hi := 20538) (by decide) (by decide), count_12000]
  rw [prime_count_split (lo := 13200) (mid := 14400) (hi := 20538) (by decide) (by decide), count_13200]
  rw [prime_count_split (lo := 14400) (mid := 15600) (hi := 20538) (by decide) (by decide), count_14400]
  rw [prime_count_split (lo := 15600) (mid := 16800) (hi := 20538) (by decide) (by decide), count_15600]
  rw [prime_count_split (lo := 16800) (mid := 18000) (hi := 20538) (by decide) (by decide), count_16800]
  rw [prime_count_split (lo := 18000) (mid := 19200) (hi := 20538) (by decide) (by decide), count_18000]
  rw [prime_count_split (lo := 19200) (mid := 20400) (hi := 20538) (by decide) (by decide), count_19200]
  rw [count_20400]

#print axioms upper_eleven_prime_interval_card

end OMA.Erdos1052Z11NearUpperPrimeCount
