import Erdos1052Z11NearBinarySmallDivisorData
import Erdos1052Z11NearBinaryPrimeWindowCheck
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearBinaryExcludedPrimeWindow

open OMA.Erdos1052Z11NearElevenSmallDivisorBlocks (DivisorBlock)
open OMA.Erdos1052Z11NearBinarySmallDivisorData
open OMA.Erdos1052Z11NearBinaryPrimeWindowCheck
  (nearBinaryPrimeIndexPass near_binary_prime_index_pass_iff)

open private nearBinarySmallDivisorRowsLeftLeftRight from Erdos1052Z11NearBinarySmallDivisorData
open private nearBinarySmallDivisorRowsLeftLeft from Erdos1052Z11NearBinarySmallDivisorData
open private nearBinarySmallDivisorRowsLeftRightRight from Erdos1052Z11NearBinarySmallDivisorData
open private nearBinarySmallDivisorRowsLeftRight from Erdos1052Z11NearBinarySmallDivisorData
open private nearBinarySmallDivisorRowsLeft from Erdos1052Z11NearBinarySmallDivisorData
open private nearBinarySmallDivisorRowsRightLeftRight from Erdos1052Z11NearBinarySmallDivisorData
open private nearBinarySmallDivisorRowsRightLeft from Erdos1052Z11NearBinarySmallDivisorData
open private nearBinarySmallDivisorRowsRightRightLeft from Erdos1052Z11NearBinarySmallDivisorData
open private nearBinarySmallDivisorRowsRightRightRight from Erdos1052Z11NearBinarySmallDivisorData
open private nearBinarySmallDivisorRowsRightRight from Erdos1052Z11NearBinarySmallDivisorData
open private nearBinarySmallDivisorRowsRight from Erdos1052Z11NearBinarySmallDivisorData

set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 10000000

private def allIndicesPrime {lo hi count : ℕ} {check : ℕ × ℕ → Bool}
    (block : DivisorBlock lo hi count check) : Bool :=
  block.indices.all nearBinaryPrimeIndexPass

private theorem allIndicesPrime_append {lo mid hi m n : ℕ} {check : ℕ × ℕ → Bool}
    (left : DivisorBlock lo mid m check) (right : DivisorBlock mid hi n check)
    (hL : lo ≤ mid) (hR : mid ≤ hi) :
    allIndicesPrime (left.append right hL hR) = (allIndicesPrime left && allIndicesPrime right) := by
  simp only [allIndicesPrime, DivisorBlock.indices, DivisorBlock.append, List.map_append, List.all_append]

private theorem prime00 : allIndicesPrime divisorRowsPart00 = true := by
  decide +kernel

private theorem prime01 : allIndicesPrime divisorRowsPart01 = true := by
  decide +kernel

private theorem prime02 : allIndicesPrime divisorRowsPart02 = true := by
  decide +kernel

private theorem prime03 : allIndicesPrime divisorRowsPart03 = true := by
  decide +kernel

private theorem prime04 : allIndicesPrime divisorRowsPart04 = true := by
  decide +kernel

private theorem prime05 : allIndicesPrime divisorRowsPart05 = true := by
  decide +kernel

private theorem prime06 : allIndicesPrime divisorRowsPart06 = true := by
  decide +kernel

private theorem prime07 : allIndicesPrime divisorRowsPart07 = true := by
  decide +kernel

private theorem prime08 : allIndicesPrime divisorRowsPart08 = true := by
  decide +kernel

private theorem prime09 : allIndicesPrime divisorRowsPart09 = true := by
  decide +kernel

private theorem prime10 : allIndicesPrime divisorRowsPart10 = true := by
  decide +kernel

private theorem prime11 : allIndicesPrime divisorRowsPart11 = true := by
  decide +kernel

private theorem prime12 : allIndicesPrime divisorRowsPart12 = true := by
  decide +kernel

private theorem primes_checked : allIndicesPrime nearBinarySmallDivisorRows = true := by
  simp only [nearBinarySmallDivisorRows, allIndicesPrime_append, Bool.true_and,
    nearBinarySmallDivisorRowsLeftLeftRight, nearBinarySmallDivisorRowsLeftLeft, nearBinarySmallDivisorRowsLeftRightRight,
    nearBinarySmallDivisorRowsLeftRight, nearBinarySmallDivisorRowsLeft, nearBinarySmallDivisorRowsRightLeftRight,
    nearBinarySmallDivisorRowsRightLeft, nearBinarySmallDivisorRowsRightRightLeft, nearBinarySmallDivisorRowsRightRightRight,
    nearBinarySmallDivisorRowsRightRight, nearBinarySmallDivisorRowsRight, prime00,
    prime01, prime02, prime03,
    prime04, prime05, prime06,
    prime07, prime08, prime09,
    prime10, prime11, prime12]

private theorem interval_of_index {lo hi count : ℕ} {check : ℕ × ℕ → Bool}
    (block : DivisorBlock lo hi count check) {s : ℕ} (hs : s ∈ block.indices) :
    lo ≤ s ∧ s < hi := by
  obtain ⟨row,hRow,rfl⟩ := List.mem_map.mp hs
  exact ⟨(block.checked row hRow).1,(block.checked row hRow).2.1⟩

/-- The checked binary exclusions are distinct primes in the required half-index window. -/
theorem near_binary_excluded_index_is_prime {s : ℕ} (hs : s ∈ nearBinarySmallDivisorRows.indices) :
    2503 ≤ s ∧ s ≤ 106835 ∧ s.Prime := by
  obtain ⟨hLo,hLt⟩ := interval_of_index nearBinarySmallDivisorRows hs
  have hHi : s ≤ 106835 := by omega
  have hCheck := List.all_eq_true.mp primes_checked s hs
  exact ⟨hLo,hHi,(near_binary_prime_index_pass_iff hHi).mp hCheck⟩

#print axioms near_binary_excluded_index_is_prime

end OMA.Erdos1052Z11NearBinaryExcludedPrimeWindow
